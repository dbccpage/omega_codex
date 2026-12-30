import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IntegralRepresentationDatum
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem anti_count {f : Fin n → ℕ} (hf : Antitone f) (l : Fin n) (k : ℕ) :
    k ≤ f l ↔ l.val < (Finset.univ.filter fun m => k ≤ f m).card := by
  constructor
  · intro hk
    have hsub : Finset.Iic l ⊆ Finset.univ.filter fun m => k ≤ f m := fun m hm => by
      simp only [Finset.mem_Iic] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk.trans (hf hm)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hc
    by_contra hk
    simp only [not_le] at hk
    have hsub : (Finset.univ.filter fun m => k ≤ f m) ⊆ Finset.Iio l := fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_Iio]
      by_contra hml
      simp only [not_lt] at hml
      exact absurd (hm.trans (hf hml)) (not_le.2 hk)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem anti_eq {f g : Fin n → ℕ} (hf : Antitone f) (hg : Antitone g)
    (h : (Finset.univ.val.map fun l => (f l : ℤ)) = Finset.univ.val.map fun l => (g l : ℤ)) : f = g := by
  have hN : (Finset.univ.val.map f) = Finset.univ.val.map g := by
    have e1 : (Finset.univ.val.map fun l => (f l : ℤ)) = (Finset.univ.val.map f).map (fun x : ℕ => (x : ℤ)) := by
      rw [Multiset.map_map]; rfl
    have e2 : (Finset.univ.val.map fun l => (g l : ℤ)) = (Finset.univ.val.map g).map (fun x : ℕ => (x : ℤ)) := by
      rw [Multiset.map_map]; rfl
    rw [e1, e2] at h
    exact Multiset.map_injective Nat.cast_injective h
  have hc : ∀ k, (Finset.univ.filter fun m => k ≤ f m).card = (Finset.univ.filter fun m => k ≤ g m).card := by
    intro k
    have := congrArg (Multiset.countP (fun x => k ≤ x)) hN
    rw [Multiset.countP_map, Multiset.countP_map] at this
    simpa [Finset.card, Finset.filter_val] using this
  funext l
  apply le_antisymm
  · exact (anti_count hg l (f l)).2 (by rw [← hc]; exact (anti_count hf l (f l)).1 le_rfl)
  · exact (anti_count hf l (g l)).2 (by rw [hc]; exact (anti_count hg l (g l)).1 le_rfl)

theorem hasHodgeTate_congr {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : ∀ g ∈ H, ρ' g = ρ g) {γ : Γ p} {M : Multiset ℤ}
    (hh : HasHT H ρ γ M) : HasHT H ρ' γ M := fun i => by rw [hh i, hodgeTateSpace_congr' h]

theorem cmap_piA_fixed_of_mem_breuilKisin {E K : PadicCoeffField p} {u : Fl p} (hu : nF u < 1) {r : IntegersTensorAinf E} (h : r ∈ BreuilKisinCoeffSubmodule K E u) (g : Γ p)
    (hg : g ∈ K.fixingSubgroup) : coeffTensorMap (OE E) (σA g) (coeffTensorMap _ (piA p) r) = coeffTensorMap _ (piA p) r := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, ⟨a, h1, h2⟩, rfl⟩ := hx
    obtain ⟨c, hc⟩ := h2 1
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hc
    have e : piA p x = a 0 := by
      rw [eq_add_of_sub_eq hc, map_add, map_mul, ainfProj_teichmuller_eq_zero fl1 hu, zero_mul, zero_add]
      exact WittVector.ext fun i => by
        obtain ⟨f, f1, f2⟩ := (h1 0 i).1
        exact (fl1.pi0_fix _ f f1 f2).1
    have : σA g (a 0) = a 0 := WittVector.ext fun i => (h1 0 i).2 g hg
    simp [coeffTensorMap, e, this]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

theorem πR_alg {E : PadicCoeffField p} (r : IntegersTensorAinf E) :
    (mπ p (OE E)).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r) = algebraMap _ _ (coeffTensorMap _ (piA p) r) := by
  rw [mπ_eq ai]
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [Mor.R_tmul]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem a0_fix {E K : PadicCoeffField p} {u : Fl p} (hu : nF u < 1) {r : IntegersTensorAinf E} (h : r ∈ BreuilKisinCoeffSubmodule K E u) (g : Γ p)
    (hg : g ∈ K.fixingSubgroup) :
    (mσ (OE E) g).B (rB p _ ((mφ p _).R ((mπ p _).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r)))) =
      rB p _ ((mφ p _).R ((mπ p _).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r))) := by
  rw [Mor.morphism_map_toBmax, σR_φR, πR_alg, σR_alg, cmap_piA_fixed_of_mem_breuilKisin hu h g hg]


theorem exists_inv {E : PadicCoeffField p} (σ : Sg E) : ∃ γ : Γ p, ∀ a : E, γ (σ a) = a := by
  let δ := σ.liftNormal (PadicAlgCl p)
  have hb : Function.Bijective δ := AlgHom.normal_bijective ℚ_[p] (PadicAlgCl p) (PadicAlgCl p) δ
  refine ⟨(AlgEquiv.ofBijective δ hb).symm, fun a => ?_⟩
  have h := σ.liftNormal_commutes (PadicAlgCl p) a
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [← h]
  exact (AlgEquiv.ofBijective δ hb).symm_apply_apply _

def tauOf {𝒦 E : PadicCoeffField p} (hs : ArtinAllFieldsProofs.PotentialDiagonalisability.Splits 𝒦 E) (γ : Γ p) : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E :=
  ((γ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp 𝒦.val).codRestrict E.toSubalgebra fun b => hs _ b

theorem tauOf_spec {𝒦 E : PadicCoeffField p} (hs : ArtinAllFieldsProofs.PotentialDiagonalisability.Splits 𝒦 E) (γ : Γ p) (b : 𝒦) :
    γ (b : Qp p) = ((tauOf hs γ b : E) : Qp p) := rfl

theorem lamOfK_anti {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}
    (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ) (τ : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E) : Antitone (ArtinAllFieldsProofs.PotentialDiagonalisability.lamOfK n st τ) := by
  intro l l' hl
  unfold ArtinAllFieldsProofs.PotentialDiagonalisability.lamOfK
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt (Fin.le_def.1 hl) hi.2⟩

theorem lamOfK_le {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}
    (st : Fin N → ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E × ℕ) (τ : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E) (l : Fin n) : ArtinAllFieldsProofs.PotentialDiagonalisability.lamOfK n st τ l ≤ N := by
  unfold ArtinAllFieldsProofs.PotentialDiagonalisability.lamOfK
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem liftLam_eq {𝒦 E : PadicCoeffField p} (hs : ArtinAllFieldsProofs.PotentialDiagonalisability.Splits 𝒦 E) (lam : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E → Fin n → ℕ)
    (σ : Sg E) (γ : Γ p) (hγ : ∀ a : E, γ (σ a) = a) : ArtinAllFieldsProofs.PotentialDiagonalisability.liftLam lam σ = lam (tauOf hs γ) := by
  have hL : ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ (tauOf hs γ) := fun b => by
    apply γ.injective
    rw [hγ, tauOf_spec]
  have ex : ∃ τ : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E, ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ τ := ⟨_, hL⟩
  have : ex.choose = tauOf hs γ := by
    ext b
    have h1 := ex.choose_spec b
    have h2 := hL b
    have := σ.injective (h1.trans h2.symm)
    exact congrArg Subtype.val this
  funext l
  unfold ArtinAllFieldsProofs.PotentialDiagonalisability.liftLam
  rw [dif_pos ex, this]

theorem exists_integral_rep_eq {K E : PadicCoeffField p} {V : LRep p n} (hR : IsRepL K.fixingSubgroup V)
    (lt : ∀ g ∈ K.fixingSubgroup, ∀ i j, ‖((V g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j‖ < 1)
    (hE : ∀ g ∈ K.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E) :
    ∃ ρ : Γ p → GL (Fin n) (OE E), ∀ g ∈ K.fixingSubgroup, toL ρ g = V g := by
  have nm : ∀ g ∈ K.fixingSubgroup, ∀ i j, ‖(V g : Matrix (Fin n) (Fin n) (Qp p)) i j‖ ≤ 1 := fun g hg i j => by
    have e : (V g : Matrix (Fin n) (Fin n) (Qp p)) i j = ((V g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j + (1 : Matrix (Fin n) (Fin n) (Qp p)) i j := by
      simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (lt g hg i j).le ?_)
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  let Mg : ∀ g ∈ K.fixingSubgroup, Matrix (Fin n) (Fin n) (OE E) := fun g hg =>
    Matrix.of fun i j => ⟨(V g : Matrix (Fin n) (Fin n) (Qp p)) i j, hE g hg i j, nm g hg i j⟩
  have hMg : ∀ g (hg : g ∈ K.fixingSubgroup), (Mg g hg).map (OE E).val = (V g : Matrix (Fin n) (Fin n) (Qp p)) :=
    fun g hg => Matrix.ext fun i j => rfl
  have v1 : V 1 = 1 := by
    have := hR.2.1 1 (one_mem _) 1 (one_mem _)
    simpa using this.symm
  have vinv : ∀ g ∈ K.fixingSubgroup, V g * V g⁻¹ = 1 := fun g hg => by
    rw [← hR.2.1 g hg g⁻¹ (inv_mem hg), mul_inv_cancel, v1]
  let φM := (OE E).val.toRingHom.mapMatrix (m := Fin n)
  have hφ : ∀ g (hg : g ∈ K.fixingSubgroup), φM (Mg g hg) = (V g : Matrix (Fin n) (Fin n) (Qp p)) :=
    fun g hg => Matrix.ext fun i j => rfl
  have inj : Function.Injective φM :=
    fun X Y h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have m1 : ∀ g (hg : g ∈ K.fixingSubgroup), Mg g hg * Mg g⁻¹ (inv_mem hg) = 1 := fun g hg => inj (by
    rw [map_mul, map_one, hφ g hg, hφ g⁻¹ (inv_mem hg), ← Units.val_mul, vinv g hg, Units.val_one])
  have m2 : ∀ g (hg : g ∈ K.fixingSubgroup), Mg g⁻¹ (inv_mem hg) * Mg g hg = 1 := fun g hg => inj (by
    rw [map_mul, map_one, hφ g⁻¹ (inv_mem hg), hφ g hg, ← Units.val_mul, ← hR.2.1 _ (inv_mem hg) g hg, inv_mul_cancel, v1, Units.val_one])
  refine ⟨fun g => if hg : g ∈ K.fixingSubgroup then ⟨Mg g hg, Mg g⁻¹ (inv_mem hg), m1 g hg, m2 g hg⟩ else 1,
    fun g hg => Units.ext ?_⟩
  dsimp only [toL]
  rw [dif_pos hg]
  exact hMg g hg
end ArtinAllFieldsProofs.IntegralRepresentationDatum
