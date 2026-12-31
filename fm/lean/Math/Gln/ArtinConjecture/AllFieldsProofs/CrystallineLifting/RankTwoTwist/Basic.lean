import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TwistHodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadraticGenerator

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open PadicHodge
open scoped Matrix TensorProduct Classical

noncomputable section
namespace ArtinAllFieldsProofs.RankTwoTwistBlock

variable {p : ℕ} [Fact p.Prime]

section Field

variable (p) in
def R0 : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

theorem R0_eq : R0 p = ArtinSoluble.L.Loc.Q2 p := by
  have h : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (ArtinSoluble.L.Loc.Quad.one_lt_sq p)
  rw [R0, ArtinSoluble.L.Loc.Q2]
  congr 1
  ext x
  simp [Polynomial.mem_nthRootsFinset h]

theorem fix_iff (g : Γ p) :
    g ∈ (R0 p).fixingSubgroup ↔ ∀ x : PadicAlgCl p, x ^ (p ^ 2 - 1) = 1 → g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => h x (IntermediateField.subset_adjoin _ _ hx), fun h x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact g.commutes x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem conj_mem (s : Γ p) {g : Γ p} (hg : g ∈ (R0 p).fixingSubgroup) :
    s⁻¹ * g * s ∈ (R0 p).fixingSubgroup := by
  rw [fix_iff] at hg ⊢
  intro x hx
  have : g (s x) = s x := hg _ (by rw [← map_pow, hx, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]
  exact s.symm_apply_apply x

theorem mul_mem_of_notMem {g s : Γ p} (hg : g ∉ (R0 p).fixingSubgroup)
    (hs : s ∉ (R0 p).fixingSubgroup) : g * s ∈ (R0 p).fixingSubgroup := by
  obtain ⟨y, b, c, hy, sp⟩ := ArtinSoluble.L.Loc.Quad.exists_gen p
  have hy' : (y : PadicAlgCl p) ^ 2 + (b : PadicAlgCl p) * y = (c : PadicAlgCl p) := by
    simpa using congrArg Subtype.val hy.eq
  have fixes : ∀ g : Γ p, g (y : PadicAlgCl p) = y → g ∈ (R0 p).fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [R0_eq] at hx
    obtain ⟨u, v, e⟩ := sp ⟨x, hx⟩
    have e' : x = algebraMap ℚ_[p] (PadicAlgCl p) u + algebraMap ℚ_[p] (PadicAlgCl p) v * y := by
      simpa using congrArg Subtype.val e
    rw [e', map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hg]
  have other : ∀ g : Γ p, g ∉ (R0 p).fixingSubgroup → g (y : PadicAlgCl p) = -b - y := by
    intro g hg
    have e : g (y : PadicAlgCl p) ^ 2 + (b : PadicAlgCl p) * g y = c := by
      simpa using congrArg g hy'
    have f : (g (y : PadicAlgCl p) - y) * (g y - (-b - y)) = 0 := by linear_combination e - hy'
    rcases mul_eq_zero.1 f with h | h
    · exact absurd (fixes g (sub_eq_zero.1 h)) hg
    · exact sub_eq_zero.1 h
  refine fixes _ ?_
  rw [AlgEquiv.mul_apply, other s hs, map_sub, map_neg, map_intCast, other g hg]
  ring

theorem mem_mul_iff {s : Γ p} (hs : s ∉ (R0 p).fixingSubgroup) (g : Γ p) :
    g * s ∈ (R0 p).fixingSubgroup ↔ g ∉ (R0 p).fixingSubgroup :=
  ⟨fun h hg => hs ((Subgroup.mul_mem_cancel_left _ hg).1 h), fun hg => mul_mem_of_notMem hg hs⟩

theorem localCyclotomicCharacter_mem_intermediateField (g : Γ p) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : (epsL g : Qp p) ∈ K := by
  rw [show (epsL g : Qp p) = algebraMap ℤ_[p] (Qp p)
    (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ).val from rfl,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact K.algebraMap_mem _

end Field

variable {H : Subgroup (Γ p)}

structure IsCrystallineCharacterOfWeight₂ (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (a : Γ p → ℤ) : Prop where
  crys : Crys H (c1 χ)
  ht : ∀ γ, HasHT H (c1 χ) γ {a γ}

theorem ext1 {A B : Matrix (Fin 1) (Fin 1) (Qp p)} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem isHodgeTateLocal_of_crystalline_rep {n : ℕ} {ρ : LRep p n} (h : Crys H ρ) : IsHodgeTateLocal H ρ :=
  (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ h)

theorem IsCrystallineCharacterOfWeight₂.mul {χ ψ a b} (h : IsCrystallineCharacterOfWeight₂ H χ a) (h' : IsCrystallineCharacterOfWeight₂ H ψ b) :
    IsCrystallineCharacterOfWeight₂ H (fun g => χ g * ψ g) (fun γ => a γ + b γ) := by
  obtain ⟨t1, -, t3⟩ := (local_admissibility_laws p).tens 1 1 H (c1 χ) (c1 ψ) (c1 fun g => χ g * ψ g) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  refine ⟨t1 h.crys h'.crys, fun γ => ?_⟩
  simpa using (t3 (isHodgeTateLocal_of_crystalline_rep h.crys) (isHodgeTateLocal_of_crystalline_rep h'.crys)).2 γ _ _ (h.ht γ) (h'.ht γ)

theorem IsCrystallineCharacterOfWeight₂.inv {χ a} (h : IsCrystallineCharacterOfWeight₂ H χ a) : IsCrystallineCharacterOfWeight₂ H (fun g => (χ g)⁻¹) (fun γ => -a γ) := by
  obtain ⟨t1, -, t3⟩ := (local_admissibility_laws p).dual 1 H (c1 χ) (c1 fun g => (χ g)⁻¹) fun g _ => by
    have : (c1 χ g)⁻¹.val = Matrix.diagonal fun _ : Fin 1 => (((χ g)⁻¹ : (Qp p)ˣ) : Qp p) := rfl
    rw [this, Matrix.diagonal_transpose]
    rfl
  refine ⟨t1 h.crys, fun γ => ?_⟩
  simpa using (t3 (isHodgeTateLocal_of_crystalline_rep h.crys)).2 γ _ (h.ht γ)

theorem IsCrystallineCharacterOfWeight₂.one (ho : IsOpen (H : Set (Γ p))) : IsCrystallineCharacterOfWeight₂ H (fun _ => 1) (fun _ => 0) := by
  have e : (c1 fun _ : Γ p => (1 : (Qp p)ˣ)) = (1 : LRep p 1) := by
    funext g; refine Units.ext (ext1 ?_); simp [dgL]
  obtain ⟨c, w⟩ := (local_admissibility_laws p).triv 1 H ho
  exact ⟨e ▸ c, fun γ => by rw [e]; simpa using w γ⟩

theorem IsCrystallineCharacterOfWeight₂.open' {χ a} (h : IsCrystallineCharacterOfWeight₂ H χ a) : IsOpen (H : Set (Γ p)) := h.crys.1.1

theorem IsCrystallineCharacterOfWeight₂.npow {χ a} (h : IsCrystallineCharacterOfWeight₂ H χ a) : ∀ m : ℕ, IsCrystallineCharacterOfWeight₂ H (fun g => χ g ^ m) (fun γ => (m : ℤ) * a γ)
  | 0 => by simpa using IsCrystallineCharacterOfWeight₂.one h.open'
  | m + 1 => by simpa [pow_succ, add_mul] using (h.npow m).mul h

theorem IsCrystallineCharacterOfWeight₂.of_eq {χ a} {ψ : Γ p → (Qp p)ˣ} {b : Γ p → ℤ} (h : IsCrystallineCharacterOfWeight₂ H χ a)
    (e : ∀ g, χ g = ψ g) (e' : ∀ γ, a γ = b γ) : IsCrystallineCharacterOfWeight₂ H ψ b := by
  obtain rfl : χ = ψ := funext e
  obtain rfl : a = b := funext e'
  exact h

theorem IsCrystallineCharacterOfWeight₂.zpow {χ a} (h : IsCrystallineCharacterOfWeight₂ H χ a) : ∀ m : ℤ, IsCrystallineCharacterOfWeight₂ H (fun g => χ g ^ m) (fun γ => m * a γ)
  | .ofNat m => by simpa using h.npow m
  | .negSucc m => by
    have := (h.npow (m + 1)).inv
    exact this.of_eq (fun g => (zpow_negSucc (χ g) m).symm) fun γ => by
      simp [Int.negSucc_eq]; ring

theorem IsCrystallineCharacterOfWeight₂.eps (ho : IsOpen (H : Set (Γ p))) : IsCrystallineCharacterOfWeight₂ H (fun g => epsL g) (fun _ => -1) := by
  obtain ⟨c, w⟩ := (local_admissibility_laws p).triv 1 H ho
  have e : ∀ g ∈ H, (c1 (fun g => epsL g) g).val =
      ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val := fun g _ => ext1 (by simp [dgL])
  refine ⟨((local_admissibility_laws p).twist 1 H 1 _ 1 e).1 c, fun γ => ?_⟩
  simpa using hasHT_of_epsL_zpow_twist (local_admissibility_laws p) 1 e (w γ)

theorem IsCrystallineCharacterOfWeight₂.unr {χ : Γ p → (Qp p)ˣ} (h : IsRepL H (c1 χ))
    (hi : ∀ g ∈ H, Deg g 0 0 → χ g = 1) : IsCrystallineCharacterOfWeight₂ H χ (fun _ => 0) := by
  obtain ⟨c, w⟩ := (local_admissibility_laws p).unr 1 H _ h fun g hg d => Units.ext (ext1 (by simp [dgL, hi g hg d]))
  exact ⟨c, fun γ => by simpa using w γ⟩

theorem IsCrystallineCharacterOfWeight₂.conj {χ a} (h : IsCrystallineCharacterOfWeight₂ H χ a) (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    IsCrystallineCharacterOfWeight₂ H (fun g => χ (s⁻¹ * g * s)) (fun γ => a (γ * s)) := by
  obtain ⟨c, -, -, t, -⟩ := (local_admissibility_laws p).res 1 H H (c1 χ) (c1 fun g => χ (s⁻¹ * g * s)) 1 s h.open' hs
    fun g _ => by simp [dgL]
  exact ⟨c h.crys, fun γ => ((t (isHodgeTateLocal_of_crystalline_rep h.crys)).2 γ _).1 (h.ht _)⟩

theorem crystalline_and_hodgeTate_diagonal_characters {m : ℕ} {χ : Fin m → Γ p → (Qp p)ˣ} {a : Fin m → Γ p → ℤ}
    (ho : IsOpen (H : Set (Γ p))) (h : ∀ l, IsCrystallineCharacterOfWeight₂ H (χ l) (a l)) :
    Crys H (dgL χ) ∧ ∀ γ, HasHT H (dgL χ) γ (Finset.univ.val.map fun l => a l γ) := by
  obtain ⟨x, -, z⟩ := (local_admissibility_laws p).diag m H χ ho
  exact ⟨x.2 fun l => (h l).crys, fun γ => z γ _ fun l => ⟨isHodgeTateLocal_of_crystalline_rep (h l).crys, (h l).ht γ⟩⟩

def sm {n : ℕ} (c : (Qp p)ˣ) (A : GL (Fin n) (Qp p)) : GL (Fin n) (Qp p) :=
  ⟨(c : Qp p) • A.val, ((c⁻¹ : (Qp p)ˣ) : Qp p) • A⁻¹.val, by simp [smul_smul], by simp [smul_smul]⟩

theorem scalarMul_generalLinear_val {n : ℕ} (c : (Qp p)ˣ) (A : GL (Fin n) (Qp p)) : (sm c A).val = (c : Qp p) • A.val := rfl

theorem tw {n : ℕ} {ρ : LRep p n} {χ a} (c : Crys H ρ) (h : IsCrystallineCharacterOfWeight₂ H χ a) :
    Crys H (fun g => sm (χ g) (ρ g)) ∧
      ∀ γ M, HasHT H ρ γ M → HasHT H (fun g => sm (χ g) (ρ g)) γ (M.map (· + a γ)) := by
  have e : ∀ g ∈ H, (sm (χ g) (ρ g)).val = (c1 χ g).val 0 0 • (ρ g).val := fun g _ => by
    simp [scalarMul_generalLinear_val, dgL]
  refine ⟨Crystallinity.WeightCharacterTwist.tw_crys (local_admissibility_laws p) e c h.crys, fun γ M hM => ?_⟩
  simpa [Multiset.bind_singleton] using
    LocalGlobalTorsion.T.CrystallineUntwisting.ht_tw (local_admissibility_laws p) e (isHodgeTateLocal_of_crystalline_rep c) (isHodgeTateLocal_of_crystalline_rep h.crys) hM (h.ht γ)

section Block

variable {a b n : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b)

def bs {R : Type} [CommRing R] (A : GL (Fin a) R) (D : GL (Fin b) R) : GL (Fin n) R :=
  ⟨(Matrix.fromBlocks A.val 0 0 D.val).submatrix e e, (Matrix.fromBlocks A⁻¹.val 0 0 D⁻¹.val).submatrix e e,
    by simp [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply],
    by simp [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]⟩

theorem blockSum_val₃ {R : Type} [CommRing R] (A : GL (Fin a) R) (D : GL (Fin b) R) :
    (bs e A D).val = (Matrix.fromBlocks A.val 0 0 D.val).submatrix e e := rfl

variable {e} {ρ : LRep p a} {σ : LRep p b} {τ : LRep p n}
  (h : ∀ g ∈ H, (τ g).val = (Matrix.fromBlocks (ρ g).val 0 0 (σ g).val).submatrix e e)
include h

theorem crys_block (hρ : Crys H ρ) (hσ : Crys H σ) : Crys H τ := by
  obtain ⟨⟨ho, mρ, cρ⟩, A, hA⟩ := hρ
  obtain ⟨⟨-, mσ, cσ⟩, D, hD⟩ := hσ
  refine ⟨⟨ho, fun x hx y hy => Units.ext ?_, ?_⟩, bs e A D, fun g hg => ?_⟩
  · rw [Units.val_mul, h _ hx, h _ hy, h _ (H.mul_mem hx hy), Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, mρ x hx y hy, mσ x hx y hy]
    simp
  · refine ContinuousOn.congr ?_ h
    refine ((Continuous.matrix_submatrix continuous_id e e).comp_continuousOn
      (f := fun g => Matrix.fromBlocks (ρ g).val 0 0 (σ g).val) ?_)
    exact (Continuous.matrix_fromBlocks (X := Matrix (Fin a) (Fin a) (Qp p) × Matrix (Fin b) (Fin b) (Qp p))
      continuous_fst continuous_const continuous_const continuous_snd).comp_continuousOn (cρ.prodMk cσ)
  · have ea := hA g hg
    have ed := hD g hg
    rw [act] at ea ed ⊢
    rw [h g hg, blockSum_val₃, ← Matrix.submatrix_map, Matrix.fromBlocks_map, ← Matrix.submatrix_map,
      Matrix.fromBlocks_map, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [ea, ed]

theorem mem_block (γ : Γ p) (i : ℤ) (x : Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) :
    x ∈ HodgeTateSpace H τ γ i ↔ (fun u => x (e.symm (.inl u))) ∈ HodgeTateSpace H ρ γ i ∧
      (fun u => x (e.symm (.inr u))) ∈ HodgeTateSpace H σ γ i := by
  have mv : ∀ g ∈ H, ∀ q, ((τ g).val.map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])) *ᵥ
      fun l => algClosureTensorMap (σCa g) (x l)) (e.symm q) = Sum.elim
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => algClosureTensorMap (σCa g) (x (e.symm (.inl l))))
      ((σ g).val.map (algebraMap _ _) *ᵥ fun l => algClosureTensorMap (σCa g) (x (e.symm (.inr l)))) q := by
    intro g hg q
    rw [h g hg, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.submatrix_mulVec_equiv,
      Matrix.fromBlocks_mulVec]
    simp [Function.comp_def, Matrix.map_zero _ (map_zero _)]
  constructor
  · intro hx
    refine ⟨⟨fun g hg => funext fun u => ?_, fun c hc u => hx.2 c hc _⟩,
      ⟨fun g hg => funext fun u => ?_, fun c hc u => hx.2 c hc _⟩⟩
    · have := congrFun (hx.1 g hg) (e.symm (.inl u))
      rw [Pi.smul_apply, mv g hg] at this
      simpa only [Pi.smul_apply, Sum.elim_inl] using this
    · have := congrFun (hx.1 g hg) (e.symm (.inr u))
      rw [Pi.smul_apply, mv g hg] at this
      simpa only [Pi.smul_apply, Sum.elim_inr] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => funext fun l => ?_, fun c hc l => ?_⟩
    · obtain ⟨q, rfl⟩ := e.symm.surjective l
      rw [Pi.smul_apply, mv g hg]
      rcases q with u | u
      · exact congrFun (h1.1 g hg) u
      · exact congrFun (h2.1 g hg) u
    · obtain ⟨q, rfl⟩ := e.symm.surjective l
      rcases q with u | u
      · exact h1.2 c hc u
      · exact h2.2 c hc u

theorem ht_block (hρ : IsHodgeTateLocal H ρ) (hσ : IsHodgeTateLocal H σ) (hτ : IsHodgeTateLocal H τ) {γ : Γ p} {A D : Multiset ℤ}
    (hA : HasHT H ρ γ A) (hD : HasHT H σ γ D) : HasHT H τ γ (A + D) := by
  obtain ⟨M, c, w⟩ := hτ.2 γ
  suffices M = A + D from this ▸ w
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun i => ?_) (by
    rw [c, Multiset.card_add, hA.card hρ, hD.card hσ,
      show n = a + b by simpa using Fintype.card_congr e])
  rw [Multiset.count_add, w i, hA i, hD i]
  let E : HodgeTateSpace H τ γ i ≃ₗ[Qp p] HodgeTateSpace H ρ γ i × HodgeTateSpace H σ γ i :=
    { toFun := fun x => (⟨_, ((mem_block h γ i x).1 x.2).1⟩, ⟨_, ((mem_block h γ i x).1 x.2).2⟩)
      invFun := fun y => ⟨fun l => Sum.elim y.1.1 y.2.1 (e l), (mem_block h γ i _).2
        ⟨by simp, by simp⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        refine Subtype.ext (funext fun l => ?_)
        obtain ⟨q, rfl⟩ := e.symm.surjective l
        cases q <;> simp
      right_inv := fun y => by
        refine Prod.ext (Subtype.ext (funext fun u => ?_)) (Subtype.ext (funext fun u => ?_)) <;> simp }
  rw [E.finrank_eq]
  by_cases f : Module.Finite (Qp p) (HodgeTateSpace H ρ γ i × HodgeTateSpace H σ γ i)
  · have fa : Module.Free (Qp p) (HodgeTateSpace H ρ γ i) := Module.Free.of_divisionRing _ _
    have fd : Module.Free (Qp p) (HodgeTateSpace H σ γ i) := Module.Free.of_divisionRing _ _
    have : Module.Finite (Qp p) (HodgeTateSpace H ρ γ i) :=
      Module.Finite.of_surjective (LinearMap.fst (Qp p) (HodgeTateSpace H ρ γ i) (HodgeTateSpace H σ γ i)) LinearMap.fst_surjective
    have : Module.Finite (Qp p) (HodgeTateSpace H σ γ i) :=
      Module.Finite.of_surjective (LinearMap.snd (Qp p) (HodgeTateSpace H ρ γ i) (HodgeTateSpace H σ γ i)) LinearMap.snd_surjective
    exact (Module.finrank_prod (R := Qp p) (M := HodgeTateSpace H ρ γ i) (M' := HodgeTateSpace H σ γ i)).le
  · rw [Module.finrank_of_not_finite f]; exact Nat.zero_le _

end Block

section Ends

variable (M : ℕ)

def endsInv : Fin 2 ⊕ Fin M → Fin (M + 2) :=
  Sum.elim (fun u => if u = 0 then 0 else Fin.last (M + 1)) fun m => m.succ.castSucc

theorem endsInv_bij : Function.Bijective (endsInv M) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simp [add_comm]⟩
  have e' := congrArg Fin.val e
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [endsInv, Sum.elim_inl, Sum.elim_inr, Fin.val_castSucc, Fin.val_succ] at e'
  · fin_cases x <;> fin_cases y <;> simp at e' ⊢
  · fin_cases x <;> simp at e'
    omega
  · fin_cases y <;> simp at e'
    omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

def ends : Fin (M + 2) ≃ Fin 2 ⊕ Fin M := (Equiv.ofBijective _ (endsInv_bij M)).symm

theorem ends_symm (q : Fin 2 ⊕ Fin M) : (ends M).symm q = endsInv M q := rfl

variable {M}

theorem univ_ends (f : Fin (M + 2) → ℤ) :
    Finset.univ.val.map f = ({f 0, f (Fin.last (M + 1))} : Multiset ℤ) +
      Finset.univ.val.map fun m : Fin M => f m.succ.castSucc := by
  rw [← Finset.map_univ_equiv (ends M).symm, Finset.map_val, Multiset.map_map,
    ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  congr 1

end Ends

end ArtinAllFieldsProofs.RankTwoTwistBlock
