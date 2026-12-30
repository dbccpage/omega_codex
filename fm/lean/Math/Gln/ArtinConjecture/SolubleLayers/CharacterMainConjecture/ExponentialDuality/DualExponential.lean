import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.TatePairing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
noncomputable section
namespace ArtinSoluble.C.Loc10
open PadicHodge (Qp Γ epsL)
open Rec IsLocalRing FamDual Filter
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) (a b : 𝒢)

lemma val_unique {χ : Rec.Char p 𝒢} (φ ψ : Iwasawa ℤ_[p] 𝒢 →+* padicComplexIntegers₄ p) (h0 : ∀ a : ℤ_[p], (φ (algebraMap _ _ a)).1 = ψ (algebraMap _ _ a))
    (h1 : ∀ g, (φ (Iwasawa.of _ g)).1 = χ.toC g) (h2 : ∀ g, (ψ (Iwasawa.of _ g)).1 = χ.toC g) (x) : (φ x).1 = ψ x := by
  obtain ⟨g₀, m⟩ := IwasawaFamilies.exists_max χ
  obtain ⟨J, _, hp, -, h⟩ := IwasawaFamilies.exists_ideal {φ (Iwasawa.of _ g₀) - 1}
  rw [Iwasawa.ringHom_ext' (F := φ) (F' := ψ) J hp (fun g => J.mem_of_dvd (a := φ (Iwasawa.of _ g₀) - 1) (IwasawaFamilies.dvd_iff.2 (by simpa [h1] using m g))
    (h _ (by simp) (by simpa [h1] using χ.norm_sub_one g₀))) (fun a => Subtype.ext (h0 a)) fun g => Subtype.ext ((h1 g).trans (h2 g).symm)]

variable {A} in
lemma isChar {χ : Rec.Char p 𝒢} {μ : Γ p → (Qp p)ˣ} (h : ∀ g : K.fixingSubgroup, μ g = χ (A.gal g)) : P.IsChar K.fixingSubgroup μ :=
  ⟨fun a x b y => (h (⟨a, x⟩ * ⟨b, y⟩)).trans (by rw [map_mul, map_mul, ← h, ← h]), continuousOn_iff_continuous_restrict.2
    ((Units.continuous_val.comp (χ.comp A.gal).continuous).congr fun g => congrArg Units.val (h g).symm)⟩

theorem exists_comm : ∃ (n : ℕ) (x : Fin n → Rec.comm K) (e : Fin n → Rec.Char p 𝒢 → Γ p → ℂ_[p]), (∀ l, A.IsFamCocycle (e l)) ∧
    ∀ χ h, IsCocycle K (A.toGal χ) h → ∀ g ∈ Rec.comm K, ∑ l, h (x l) * e l χ g = den A a b χ * h g := by
  obtain ⟨R⟩ := A.exists_pres rfl
  obtain ⟨a, rfl⟩ := A.gal_surj a
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (R.span_r.ge (Submodule.subset_span ⟨b, rfl⟩))
  obtain ⟨t, m, ht⟩ : ∃ t : Rec.Char p 𝒢 → Fin _ → ℂ_[p], (∀ v : Rec.Char p 𝒢 → Fin _ → ℂ_[p], (∀ i, (v · i) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) →
      (fun χ => v χ ⬝ᵥ t χ) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧ ∀ χ, R.r χ ⬝ᵥ t χ = χ.toC b - A.eps.toC b :=
    ⟨fun χ i => (t i).1 χ, fun v h => by simp only [dotProduct]; rw [← Finset.sum_fn]; exact sum_mem fun i _ => mul_mem (h i) (t i).2,
      fun χ => Eq.trans (by rw [Finset.sum_apply, dotProduct_comm]; rfl) (congrFun ht χ)⟩
  refine ⟨_, fun l => ⟨a * R.x l * a.1⁻¹ * (R.x l)⁻¹, Subgroup.commutator_mem_commutator a.2 (R.x_mem l)⟩,
    fun l χ g => R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l, fun l => ⟨fun χ => ?_, fun g _ =>
      Subring.sub_mem _ (Subring.mul_mem _ (m _ R.r_mem) (R.foxDerivative_mem g l)) (Subring.mul_mem _ (m (R.fox · g) (R.foxDerivative_mem g)) (R.r_mem l))⟩, fun χ h c g hg => ?_⟩
  · rw [R.iff, show (fun g => R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l) ∘ R.x = Pi.single l (R.r χ ⬝ᵥ t χ) - R.r χ l • t χ by
      ext i; simp [R.foxDerivative_generator, Pi.single_apply, mul_comm, eq_comm]]
    simp [dotProduct_sub, mul_comm]
  obtain ⟨m, g1⟩ := UnitDeterminants.comm_ker (A := A) (χ := χ) hg
  have k {h} (c : IsCocycle K (A.toGal χ) h) : ∑ l, h (R.x l) * (R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l) = R.r χ ⬝ᵥ t χ * h g := by
    change h ∘ R.x ⬝ᵥ ((R.r χ ⬝ᵥ t χ) • R.fox χ g - (R.fox χ g ⬝ᵥ t χ) • R.r χ) = _
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_dotProduct, ((R.iff _ _).1 c).1, ← ((R.iff _ _).1 c).2 g m]; simp
  simp only [UnitDeterminants.apply_comm c a.2 (R.x_mem _)]
  simp only [sub_mul (_ * _), mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [k c, k UnitDeterminants.isCocycle_characterCochain, ht, den, UnitDeterminants.cb, UnitDeterminants.cb, g1, UnitDeterminants.toGal_eq a.2]; ring

open Mix.SpreadingBranches in
theorem exists_algHom (χ : Rec.Char p 𝒢) : ∃ f : Iwasawa ℤ_[p] 𝒢 →ₐ[ℤ_[p]] Qp p, ∀ g, f (Iwasawa.of _ g) = χ g := by
  obtain ⟨F, h1, h2, -⟩ := Mix.PointsOnArcs.exists_pt_mem ℤ_[p] χ fun g => by
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_one]; exact χ.norm_sub_one g
  let e : Qp p →ₐ[ℤ_[p]] Mix.𝕌 p := ⟨Mix.emb, fun _ => rfl⟩
  exact ⟨(AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp (F.codRestrict e.range (h2 _ fun g => ⟨_, rfl⟩)),
    fun g => (AlgEquiv.ofInjectiveField e).symm_apply_eq.2 (Subtype.ext (h1 g))⟩

set_option maxHeartbeats 600000 in
theorem exists_univ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (_ : Algebra ℤ_[p] Λ) (_ : Finite (ResidueField Λ))
    (_ : Nonempty (Λ →ₐ[ℤ_[p]] ℤ_[p])) (X : K.fixingSubgroup →* Λ) (f : Rec.Char p 𝒢 → Λ →ₐ[ℤ_[p]] Qp p), (p : Λ) ∈ maximalIdeal Λ ∧
    IsCont Λ X ∧ (∀ g, residue Λ (X g) = 1) ∧ (∀ g, residue Λ (FamDual.cyc K.fixingSubgroup Λ g) = 1) ∧
    (∀ χ g, f χ (X g) = χ (A.gal g)) ∧ ∀ x, (fun χ => (f χ x : ℂ_[p])) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := by
  have : Finite (ResidueField (Iwasawa ℤ_[p] 𝒢)) := .of_injective _
    ((PadicInt.residueField (p := p)).injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] 𝒢 : Iwasawa ℤ_[p] 𝒢 →+* ℤ_[p])).injective)
  have : CA.IsCNL (Iwasawa ℤ_[p] 𝒢) := {}
  have := Nonempty.intro (Iwasawa.aug ℤ_[p] 𝒢)
  obtain ⟨φ, mem, h1, h2, h3⟩ : ∃ φ : Rec.Char p 𝒢 → Iwasawa ℤ_[p] 𝒢 →+* ℂ_[p], (∀ x, (φ · x) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧
      (∀ g χ, φ χ (Iwasawa.of _ g) = χ.toC g) ∧ (∀ (a : ℤ_[p]) χ, φ χ (algebraMap _ _ a) = algebraMap _ (Qp p) a) ∧ ∀ χ, ∀ a ∈ maximalIdeal _, ‖φ χ a‖ < 1 :=
    let ⟨Φ, h⟩ := Demushkin₂.exists_hom K 𝒢; ⟨fun χ => (Pi.evalRingHom _ χ).comp ((Subring.subtype _).comp Φ), fun x => (Φ x).2, h⟩
  obtain ⟨X, hX, cont⟩ : ∃ X : K.fixingSubgroup →* Iwasawa ℤ_[p] 𝒢, (∀ g, X g = Iwasawa.of _ (A.gal g)) ∧ IsCont (Iwasawa ℤ_[p] 𝒢) X := by
    refine ⟨(Iwasawa.of ℤ_[p]).comp A.gal.toMonoidHom, fun _ => rfl, ((isCont_char_iff (χ := Iwasawa.univChar ℤ_[p] 𝒢)).2 fun j => ?_).comp A.gal.continuous⟩
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒢 _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
    rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
  have h4 (χ g) : φ χ (FamDual.cyc _ _ g) = A.eps.toC (A.gal g) := (h2 _ χ).trans (congrArg (fun u : (Qp p)ˣ => (u.1 : ℂ_[p])) (A.eps_gal g)).symm
  have h5 (χ g) : φ χ (FamDual.dag X g) = A.toGal (A.eps / χ) g := by
    rw [UnitDeterminants.toGal_eq g.2, dagger_apply, map_mul, h4, hX, h1, div_eq_mul_inv, IwasawaFamilies.toC_mul, ← zpow_neg_one χ, IwasawaFamilies.toC_zpow, zpow_neg_one, map_inv]
  have res (χ x) (h : φ χ x = 1) : residue _ x = 1 := by
    rw [← map_one (residue _), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact fun u => (u.map (φ χ)).ne_zero (by simp [h])
  have one (g) := res 1 (X g) (by rw [hX, h1, IwasawaFamilies.toC_one])
  choose f hf using exists_algHom (p := p) (𝒢 := 𝒢)
  refine ⟨_, _, ‹_›, _, ‹_›, ‹_›, X, f, PComplete.mem_maximalIdeal p _, cont, one, fun g => ?_, fun χ g => by rw [hX, hf], fun x => ?_⟩
  · rw [← mul_dagger_eq_cyclotomic X, map_mul, one, one_mul]; exact res A.eps _ (by rw [h5, UnitDeterminants.toGal_eq g.2, div_self', IwasawaFamilies.toC_one])
  have val (χ) : φ χ x = f χ x := val_unique (χ := χ) ((φ χ).codRestrict (padicComplexIntegers₄ p) fun x => iwasawaFunctionRing₂.norm_le (mem x) χ)
    (((algebraMap (Qp p) ℂ_[p]).comp (f χ).toRingHom).codRestrict (padicComplexIntegers₄ p) fun x => (PadicComplex.norm_extends p _).trans_le (D.BoundaryPointRing.pt_norm_le (f χ) x))
    (fun a => (h2 a χ).trans (congrArg (algebraMap (Qp p) ℂ_[p]) ((f χ).commutes a).symm)) (h1 · χ) (fun g => congrArg (algebraMap (Qp p) ℂ_[p]) (hf χ g)) x
  simpa only [val] using mem x

variable {A z} in
theorem IsLoc.exp {χ μ k s h} (hμ : IsLoc A χ μ) (hk : HasIntegerWeights ((A.eps / χ).on A.art) k) :
    IsExp K z (A.toGal (A.eps / χ)) s (k (Rec.emb K s)) h → IsLoc A (A.eps / χ) (epsL / μ) ∧
      ∃ c Ω, IsExpAt z K.fixingSubgroup (epsL / μ) s c Ω ∧ ∀ g : K.fixingSubgroup, h g = c g / Ω := by
  rintro ⟨-, μ', c, Ω, hμ', w, e, hc⟩
  have dμ (g : K.fixingSubgroup) : (epsL / μ : Γ p → (Qp p)ˣ) g = (A.eps / χ) (A.gal g) := by rw [Pi.div_apply, hμ, ← A.eps_gal]; rfl
  have e : IsExpAt z K.fixingSubgroup (epsL / μ) s c Ω := by
    obtain ⟨j, n, x, y, e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨j, n, x, y, e1, by rw [(A.hasWts_iff dμ).1 hk, ← w, e2], e3, e4, e5, e6, fun g m => ?_⟩
    rw [← e7 g m, hμ', dμ ⟨g, m⟩, Ab.toGal, dif_pos m]
  exact ⟨dμ, c, Ω, e, fun g => hc g g.2⟩

theorem exists_star : ∃ (e : Rec.comm K → Rec.Char p 𝒢 → Γ p → Qp p) (u : Γ p → ℂ_[p]), (∀ g, IsInt A (e g)) ∧ (∀ s, ∃ v : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ, v.1 χ * u s = 1) ∧
    ∀ {χ μ k s h}, IsLoc A χ μ → den A a b χ ≠ 0 → HasIntegerWeights ((A.eps / χ).on A.art) k →
      IsExp K z (A.toGal (A.eps / χ)) s (k (Rec.emb K s)) h → ∀ g, expStar z μ s (e g χ) = u s * den A a b χ * h g := by
  obtain ⟨Λ, _, _, _, _, _, X, f, hp, cont, one, one', hf, mem⟩ := exists_univ A
  obtain ⟨a, rfl⟩ := A.gal_surj a
  obtain ⟨b, rfl⟩ := A.gal_surj b
  have o := K.fixingSubgroup_isOpen
  obtain ⟨n, E, E', u, c, -, H⟩ := FamDual.exists_exp z A.odd o hp X cont one one' a b
  have Z {χ μ} (hμ : IsLoc A χ μ) (l) := mem_of_cc (f χ) (μ := μ) (fun g => by rw [hf, hμ]) (c l)
  have m (g : Rec.comm K) := (Ops.toGal_comm A 1 g).1
  refine ⟨fun g χ => ∑ l, f χ (E' l ⟨g, m g⟩) • (f χ ∘ Function.extend Subtype.val (E l) 0), fun s => algebraMap ℤ_[p] (Qp p) (u s),
    fun g => ⟨fun hμ => sum_mem fun l _ => Submodule.smul_mem _ _ (Z hμ l), fun x => ?_⟩, fun s => ?_, fun {χ μ k s h} hμ d0 hk ex g => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, ← map_mul, ← map_sum]; exact mem _
  · exact ⟨⟨_, mem (algebraMap ℤ_[p] _ (u s)⁻¹.1)⟩, fun χ => by simp only [AlgHom.commutes, PadicComplex.coe_eq, ← map_mul, Units.inv_mul, map_one]⟩
  obtain ⟨dμ, c, Ω, e, hc⟩ := hμ.exp hk ex
  have d : (f χ ((X a - 1) * (X b - FamDual.cyc _ _ b)) : ℂ_[p]) = den A (A.gal a) (A.gal b) χ := by
    have : f χ (FamDual.cyc _ _ b) = A.eps (A.gal b) := by rw [cyc_apply, AlgHom.commutes, A.eps_gal]; rfl
    simp only [PadicComplex.coe_eq, map_mul, map_sub, map_one, hf, this]; rfl
  have := H (f χ) μ (isChar hμ) (fun g => by rw [hf, hμ]) (fun e => d0 (by rw [← d, e]; rfl)) s c Ω e (e.mem z A.odd o (isChar dμ)) ⟨g, m g⟩ (by
    have k (χ : Rec.Char p 𝒢) : (χ (A.gal ⟨g, m g⟩)).1 = 1 := by simpa only [Ab.toGal, dif_pos (m g)] using (Ops.toGal_comm A χ g).2
    have := congrArg (f χ) (mul_dagger_eq_cyclotomic X ⟨g, m g⟩)
    rw [map_mul, hf, k, one_mul, cyc_apply, AlgHom.commutes] at this
    rw [this, ← k A.eps, A.eps_gal]; rfl)
  obtain ⟨j, hj⟩ := Int.le.dest ex.1
  obtain ⟨L, Ω', -, -, hL⟩ := P.DeRhamPeriods₂.star_linear z o (isChar hμ) (s := s) (j := j) (by
    have := (A.hasWts_iff dμ).1 hk s
    rw [P.DeRhamPeriods₂.wt_epsL_div o (isChar hμ), ← hj] at this
    push_cast at this; linear_combination -this)
  rw [UniformSpace.Completion.coe_mul, UniformSpace.Completion.coe_mul, d, ← mul_assoc, mul_div_assoc, ← hc] at this
  rw [← this, hL _ (sum_mem fun l _ => Submodule.smul_mem _ _ (Z hμ l)), map_sum, map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by rw [hL _ (Z hμ l), L.map_smul, smul_eq_mul, map_mul, mul_div_assoc, mul_comm]; rfl

theorem exists_pair : ∃ u : Γ p → ℂ_[p], ∀ a b, ∃ (T : Type) (_ : Fintype T) (x : T → Rec.comm K) (y : T → K.fixingSubgroup) (B : T → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)),
    ∀ {χ μ k s h}, IsLoc A χ μ → den A a b χ ≠ 0 → HasIntegerWeights ((A.eps / χ).on A.art) k → IsExp K z (A.toGal (A.eps / χ)) s (k (Rec.emb K s)) h →
      ∀ e ∈ P.Z1 K.fixingSubgroup (P.ofChar μ), den A a b χ * expStar z μ s e = u s * ∑ t, (B t).1 χ * e (y t) * h (x t) := by
  obtain ⟨Λ, _, _, _, _, _, X, f, hp, cont, one, one', hf, mem⟩ := exists_univ A
  have o := K.fixingSubgroup_isOpen
  obtain ⟨T, _, x, y, B, u, H⟩ := exists_pairing z A.odd o hp X cont one one'
  refine ⟨fun s => u s, fun a b => ?_⟩
  obtain ⟨b, rfl⟩ := A.gal_surj b
  refine ⟨T, ‹_›, fun t => ⟨b.1 * x t * b.1⁻¹ * (x t).1⁻¹, Subgroup.commutator_mem_commutator b.2 (x t).2⟩, y,
    fun t => ⟨_, mul_mem (mul_mem (sub_mem (one_mem _) (iwasawaFunctionRing₂.toC_mem_iwasawa a)) (iwasawaFunctionRing₂.toC_mem_iwasawa (A.gal b))) (mem (B t))⟩,
    fun {χ μ k s h} hμ d0 hk ex e he => ?_⟩
  obtain ⟨dμ, c, Ω, ec, hc⟩ := hμ.exp hk ex
  obtain ⟨v, hv, cb⟩ : ∃ v ∈ P.B1 K.fixingSubgroup (P.ofChar (epsL / μ)), ∀ g : K.fixingSubgroup, UnitDeterminants.cb A (A.eps / χ) g = v g :=
    ⟨_, ⟨1, fun _ _ => rfl⟩, fun g => by
      rw [P.DeRhamPeriods₂.ofChar_apply, mul_one, dμ, UnitDeterminants.cb, UnitDeterminants.toGal_eq g.2, PadicComplex.coe_eq, map_sub, map_one]; rfl⟩
  have d : den A a (A.gal b) χ = (1 - χ.toC a) * χ.toC (A.gal b) * v b := by
    rw [den, ← cb, UnitDeterminants.cb, UnitDeterminants.toGal_eq b.2]; conv_lhs => rw [← div_mul_cancel A.eps χ, IwasawaFamilies.toC_mul]
    ring
  have v0 := right_ne_zero_of_mul (d ▸ d0)
  rw [H (f χ) μ (isChar hμ) (fun g => by rw [hf, hμ]) s (v b • c - c b • v) _ ((ec.iff z A.odd o (isChar dμ)).2
    ⟨v b, fun e => v0 (by rw [e]; rfl), rfl, by simpa using Submodule.smul_mem _ (c b) hv⟩) e he, d]
  simp only [UnitDeterminants.apply_comm ex.isCocycle b.2 (x _).2, cb, hc]
  simp only [PadicComplex.coe_eq, map_mul, map_sum, Finset.mul_sum, Finset.sum_div, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.one_apply, smul_eq_mul, map_sub] at v0 ⊢
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp

end ArtinSoluble.C.Loc10
