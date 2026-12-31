import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.KummerExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.KummerCover
noncomputable section
open Classical Polynomial IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PurityTowerChart
theorem tower (hL : LocalSystemEquidistribution.HeightOnePrimesLocallyPrincipal) (k : Type) [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Q : Type} [Group Q] [Finite Q] {l : ℕ} [hl : Fact l.Prime]
    (hk : (l : k) ≠ 0) (hQ : IsPGroup l Q) (S : Subring Ω) [IsLocalRing S] (hS : ∀ y, y ^ l ∈ S → y ∈ S) (T : Finset Ω) (n : ℕ) :
    ∀ (C : Type) [CommRing C] [IsDomain C] [Algebra k C] [Algebra.Smooth k C] [Algebra C Ω] [FaithfulSMul C Ω] [Algebra.IsAlgebraic C Ω]
      (φ : (Ω ≃ₐ[C] Ω) →* Q), (∀ c, algebraMap C Ω c ∈ S) → (∀ h, (∀ t ∈ T, h t = t) → φ h = 1) →
      (∀ (O : ValuationSubring Ω) (h : Ω ≃ₐ[C] Ω), IsClosedEquicharRankOneValuedField Ω O → (∀ a, algebraMap C Ω a ∈ O) → (∀ a, h a ∈ O ↔ a ∈ O) → (∀ a ∈ O, O.valuation (h a - a) < 1) → φ h = 1) →
      (Set.range φ).ncard < n → ∀ g, (∀ y ∈ S, y⁻¹ ∈ S → g (y ^ l) = y ^ l → g y = y) → φ g = 1 := by
  induction n with
  | zero => intro C _ _ _ _ _ _ _ φ _ _ _ h; omega
  | succ n ih =>
  intro C _ _ _ _ _ _ _ φ hC hT hi hn g hg
  by_contra h1
  obtain ⟨y, f, σ, a1, a2, a3⟩ := PurityKummerExtension.exists_kummer_generator₄ k hk hQ φ T hT g h1
  let ι := (algebraMap C Ω).codRestrict S hC
  obtain ⟨y', u, b1, b2, b3⟩ := PurityFactorialStep.unit k hL hl.1 ((maximalIdeal S).comap ι) y f σ a1 a2 fun O h p q r s => a3 h (hi O h p q r s)
  obtain ⟨C', _, _, ψ, c1, c2, ⟨x0, c3⟩, c4⟩ := PurityFactorialStep.step k hl.1 hk y' u σ b2 (mt (b3 σ).1 a2)
  have y1 : y' ∈ S := hS _ (b2 ▸ hC u)
  have y2 : y'⁻¹ ∈ S := hS _ (by
    obtain ⟨v, hv⟩ := (notMem_maximalIdeal.1 b1).exists_right_inv
    rw [inv_pow, b2, ← eq_inv_of_mul_eq_one_right (show algebraMap C Ω u * v = 1 from congrArg Subtype.val hv)]; exact v.2)
  have y3 : g y' = y' := hg _ y1 y2 (by rw [b2, g.commutes])
  let _ : Algebra C' Ω := ψ.toRingHom.toAlgebra
  let _ : Algebra k C' := ((algebraMap C C').comp (algebraMap k C)).toAlgebra
  have : IsScalarTower k C C' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C' Ω := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  have : IsDomain C' := c2.isDomain ψ.toRingHom
  have : Algebra.Smooth k C' := .comp k C C'
  have : FaithfulSMul C' Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 c2
  have : Algebra.IsAlgebraic C' Ω := .extendScalars (R := C) (Function.Injective.of_comp (f := ψ) fun a b h =>
    FaithfulSMul.algebraMap_injective C Ω (by simpa using h))
  let r : (Ω ≃ₐ[C'] Ω) →* (Ω ≃ₐ[C] Ω) := MonoidHom.mk' (fun h => h.restrictScalars C) fun _ _ => rfl
  refine h1 (ih C' (φ.comp r) (fun x => ?_) (fun h hh => hT _ hh) (fun O h p q => hi O (r h) p fun a => ?_) (lt_of_lt_of_le (Set.ncard_lt_ncard (t := Set.range φ) ⟨?_, fun hs => ?_⟩) (by omega))
    (AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => ?_) hg)
  · obtain ⟨p, m, e⟩ := c4 x
    change ψ x ∈ S
    rw [e, aeval_eq_sum_range]
    exact mul_mem (sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hC _) (pow_mem y1 _)) (pow_mem y2 _)
  · rw [IsScalarTower.algebraMap_apply C C' Ω]; exact q _
  · exact Set.range_comp_subset_range r φ
  · obtain ⟨h, hh⟩ := hs ⟨σ, rfl⟩
    have e1 : r h y = y := (b3 _).1 (c3 ▸ h.commutes x0)
    have e2 := a3 (σ⁻¹ * r h) (by rw [map_mul, map_inv, ← hh]; exact inv_mul_cancel _)
    rw [AlgEquiv.mul_apply, e1] at e2
    exact a2 (σ.symm_apply_eq.1 e2).symm
  · obtain ⟨p, m, e⟩ := c4 x
    change g (ψ x) = ψ x
    rw [e, map_mul, map_pow, map_inv₀, ← aeval_algHom_apply, y3]
theorem chart (k : Type) [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω] (s : Finset Ω) : ∃ b ∈ Algebra.adjoin k (s : Set Ω), b ≠ 0 ∧
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (ψ : C →+* Ω), Algebra.Smooth k C ∧ Function.Injective ψ ∧ (∀ x ∈ Algebra.adjoin k (s : Set Ω), ∃ c, ψ c = x) ∧
      ∀ c, ∃ x ∈ Algebra.adjoin k (s : Set Ω), ∃ n : ℕ, ψ c * b ^ n = x := by
  set B := Algebra.adjoin k (s : Set Ω)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 ⟨s, rfl⟩
  have : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.1 this
  have : Algebra.IsSmoothAt k (⊥ : Ideal B) := by
    have : IsLocalization (⊥ : Ideal B).primeCompl (FractionRing B) := by rw [Ideal.primeCompl_bot]; infer_instance
    have : Algebra.EssFiniteType B (FractionRing B) := .of_isLocalization _ (nonZeroDivisors B)
    have : Algebra.EssFiniteType k (FractionRing B) := .comp k B _
    exact Algebra.FormallySmooth.of_equiv ((IsLocalization.algEquiv (⊥ : Ideal B).primeCompl (FractionRing B) _).restrictScalars k)
  obtain ⟨b, hb, h⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal B)
  have b0 : (b : Ω) ≠ 0 := fun e => hb (Subtype.ext e)
  have hu : ∀ t : Submonoid.powers b, IsUnit (algebraMap B Ω t) := by
    rintro ⟨_, n, rfl⟩; simp only [map_pow]; exact (pow_ne_zero n b0).isUnit
  have inj := IsLocalization.injective (Localization.Away b) (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  refine ⟨b, b.2, b0, _, _, _, IsLocalization.lift hu, h, (IsLocalization.lift_injective_iff hu).2 fun x y => inj.eq_iff.trans Subtype.ext_iff,
    fun x hx => ⟨_, IsLocalization.lift_eq hu ⟨x, hx⟩⟩, fun c => ?_⟩
  obtain ⟨⟨x, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers b) c
  have := congrArg (IsLocalization.lift hu) e
  simp only [map_mul, map_pow, IsLocalization.lift_eq] at this
  exact ⟨x, x.2, n, this⟩
end PadicSections.G.FunctionFieldLanglands.PurityTowerChart
