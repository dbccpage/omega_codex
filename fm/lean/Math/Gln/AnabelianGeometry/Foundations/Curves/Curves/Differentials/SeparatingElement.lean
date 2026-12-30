import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.LocalRelations

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem transcendental_of_differential_ne_zero₂ (hF : IsFunField k F) {x : F} (hx : KaehlerDifferential.D k F x ≠ 0) :
    Transcendental k x := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 x halg
  exact hx (Derivation.map_algebraMap _ c)

theorem isSeparable_adjoin_of_differential_ne_zero (hF : IsFunField k F) (hΩ : Module.finrank F (KaehlerDifferential k F) = 1)
    {x : F} (hx : KaehlerDifferential.D k F x ≠ 0) :
    Algebra.IsSeparable (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.1 hF.1
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  have hxK : x ∈ K := IntermediateField.mem_adjoin_simple_self k x
  have hsub : Subsingleton (KaehlerDifferential K F) := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ w : KaehlerDifferential K F, w = 0 := by
      intro w
      obtain ⟨w', rfl⟩ := KaehlerDifferential.map_surjective k K F w
      obtain ⟨f, hf⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).1 hΩ w'
      rw [← hf, map_smul, KaehlerDifferential.map_D]
      have : KaehlerDifferential.D K F x = 0 := by
        have e : x = algebraMap K F ⟨x, hxK⟩ := rfl
        rw [e]; exact Derivation.map_algebraMap _ _
      rw [Algebra.algebraMap_self, RingHom.id_apply, this, smul_zero]
    rw [h0 a, h0 b]
  have : Algebra.FormallyUnramified K F := ⟨hsub⟩
  exact (Algebra.FormallyUnramified.iff_isSeparable K F).1 this

end

end V
end PadicSections

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem minpoly_sum_eq_zero_and_derivative_ne_zero {K : IntermediateField k F} (y : F) [Algebra.IsSeparable K F] :
    ∑ i ∈ Finset.range ((minpoly K y).natDegree + 1), ((minpoly K y).coeff i : F) * y ^ i = 0 ∧
    ∑ i ∈ Finset.range (minpoly K y).natDegree,
      ((minpoly K y).coeff (i + 1) : F) * ((i + 1 : ℕ) : F) * y ^ i ≠ 0 := by
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hN : (minpoly K y).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  constructor
  · have h := minpoly.aeval K y
    rw [aeval_eq_sum_range] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  · have h := (Algebra.IsSeparable.isSeparable K y).aeval_derivative_ne_zero (minpoly.aeval K y)
    rw [aeval_eq_sum_range' (natDegree_derivative_lt hN)] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_derivative, Algebra.smul_def, IntermediateField.algebraMap_apply]
    push_cast
    ring

end

end V
end PadicSections

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem separatingFunction_good (hF : IsFunField k F) {x : F} (htr : Transcendental k x)
    [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F] (s : Finset F)
    (hs : IntermediateField.adjoin k (s : Set F) = ⊤) (pq : F → k[X] × k[X])
    (hpq : ∀ c ∈ IntermediateField.adjoin k {x}, c * aeval x (pq c).2 = aeval x (pq c).1)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (V : HPlace k F) {t : F}
    (ht : IsUnif V t) (hregx : x ∈ V.1) (hregs : ∀ y ∈ s, y ∈ V.1)
    (hregc : ∀ y ∈ s, ∀ i ∈ Finset.range ((minpoly (IntermediateField.adjoin k {x}) y).natDegree + 1),
      ((minpoly (IntermediateField.adjoin k {x}) y).coeff i : F) ∈ V.1)
    (hq : ∀ y ∈ s, ∀ i ∈ Finset.range ((minpoly (IntermediateField.adjoin k {x}) y).natDegree + 1),
      V.1.valuation (aeval x (pq ((minpoly (IntermediateField.adjoin k {x}) y).coeff i : F)).2) = 1)
    (hg : ∀ y ∈ s, V.1.valuation (∑ i ∈ Finset.range (minpoly (IntermediateField.adjoin k {x}) y).natDegree,
      ((minpoly (IntermediateField.adjoin k {x}) y).coeff (i + 1) : F) * ((i + 1 : ℕ) : F) * y ^ i) = 1) :
    ∃ a : k, IsUnif V (x - algebraMap k F a) := by
  classical
  set K := IntermediateField.adjoin k {x} with hK
  set H : Set F := insert x ((s : Set F) ∪ {c | ∃ y ∈ s, ∃ i ∈ Finset.range ((minpoly K y).natDegree + 1),
    c = ((minpoly K y).coeff i : F)}) with hH
  set A := Algebra.adjoin k H with hA
  have hxA : x ∈ A := Algebra.subset_adjoin (Set.mem_insert x _)
  have hsA : ∀ y ∈ s, y ∈ A := fun y hy =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem x (Or.inl hy))
  have hcA : ∀ y ∈ s, ∀ i ∈ Finset.range ((minpoly K y).natDegree + 1),
      ((minpoly K y).coeff i : F) ∈ A := fun y hy i hi =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem x (Or.inr ⟨y, hy, i, hi, rfl⟩))
  have hreg : ∀ h ∈ H, h ∈ V.1 := by
    rintro h (rfl | hh | ⟨y, hy, i, hi, rfl⟩)
    · exact hregx
    · exact hregs h hh
    · exact hregc y hy i hi
  obtain ⟨a, ha⟩ := CPDeg1_value hF V hregx
  have hxa : IsValueAtPlace V x a := ha
  have hu0 : x - algebraMap k F a ≠ 0 := fun h =>
    htr (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have hfrac : ∀ f : F, ∃ r ∈ A, ∃ s' ∈ A, f = r / s' := by
    intro f
    have hf : f ∈ IntermediateField.adjoin k (s : Set F) := by rw [hs]; trivial
    obtain ⟨r, hr, s', hs', e⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
    have hmono : Algebra.adjoin k (s : Set F) ≤ A :=
      Algebra.adjoin_mono fun z hz => Set.mem_insert_of_mem x (Or.inl hz)
    exact ⟨r, hmono hr, s', hmono hs', e⟩
  have hcoefI : ∀ y ∈ s, ∀ i ∈ Finset.range ((minpoly K y).natDegree + 1), ∀ γ : k,
      IsValueAtPlace V ((minpoly K y).coeff i : F) γ →
      MemLocalizedPrincipalIdeal V A (x - algebraMap k F a) (((minpoly K y).coeff i : F) - algebraMap k F γ) :=
    fun y hy i hi γ hγ =>
      memLocalizedPrincipalIdeal_of_rational_function hxA hxa (hpq _ (SetLike.coe_mem _)) (hq y hy i hi) hγ
  have hgen : ∀ h ∈ H, ∃ c : k, MemLocalizedPrincipalIdeal V A (x - algebraMap k F a) (h - algebraMap k F c) := by
    rintro h (rfl | hh | ⟨y, hy, i, hi, rfl⟩)
    · exact ⟨a, memLocalizedPrincipalIdeal_self⟩
    · obtain ⟨b, hb⟩ := CPDeg1_value hF V (hregs h hh)
      let γ : ℕ → k := fun i =>
        if hi : ((minpoly K h).coeff i : F) ∈ V.1 then (CPDeg1_value hF V hi).choose else 0
      have hγ : ∀ i ∈ Finset.range ((minpoly K h).natDegree + 1),
          IsValueAtPlace V ((minpoly K h).coeff i : F) (γ i) := by
        intro i hi
        have hr := hregc h hh i hi
        simp only [γ, dif_pos hr]
        exact (CPDeg1_value hF V hr).choose_spec
      refine ⟨b, memLocalizedPrincipalIdeal_of_simple_root (hsA h hh) hb (minpoly K h).natDegree _ γ (hcA h hh) hγ
        (fun i hi => hcoefI h hh i hi (γ i) (hγ i hi)) (minpoly_sum_eq_zero_and_derivative_ne_zero (K := K) h).1 (hg h hh)⟩
    · obtain ⟨γ, hγ⟩ := CPDeg1_value hF V (hregc y hy i hi)
      exact ⟨γ, hcoefI y hy i hi γ hγ⟩
  exact ⟨a, isUnif_of_local_criterion hreg ha hu0 hfrac hgen hdiv ht⟩

end

end V
end PadicSections
