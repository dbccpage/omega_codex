import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.IntegrallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.CommonIndependentFamily

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FiE

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem InfiniteFibreQuotient.rep {C : Cv K Ω} {L' : IntermediateField K Ω} {G : C.F} (hG : G ∈ C.FunctionSubfieldOver L') :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → C.F) (a b : ι → Ω), (∀ x, v x ∈ C.F₀) ∧
      LinearIndependent K v ∧ (∀ x, a x ∈ L') ∧ (∀ x, b x ∈ L') ∧ (∃ x₀, b x₀ = 1) ∧
      G * ∑ x, algebraMap Ω C.F (b x) * v x = ∑ x, algebraMap Ω C.F (a x) * v x := by
  obtain ⟨A, hA, B, hB, hB0, hGB⟩ := exists_frac_constantExtensionSubalgebra (F₀ := C.F₀) (L := L') hG
  have hw : ∀ i : Fin 2, IsConstantCombination C.F₀ L' (![A, B] i) := by
    intro i; fin_cases i
    · exact isConstantCombination_of_mem_constantExtensionSubalgebra hA
    · exact isConstantCombination_of_mem_constantExtensionSubalgebra hB
  obtain ⟨ι, hι, v, c, hv0, hvK, hcL, hwe⟩ := exists_common_independent_family C.F₀ L' ![A, B] hw
  have eA : A = ∑ x, algebraMap Ω C.F (c 0 x) * v x := hwe 0
  have eB : B = ∑ x, algebraMap Ω C.F (c 1 x) * v x := hwe 1
  have hx₀ : ∃ x₀, c 1 x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hB0
    rw [eB]
    exact Finset.sum_eq_zero fun x _ => by rw [hcon x, map_zero, zero_mul]
  obtain ⟨x₀, hx₀⟩ := hx₀
  let β := c 1 x₀
  refine ⟨ι, hι, v, fun x => c 0 x / β, fun x => c 1 x / β, hv0, hvK,
    fun x => L'.div_mem (hcL 0 x) (hcL 1 x₀), fun x => L'.div_mem (hcL 1 x) (hcL 1 x₀),
    ⟨x₀, div_self hx₀⟩, ?_⟩
  have hs : ∀ d : ι → Ω, ∑ x, algebraMap Ω C.F (d x / β) * v x =
      algebraMap Ω C.F β⁻¹ * ∑ x, algebraMap Ω C.F (d x) * v x := by
    intro d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_eq_mul_inv, map_mul]; ring
  rw [hs, hs, ← eA, ← eB, ← hGB]; ring

theorem InfiniteFibreQuotient.mem_valuationSubring_of_quotient_representation {C : Cv K Ω} (hC : C.IsCurveModel) {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) {ι : Type} [Fintype ι]
    {v : ι → C.F} {a b : ι → Ω} (hv0 : ∀ x, v x ∈ C.F₀) (hvK : LinearIndependent K v)
    (ha : ∀ x, a x ∈ s.w) (hb : ∀ x, b x ∈ s.w) {x₀ : ι} (hb1 : b x₀ = 1) {G : C.F}
    (hG : G * ∑ x, algebraMap Ω C.F (b x) * v x = ∑ x, algebraMap Ω C.F (a x) * v x) : G ∈ u := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hRj
  have hvu : ∀ x, ∃ h : v x ∈ u, rd ⟨v x, h⟩ = v x := fun x =>
    h4 (v x) (Subfield.subset_closure (Or.inl (hv0 x)))
  choose hvu hrv using hvu
  choose hau hra using fun x => h3 (a x) (ha x)
  choose hbu hrb using fun x => h3 (b x) (hb x)
  let D : u := ∑ x, ⟨_, hbu x⟩ * ⟨v x, hvu x⟩
  let N : u := ∑ x, ⟨_, hau x⟩ * ⟨v x, hvu x⟩
  have hD : (D : C.F) = ∑ x, algebraMap Ω C.F (b x) * v x := by
    simp only [D, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
  have hN : (N : C.F) = ∑ x, algebraMap Ω C.F (a x) * v x := by
    simp only [N, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
  have hrD : rd D = ∑ x, algebraMap Ω C.F (s.ρ ⟨b x, hb x⟩) * v x := by
    simp only [D, map_sum, map_mul, hrb, hrv]
  have hli : LinearIndependent Ω v := by
    let e := Fintype.equivFin ι
    have h6 := hC.2.2.2.2.2.1 (Fintype.card ι) (v ∘ e.symm) (fun i => hv0 _)
      (hvK.comp e.symm e.symm.injective)
    have := h6.comp e e.injective
    simpa [Function.comp_def] using this
  have hrD0 : rd D ≠ 0 := by
    rw [hrD]
    intro h0
    have h0' : ∑ x, (s.ρ ⟨b x, hb x⟩) • v x = 0 := by
      rw [← h0]; exact Finset.sum_congr rfl fun x _ => (Algebra.smul_def _ _)
    have := (Fintype.linearIndependent_iff.mp hli) _ h0' x₀
    have e1 : s.ρ ⟨b x₀, hb x₀⟩ = 1 := by
      have : (⟨b x₀, hb x₀⟩ : s.w) = 1 := Subtype.ext hb1
      rw [this, map_one]
    rw [e1] at this
    exact one_ne_zero this
  have hunit : IsUnit D := isUnit_of_map_unit rd D (Ne.isUnit hrD0)
  obtain ⟨e, he⟩ := hunit.exists_right_inv
  have : G = (N * e : u) := by
    have he' : (D : C.F) * (e : C.F) = 1 := by
      have := congrArg Subtype.val he; simpa using this
    calc G = G * ((D : C.F) * e) := by rw [he', mul_one]
      _ = (G * D) * e := by ring
      _ = ((N * e : u) : C.F) := by rw [hD, hG, ← hN]; rfl
  rw [this]; exact (N * e).2

end FiE

end PadicSections.G.Mv
