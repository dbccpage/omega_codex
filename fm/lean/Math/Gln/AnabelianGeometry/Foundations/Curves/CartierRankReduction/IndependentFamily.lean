import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.CommonIndependentFamily
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.IndependentReductions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem linearIndependent_of_frobenius_pow {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ} [CharP F p]
    (hp : p.Prime) {ι : Type} [Fintype ι] (x : ι → F) (E : ℕ)
    (hx : LinearIndependent Ω (fun i => x i ^ p ^ E)) : LinearIndependent Ω x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg i
  have hq : p ^ E ≠ 0 := pow_ne_zero E hp.ne_zero
  have h1 : ∑ j, (g j ^ p ^ E) • x j ^ p ^ E = 0 := by
    have h : (∑ j, g j • x j) ^ p ^ E = 0 := by rw [hg]; exact zero_pow hq
    rw [sum_pow_char_pow] at h
    simpa only [smul_pow] using h
  exact (pow_eq_zero_iff hq).1 (hx _ h1 i)

theorem linearIndependent_frobenius_pow {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] {p : ℕ}
    [CharP F p] (hp : p.Prime) {ι : Type} [Fintype ι] (x : ι → F) (E : ℕ)
    (hx : LinearIndependent Ω x) : LinearIndependent Ω (fun i => x i ^ p ^ E) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg i
  have hq : p ^ E ≠ 0 := pow_ne_zero E hp.ne_zero
  choose r hr using fun j => IsAlgClosed.exists_pow_nat_eq (g j) (Nat.pos_of_ne_zero hq)
  have h1 : (∑ j, r j • x j) ^ p ^ E = 0 := by
    rw [sum_pow_char_pow]; simp only [smul_pow, hr]; exact hg
  have h2 := (pow_eq_zero_iff hq).1 h1
  rw [← hr i, hx r h2 i, zero_pow hq]

theorem linearIndependent_mul_right_iff {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ι : Type} [Fintype ι]
    (x : ι → F) {B : F} (hB : B ≠ 0) :
    LinearIndependent Ω (fun i => x i * B) ↔ LinearIndependent Ω x := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have key : ∀ g : ι → Ω, ∑ i, g i • (x i * B) = (∑ i, g i • x i) * B := by
    intro g; rw [Finset.sum_mul]; simp only [smul_mul_assoc]
  constructor
  · intro h g hg; apply h g; rw [key, hg, zero_mul]
  · intro h g hg; apply h g; rw [key] at hg; exact (mul_eq_zero.1 hg).resolve_right hB

theorem linearIndependent_reduction_of_family {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hC : C.IsCurveModel)
    (L0 : IntermediateField K Ω) {n : ℕ} (w : Fin n → C.F) (hw : ∀ i, w i ∈ ConstantExtensionSubalgebra C.F₀ L0) :
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ a ∈ S, a ∈ L0) ∧
    ∀ (L1 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
      (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong L1 s u rd rp → (∀ a ∈ S, s.w.valuation a = 1) →
      ∃ hw' : ∀ i, w i ∈ u, LinearIndependent Ω w →
        LinearIndependent Ω (fun i => rd ⟨w i, hw' i⟩) := by
  obtain ⟨ι, _, v, c, hv, hvK, hc, hwe⟩ :=
    exists_common_independent_family C.F₀ L0 w (fun i => isConstantCombination_of_mem_constantExtensionSubalgebra (hw i))
  have hvΩ : LinearIndependent Ω v := by
    let e := Fintype.equivFin ι
    have h := hC.2.2.2.2.2.1 (Fintype.card ι) (v ∘ e.symm) (fun i => hv _)
      (hvK.comp _ e.symm.injective)
    have h2 := h.comp e e.injective
    simpa [Function.comp_def] using h2
  obtain ⟨S, h0, hSL, hS⟩ := linearIndependent_reduction_of_combinations L0 v hv hvΩ c hc
  obtain rfl : w = fun i => ∑ x, algebraMap Ω C.F (c i x) * v x := funext hwe
  exact ⟨S, h0, hSL, hS⟩

end PadicSections.G.Mv
