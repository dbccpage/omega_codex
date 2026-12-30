import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PowerRelations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PBasisCombinationValue {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (p : ℕ) (t : C.F)
    {ι : Type} [Fintype ι] (a : ι → Ω) (y : ι → C.F) (j : ι → Fin p) : C.F :=
  ∑ i, algebraMap Ω C.F (a i) * y i ^ p * t ^ (j i : ℕ)

theorem pBasisCombinationValue_derivation_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hd : HasDerivationPBasis p Δ) (L : IntermediateField K Ω)
    {D : Ω → Ω} (hD : DerOn L.toSubfield D) {ι : Type} [Fintype ι] (a : ι → Ω) (y : ι → C.F)
    (j : ι → Fin p) (ha : ∀ i, a i ∈ L) (hy : ∀ i, y i ∈ C.FunctionSubfieldOver L)
    (h0 : PBasisCombinationValue p Δ.t₀ a y j = 0) : PBasisCombinationValue p Δ.t₀ (fun i => D (a i)) y j = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq (a i) hp.pos
  have hsplit : ∀ (c : ι → Ω), PBasisCombinationValue p Δ.t₀ c y j =
      ∑ k : Fin p, (∑ i ∈ Finset.univ.filter (fun i => j i = k),
        algebraMap Ω C.F (c i) * y i ^ p) * Δ.t₀ ^ (k : ℕ) := by
    intro c
    unfold PBasisCombinationValue
    rw [← Finset.sum_fiberwise Finset.univ j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  let B : Fin p → C.F := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i => j i = k), algebraMap Ω C.F (θ i) * y i
  have hB : ∀ k, B k ^ p = ∑ i ∈ Finset.univ.filter (fun i => j i = k),
      algebraMap Ω C.F (a i) * y i ^ p := by
    intro k
    simp only [B]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, ← map_pow, hθ]
  have huniq := hd.2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) 0
  have hB0 : B = 0 := by
    refine huniq.unique ?_ ?_
    · rw [← h0, hsplit]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hB k]
    · simp [zero_pow hp.ne_zero]
  rw [hsplit]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hk : ∑ i ∈ Finset.univ.filter (fun i => j i = k), algebraMap Ω C.F (a i) * y i ^ p = 0 := by
    rw [← hB k, hB0, Pi.zero_apply, zero_pow hp.ne_zero]
  rw [sum_derivation_mul_pow_eq_zero hp hU hC L hD _ a y (fun i _ => ha i) (fun i _ => hy i) hk, zero_mul]

end PadicSections.G.Mv
