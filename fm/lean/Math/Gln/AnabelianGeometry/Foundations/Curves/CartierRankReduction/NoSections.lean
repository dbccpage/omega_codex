import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.DegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.CanonicalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem riemannRochDim_le_sub_point_add_one {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) (V : C.CurvePlace₂) : C.ℓ D ≤ C.ℓ (D - C.pnt V) + 1 := by
  obtain ⟨hRR, -⟩ := riemannRoch_and_deg_canonical hU hC Δ
  have h1 := hRR D
  have h2 := hRR (D - C.pnt V)
  have hd : B.HDiv.deg (D - C.pnt V) = B.HDiv.deg D - 1 := by
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub, PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC]
  have he : Δ.K₀ - (D - C.pnt V) = (Δ.K₀ - D) + C.pnt V := by abel
  have hle : Δ.K₀ - D ≤ Δ.K₀ - (D - C.pnt V) := by
    rw [he]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hfd := (hC.2.1.1 (Δ.K₀ - (D - C.pnt V))).1
  have hm : C.ℓ (Δ.K₀ - D) ≤ C.ℓ (Δ.K₀ - (D - C.pnt V)) :=
    Submodule.finrank_mono (PadicSections.G.riemannRochSpace_mono₄ hle)
  omega

theorem riemannRochDim_le_sub_sum_points_add {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) (Q : ℕ → C.CurvePlace₂) (j : ℕ) :
    C.ℓ D ≤ C.ℓ (D - ∑ i ∈ Finset.range j, C.pnt (Q i)) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := riemannRochDim_le_sub_point_add_one hU hC Δ (D - ∑ i ∈ Finset.range j, C.pnt (Q i)) (Q j)
    rw [Finset.sum_range_succ, ← sub_sub]
    omega

def NoSectionsReductionStable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L0 : IntermediateField K Ω, k0 K k Ω ≤ L0 → Algebra.trdeg K L0 < Cardinal.aleph0 →
  ∀ D0 ∈ RationallySpannedDivisors C L0, B.HDiv.deg D0 = 0 → ∀ (e m : ℕ) (Q : ℕ → C.CurvePlace₂), (∀ i, C.IsRationalPointOver (k0 K k Ω) (Q i)) →
    C.ℓ (Δ.K₀ + p ^ e • D0 - ∑ i ∈ Finset.range m, C.pnt (Q i)) = 0 →
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ c ∈ S, ∃ e' : ℕ, c ^ (p ^ e') ∈ L0) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ c ∈ S, s.w.valuation c = 1) →
      C.ℓ (Δ.K₀ + p ^ e • Finsupp.mapDomain rp D0 - ∑ i ∈ Finset.range m, C.pnt (Q i)) = 0

theorem formDimensionReductionStable_of_noSections (hZ0 : NoSectionsReductionStable) : FormDimensionReductionStable := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L0 hL0 htr D0 hD0 hdeg e
  obtain ⟨Q, -, hQp, hQℓ⟩ := PadicSections.G.JacobianConstruction.av p K k Ω hp hU C hC {Δ.K₀ + p ^ e • D0} ∅
  have h0 : C.ℓ (Δ.K₀ + p ^ e • D0 -
      ∑ i ∈ Finset.range (C.ℓ (Δ.K₀ + p ^ e • D0)), C.pnt (Q i)) = 0 := by
    rw [hQℓ _ (Finset.mem_singleton_self _), Nat.sub_self]
  obtain ⟨S, hS0, hSr, hS⟩ := hZ0 p K k Ω hp hU C hC Δ L0 hL0 htr D0 hD0 hdeg e _ Q
    (fun i => (hQp i).1) h0
  refine ⟨S, hS0, hSr, fun s u rd rp hs hRj hun => ?_⟩
  have hk := canonicalDivisorReductionStable_holds p K k Ω hp hU C hC Δ s u rd rp hs hRj
  have hmap : Finsupp.mapDomain rp (Δ.K₀ + p ^ e • D0) =
      Δ.K₀ + p ^ e • Finsupp.mapDomain rp D0 := by
    rw [Finsupp.mapDomain_add, hk, Finsupp.mapDomain_smul]
  have hge := (PadicSections.G.JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hs hRj).2.1 (Δ.K₀ + p ^ e • D0)
  rw [hmap] at hge
  have hle := riemannRochDim_le_sub_sum_points_add hU hC Δ (Δ.K₀ + p ^ e • Finsupp.mapDomain rp D0) Q
    (C.ℓ (Δ.K₀ + p ^ e • D0))
  rw [hS s u rd rp hs hRj hun, zero_add] at hle
  exact le_antisymm hle hge

end PadicSections.G.Mv
