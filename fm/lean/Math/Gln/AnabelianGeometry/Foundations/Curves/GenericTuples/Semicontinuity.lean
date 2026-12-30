import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mapDomain_eq_self_of_fixed_on_support {α : Type} (rp : α → α) (D : α →₀ ℤ) (h : ∀ V ∈ D.support, rp V = V) :
    Finsupp.mapDomain rp D = D := by
  rw [Finsupp.mapDomain_congr (g := id) h, Finsupp.mapDomain_id]

theorem mapDomain_EP {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (P : Fin C.g → C.CurvePlace₂) :
    Finsupp.mapDomain rp (C.PlaceSumDivisor₂ P) = C.PlaceSumDivisor₂ (fun j => rp (P j)) := by
  unfold Cv.PlaceSumDivisor₂
  change Finsupp.mapDomain.addMonoidHom rp (∑ j, Finsupp.single (P j) 1) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finsupp.mapDomain_single

theorem ell_add_generic_tupleDivisor_le (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints L P) (A : C.Dv)
    (hA : ∀ V ∈ A.support, C.IsRationalPointOver L V) (Q : Fin C.g → C.CurvePlace₂) :
    C.ℓ (A + C.PlaceSumDivisor₂ P) ≤ C.ℓ (A + C.PlaceSumDivisor₂ Q) := by
  obtain ⟨s, hsL, hs⟩ := genericTuple_specializes hXt hJ8 hJR p K k Ω hp hU C hC L hL P hP Q
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hsk
  have hrpP : ∀ j, rp (P j) = Q j := hs u rd rp hRj
  have hfix : ∀ V ∈ A.support, rp V = V := fun V hV =>
    (hJ8 p K k Ω hp hU C hC s u rd rp hsk hRj).2.1 L V hsL hL (hA V hV)
  have hle := (hJ8L p K k Ω hp hU C hC s u rd rp hsk hRj).2.1 (A + C.PlaceSumDivisor₂ P)
  have e : Finsupp.mapDomain rp (A + C.PlaceSumDivisor₂ P) = A + C.PlaceSumDivisor₂ Q := by
    rw [Finsupp.mapDomain_add, mapDomain_eq_self_of_fixed_on_support rp A hfix, mapDomain_EP]
    simp only [hrpP]
  rw [e] at hle
  exact hle

end PadicSections.G.ThetaVarieties
