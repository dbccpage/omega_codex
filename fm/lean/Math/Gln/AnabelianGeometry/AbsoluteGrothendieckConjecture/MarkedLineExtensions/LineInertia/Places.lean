import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.QuadraticConjugation

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem ge_int_mem {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω} (hz : IsIntegral K z) :
    z ∈ O := by
  obtain ⟨p, hp, hpz⟩ := hz
  let f : K →+* O := (algebraMap K Ω).codRestrict O hK
  have hO : IsIntegral O z := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact hpz⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  rw [← hy]; exact y.2

theorem ge_A_mem {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) (c : AA K Ω) :
    algebraMap (AA K Ω) Ω c ∈ O := ge_int_mem hK (mem_algebraicClosure_iff'.1 c.2)

variable [CharZero K]

instance instCharZeroAlgebraicConstants : CharZero (AA K Ω) := charZero_of_injective_algebraMap (algebraMap K (AA K Ω)).injective

def pl (O : ValuationSubring Ω) (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) : Place (AA K Ω) (RatFunc (AA K Ω)) :=
  ⟨O.comap (algebraMap (RatFunc (AA K Ω)) Ω), fun c ↦ by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact ge_A_mem hK c, hne⟩

abbrev xm (a : AA K Ω) : RatFunc (AA K Ω) := RatFunc.X - algebraMap (AA K Ω) (RatFunc (AA K Ω)) a

theorem algebraMap_xm_eq_X_sub (a : AA K Ω) :
    algebraMap (RatFunc (AA K Ω)) Ω (xm a) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a := by
  rw [map_sub, ge_phi_X, ← IsScalarTower.algebraMap_apply]

theorem xm_ne_zero (a : AA K Ω) : xm a ≠ 0 := by
  rw [xm, sub_ne_zero]
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at this
  exact one_ne_zero this

theorem ge_at {O : ValuationSubring Ω} {a : Ω} (h : IsPlaceOverPoint K O a) : ∃ a' : AA K Ω, algebraMap (AA K Ω) Ω a' = a ∧
    ∃ hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤, 0 < ord (pl O h.2.1 hne) (xm a') ∧
      IsUnif (pl O h.2.1 hne) (xm a') := by
  obtain ⟨a', rfl⟩ := ge_alg_mem h.1
  have h2 := h.2.2
  rw [ValuationSubring.mem_nonunits_iff, ← algebraMap_xm_eq_X_sub] at h2
  have hx0 : algebraMap (RatFunc (AA K Ω)) Ω (xm a') ≠ 0 := (_root_.map_ne_zero _).2 (xm_ne_zero a')
  have hinv : (xm a')⁻¹ ∉ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by
    rw [ValuationSubring.mem_comap, map_inv₀]; exact (valuation_lt_one_iff_inv_not_mem₃ O hx0).1 h2
  have hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤ := fun e ↦ hinv (by rw [e]; trivial)
  have hmem : xm a' ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by
    rw [ValuationSubring.mem_comap]; exact O.valuation_le_one_iff _ |>.1 h2.le
  have hpos : 0 < ord (pl O h.2.1 hne) (xm a') :=
    (in_one_le_iff (pl O h.2.1 hne) (xm_ne_zero a')).2 ⟨hmem, hinv⟩
  exact ⟨a', rfl, hne, hpos, isUnif_of_ord _ (in_zero hpos).1⟩

theorem place_eq_of_ord_xm_pos {a : AA K Ω} {V W : Place (AA K Ω) (RatFunc (AA K Ω))} (hV : 0 < ord V (xm a))
    (hW : 0 < ord W (xm a)) : V = W := by
  by_contra hne
  exact absurd hW (not_lt.2 ((in_zero hV).2 W (Ne.symm hne)))

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
