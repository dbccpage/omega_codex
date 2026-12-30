import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PoleChebotarev.CommonRootEstimates
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.Continuity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.DeterminantAndTrace
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

open scoped Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem continuous_tau₂ {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W) :
    Continuous fun g => j (HE.tau W g) := by
  have hj : Continuous j := IsModuleTopology.continuous_of_linearMap (R := ℚ_[l]) j.toLinearMap
  have he : ∀ i k, Continuous fun g => j ((W g : Matrix (Fin 2) (Fin 2) E) i k) :=
    fun i k => hj.comp (hW.1.1 i k)
  have hd := continuous_algHom_det_rep j W hW
  simp only [HE.tau, map_div₀, map_pow]
  refine Continuous.div ?_ hd ?_
  · simp only [Matrix.trace_fin_two, map_add]; exact ((he 0 0).add (he 1 1)).pow 2
  · intro g h0
    have hu : IsUnit (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (W g).isUnit
    have : Matrix.det (W g : Matrix (Fin 2) (Fin 2) E) = 0 :=
      (j : E →+* EllAdicAlgClosure l).injective (by rw [map_zero]; exact h0)
    exact hu.ne_zero this

theorem normalizedTrace_eq_trace_normalizedRepMatrix {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (g : HE.GK C) : y0 j W s g = (normalizedRepMatrix j W s g).trace := by
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  unfold y0
  rw [dualInvariantsVanishOpen_tr j W s g]
  field_simp

theorem norm_normalizedTrace_le_one {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hW : IsUnramifiedOneModCube l W) (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (hs1 : ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (g : HE.GK C) : ‖y0 j W s g‖ ≤ 1 := by
  rw [normalizedTrace_eq_trace_normalizedRepMatrix, Matrix.trace_fin_two]
  have hl : ‖(l : EllAdicAlgClosure l)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l).le
  have hii : ∀ i : Fin 2, ‖normalizedRepMatrix j W s g i i‖ ≤ 1 := by
    intro i
    have hc := dualInvariantsVanishOpen_close j W hW s hs1 g i i
    rw [Matrix.one_apply_eq] at hc
    have e : normalizedRepMatrix j W s g i i = (normalizedRepMatrix j W s g i i - 1) + 1 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc.trans hl) (by simp))
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hii 0) (hii 1))

theorem exists_unit_orderOf_eq (l : ℕ) [Fact l.Prime] (R : ℕ) (hR : 0 < R) :
    ∃ u : (EllAdicAlgClosure l)ˣ, orderOf u = R := by
  haveI : NeZero (R : EllAdicAlgClosure l) := ⟨by exact_mod_cast hR.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (EllAdicAlgClosure l) R
  refine ⟨(hζ.isUnit hR.ne').unit, ?_⟩
  have h2 : IsPrimitiveRoot (hζ.isUnit hR.ne').unit R := by
    rw [← IsPrimitiveRoot.coe_units_iff]; simpa using hζ
  exact h2.eq_orderOf.symm

theorem geometric_apply_eq_self_of_pow_card_pow_eq {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {p : ℕ}
    (hp : p.Prime) [CharP ka p] (R : ℕ) (hR : 0 < R) (h : HE.GK K) (hh : h ∈ HE.barPart p ⊤) :
    ∀ c : HE.Cl K, c ^ (Nat.card ka ^ R) = c → h c = c := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨a, -, ha⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (a : ℕ) := by rw [Nat.card_eq_fintype_card, ha]
  intro c hc
  refine hh.2 c ⟨(a : ℕ) * R, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero a.ne_zero hR.ne'), ?_⟩
  rw [pow_mul, ← hq]; exact hc

end FunctionFieldLFunctionRoots
end G
end PadicSections
