import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open ProPGrothendieck.IR
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem a_ex [IsTopologicalGroup P] (O : OpenSubgroup P) {l : O → ℂ_[p]} (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅) : ∃ l', SurfaceGroupOuterActions.C.IsZeroExtendedHom O.toSubgroup l' ∧ ∀ y : O, l' y = l y :=
  have e (y : O) := Subtype.val_injective.extend_apply l 0 y
  have z y (o : y ∉ O) : Function.extend Subtype.val l 0 y = 0 := Function.extend_apply' _ _ _ (by simpa)
  ⟨Function.extend Subtype.val l 0, ⟨continuousOn_univ.1 (Set.union_compl_self (O : Set P) ▸ ((continuousOn_iff_continuous_domRestrict (f := Function.extend Subtype.val l 0)).2 (h.1.congr fun y => (e y).symm)).union_of_isClosed (continuousOn_const.congr z) O.isClosed O.isOpen.isClosed_compl), z,
    fun y u y' u' => (e (⟨y, u⟩ * ⟨y', u'⟩)).trans ((h.2.1 _ _).trans (congrArg₂ (· + ·) (e ⟨y, u⟩).symm (e ⟨y', u'⟩).symm))⟩, e⟩
theorem coboundary_of_vanish_on_powers {ψ : P →* ℂ_[p]} {c} (m : c ∈ ContinuousTwistedCocycles ψ) (h : ∀ y, ψ y = 1 → ∃ k > 0, c (y ^ k) = 0) : c ∈ TwistedCoboundaries ψ := by
  have a := (mem_continuousTwistedCocycles_iff₂.1 m).2
  replace h y (o : ψ y = 1) : c y = 0 := by
    obtain ⟨k, k0, z⟩ := h y o
    have q (k : ℕ) : c (y ^ k) = k * c y := k.rec (by simpa using a 1 1) fun k i => by rw [pow_succ', a, i, o]; push_cast; ring
    simpa [q, k0.ne'] using z
  by_cases! e : ∀ y, ψ y = 1
  · exact (funext fun y => h y (e y) : c = 0) ▸ zero_mem _
  obtain ⟨y, e⟩ := e
  refine Submodule.mem_span_singleton.2 ⟨c y / (ψ y - 1), funext fun x => ?_⟩
  have o : ψ (x * y * (y * x)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ψ x), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have := a (x * y * (y * x)⁻¹) (y * x)
  rw [inv_mul_cancel_right, h _ o, o, a, a] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 e)]; linear_combination this
end ProPGrothendieck.MonodromyTensorLemmas.A
