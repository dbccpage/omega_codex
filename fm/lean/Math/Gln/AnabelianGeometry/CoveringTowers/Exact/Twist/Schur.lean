import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Schur

open Matrix

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

theorem exists_trace_pow_ne_zero {A : Matrix (Fin d) (Fin d) (PadicAlgCl p)} (hA : IsUnit A) :
    ∃ j ≠ 0, (A ^ j).trace ≠ 0 := by
  by_contra! h
  have := congrArg trace A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, trace_sum, Finset.sum_range_succ'] at this
  have h₀ : A.charpoly.coeff 0 = 0 := by simpa [h, NeZero.ne d] using this
  simp [isUnit_iff_isUnit_det, det_eq_sign_charpoly_coeff, h₀] at hA

theorem exists_trace_mul_ne_zero {ι : Type*} {x : ι → Matrix (Fin d) (Fin d) (PadicAlgCl p)}
    (hx : Submodule.span (PadicAlgCl p) (Set.range x) = ⊤) {A : Matrix (Fin d) (Fin d) (PadicAlgCl p)}
    (hA : IsUnit A) : ∃ i, (A * x i).trace ≠ 0 := by
  by_contra! h
  exact hA.ne_zero (Burnside.eq_of_trace_mul_eq hx (by simpa using h))

theorem exists_twist {C H : Type} [Group C] [Group H] (f : C →* H)
    (r r' : H →* Matrix (Fin d) (Fin d) (PadicAlgCl p))
    (hr : Submodule.span (PadicAlgCl p) (Set.range (r.comp f)) = ⊤) (κ : C →* PadicAlgCl p)
    (hκ : ∀ c, (r' (f c)).trace = κ c * (r (f c)).trace)
    (hf : ∀ a c, ∃ c', f c' = a⁻¹ * f c * a ∧ κ c' = κ c) :
    ∃ ω : H →* PadicAlgCl p, (∀ c, ω (f c) = κ c) ∧ ∀ a, (r' a).trace = ω a * (r a).trace := by
  have h₀ c : κ c ≠ 0 := ((Group.isUnit c).map κ).ne_zero
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq _ (twistBy (invMonoidHom.comp κ) (r'.comp f)) hr
    fun c => by simp [twistBy, hκ, h₀]
  let s : H →* Matrix (Fin d) (Fin d) (PadicAlgCl p) :=
    ⟨⟨fun a => u⁻¹.val * r' a * u.val, by simp only [map_one, mul_one, u.inv_mul]⟩,
      fun a b => by simp only [map_mul, mul_assoc, u.mul_inv_cancel_left]⟩
  have hs c : s (f c) = κ c • r (f c) := by
    have : r' (f c) = _ := (inv_smul_eq_iff₀ (h₀ c)).1 (hu c)
    change u⁻¹.val * r' (f c) * u.val = _
    simp only [this, mul_smul_comm, smul_mul_assoc, mul_assoc, u.inv_mul_cancel_left, u.inv_mul, mul_one,
      MonoidHom.comp_apply]
  have (a : H) : ∃ t : PadicAlgCl p, s a = t • r a := by
    choose c' hc' hκ' using hf a⁻¹
    have h c : a * f c = f (c' c) * a := by rw [hc']; group
    refine Burnside.exists_eq_smul_of_intertwines (y := fun c => r (f (c' c))) hr ((Group.isUnit a).map r)
      (fun c => by simpa using congrArg r (h c)) fun c => smul_right_injective _ (h₀ c) ?_
    simpa only [map_mul, hs, hκ', mul_smul_comm, smul_mul_assoc, MonoidHom.comp_apply] using
      congrArg s (h c)
  choose ω hω using this
  have unique {a t} (h : s a = t • r a) : ω a = t :=
    smul_left_injective _ ((Group.isUnit a).map r).ne_zero ((hω a).symm.trans h)
  refine ⟨⟨⟨ω, unique (by simp)⟩, fun a b => unique ?_⟩, fun c => unique (hs c), fun a => ?_⟩
  · rw [map_mul, map_mul, hω, hω, smul_mul_smul_comm]
  · exact (trace_units_conj' u _).symm.trans ((congrArg trace (hω a)).trans (trace_smul ..))

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Schur
