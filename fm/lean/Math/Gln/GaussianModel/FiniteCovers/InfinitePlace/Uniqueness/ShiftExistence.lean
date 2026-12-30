import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.QuaternionForms.LocalFactors.UnitaryDecomposition

namespace FiniteCoverTheory.HasShifts
open QuaternionForms QuaternionForms.Factors Complex Submodule QuaternionForms.Spin InnerProductSpace Quaternion
open GaussianFoundations.Lie.S3 (J)
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem exists_of_unitary {π : Representation ℂ WeilReal V} (u : IsUnitaryRep π) : ∃ L, HasShifts (fun g => (π g).trace ℂ V) L := by
  refine induct (P := (∃ L, HasShifts · L)) u ⟨_, .zero⟩ (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) fun U s n => ?_
  let i : Multiplicative ℝ × Circle →* WeilReal := polar.comp (.prodMap (.id _) (ofCircle.codRestrict pin fun z => circle_le_pin ⟨z, rfl⟩))
  let j := polar (1, ⟨J, mem_pin'.2 ⟨1, by simp⟩⟩)
  have vi (a) : (i a).1.1 = Real.exp (a.1.toAdd / 2) • (ofCircle a.2).1 := rfl
  have vj : j.1.1 = J.1 := by simp [j, coe_polar]
  have vji (a) : (j * i a).1.1 = Real.exp (a.1.toAdd / 2) • (J * ofCircle a.2).1 := congr($vj * $(vi a)).trans (mul_smul_comm ..)
  have all {P : WeilReal → Prop} (h : ∀ a, P (i a)) (k : ∀ a, P (j * i a)) : ∀ w, P w := polar_surjective.forall.2 fun ⟨t, q, m⟩ => by
    obtain ⟨z, rfl | rfl⟩ := mem_pin'.1 m
    exacts [h (t, z), (Subtype.ext (Units.ext (vji (t, z))) : _ = polar (t, ⟨_, m⟩)) ▸ k (t, z)]
  have swap (a) : i a * j = j * i (a.1, a.2⁻¹) := Subtype.ext (Units.ext (by rw [vji, ← ofCircle_mul_J]; exact congr($(vi a) * $vj).trans (smul_mul_assoc ..)))
  have sq : j * j = i (1, -1) := Subtype.ext (Units.ext (by simp [vi, vj]; ext <;> simp))
  obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen u i (continuous_polar.comp (continuous_id.prodMap
    (continuous_ofCircle.subtype_mk fun z => circle_le_pin ⟨z, rfl⟩))) s n
  obtain ⟨β, b⟩ := real_char (fun t => ψ (.ofAdd t, 1)) (c.comp (continuous_ofAdd.prodMk continuous_const)) (by simp [← map_mul])
  obtain ⟨k, f⟩ := circle_char (ψ.comp (.inr _ _)) (c.comp (.prodMk_right _))
  replace e (a) : π (i a) x = (exp (β * a.1.toAdd * I) * a.2.1 ^ k) • x := by
    rw [e, show ψ a = ψ (.ofAdd a.1.toAdd, 1) * ψ.comp (.inr _ _) a.2 by simp [← map_mul], b, f]; simp
  clear_value i j
  have e' (a) : π (i a) (π j x) = (exp (β * a.1.toAdd * I) * (a.2.1 ^ k)⁻¹) • π j x := by
    rw [← Module.End.mul_apply, ← map_mul, swap, map_mul, Module.End.mul_apply, e]; simp
  have jj : π j (π j x) = (-1 : ℂ) ^ k • x := by rw [← Module.End.mul_apply, ← map_mul, sq, e]; simp
  have ph (a) : WeilReal.phase (i a) = a.2 := by simp [phase_eq (vi a)]
  have ph' (a) : WeilReal.phase (j * i a) = 0 := by simp [phase_eq (vji a)]
  obtain rfl | k₀ := eq_or_ne k 0
  · obtain ⟨y, ε, m, ne, sign, e, f⟩ : ∃ (y : V) (ε : ℂ), y ∈ U ∧ y ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ π j y = ε • y ∧ ∀ a, π (i a) y = exp (β * a.1.toAdd * I) • y := by
      by_cases z : π j x + x = 0
      · exact ⟨x, -1, m, ne, by simp [eq_neg_of_add_eq_zero_left z, e]⟩
      · exact ⟨_, 1, add_mem (s j x m) m, z, by simp [jj, e, e', add_comm]⟩
    have f' (a) : π (j * i a) y = (exp (β * a.1.toAdd * I) * ε) • y := by simp [f, e, smul_smul]
    refine ⟨ℂ ∙ y, by simpa, by simpa, fun g => show _ ≤ (ℂ ∙ y).comap (π g) from (span_singleton_le_iff_mem ..).2 <| mem_span_singleton.2 <|
      all (P := fun g => ∃ c : ℂ, c • y = π g y) (fun a => ⟨_, (f a).symm⟩) (fun a => ⟨_, (f' a).symm⟩) g, ?_⟩
    have eq {χ L} (b : HasShifts χ L) (e : ∀ w, χ w = char π (ℂ ∙ y) w) : ∃ L, HasShifts (char π (ℂ ∙ y)) L := ⟨L, funext e ▸ b⟩
    obtain rfl | rfl := sign
    · refine eq (.one β) (all (fun a => ?_) fun a => ?_) <;> simp [char_eigen ne (f a), char_eigen ne (f' a), pos_eq (vi a), pos_eq (vji a)]
    · refine eq (.sign β) (all (fun a => ?_) fun a => ?_) <;> simp [char_eigen ne (f a), char_eigen ne (f' a), pos_eq (vi a), pos_eq (vji a), ph, ph']
  have o : ⟪x, π j x⟫_ℂ = 0 := by
    have := u.inner (i (1, .exp (Real.pi / 2 / k))) x (π j x)
    rw [e, e', Circle.coe_exp, ← exp_int_mul, show (k : ℂ) * (((Real.pi / 2 / k : ℝ)) * I) = Real.pi / 2 * I by push_cast; field_simp] at this
    simpa [inner_smul_left, inner_smul_right, ← mul_assoc, _root_.neg_eq_self] using this
  have ne' : π j x ≠ 0 := by rwa [← norm_ne_zero_iff, u.norm, norm_ne_zero_iff]
  have m₁ : x ∈ (ℂ ∙ x) ⊔ (ℂ ∙ π j x) := mem_sup_left (mem_span_singleton_self _)
  have m₂ : π j x ∈ (ℂ ∙ x) ⊔ (ℂ ∙ π j x) := mem_sup_right (mem_span_singleton_self _)
  refine ⟨(ℂ ∙ x) ⊔ (ℂ ∙ π j x), by simp [m, s j x m], by simp [ne], fun g => ?_, _,
    (congrArg (HasShifts · _) (funext (all (fun a => ?_) fun a => ?_))).mp (induced β (Int.natAbs_pos.2 k₀))⟩
  · change _ ≤ ((ℂ ∙ x) ⊔ (ℂ ∙ π j x)).comap (π g)
    simp only [sup_le_iff, span_singleton_le_iff_mem, mem_comap]
    revert g; apply all <;> simp [e, e', jj, smul_mem, m₁, m₂]
  all_goals rw [char_sup (isOrtho_span.2 (by simpa)), Pi.add_apply]
  · rw [char_eigen ne (e a), char_eigen ne' (e' a), pos_eq (vi a), ph, re_eq_add_conj, map_pow, ← Circle.coe_inv_eq_conj]
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;> simp <;> ring
  · simp [ph', k₀, char_line ne, char_line ne', e, e', jj, o, inner_eq_zero_symm.1 o]

end FiniteCoverTheory.HasShifts
