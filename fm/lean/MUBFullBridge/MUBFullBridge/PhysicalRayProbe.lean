import MUBFullBridge.BraPerturbation
import MUBFullBridge.QuaternionicBridge

/-! An explicit normalized representative in the physical bra kernel of the
positive family-zero component for every chart phase. -/
namespace MUBFullBridge.QuaternionicBridge
noncomputable section

def twoEntryRay : RayVector :=
  ![0, 0, ((Real.sqrt 2 / 2 : ℝ) : Quaternion ℝ),
    ((Real.sqrt 2 / 2 : ℝ) : Quaternion ℝ), 0, 0]

theorem twoEntryRay_normalized : Normalized twoEntryRay := by
  change (∑ i, Quaternion.normSq (twoEntryRay i)) = 1
  simp [twoEntryRay, Fin.sum_univ_succ, Quaternion.normSq_coe]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem opposite_middle_entries (m : Bool) (u : ℂ) :
    equalSignRay false false m u 3 = -equalSignRay false false m u 2 := by
  let h : ℂ := ⟨0, Real.sqrt 2 / 2⟩
  have ha : equalSignA false false m u 3 = -equalSignA false false m u 2 := by
    change rayPhase m * -(u*(1*h)) = -(rayPhase m*(u*h))
    ring
  have hb : equalSignB false false m u 3 = -equalSignB false false m u 2 := by
    change rayPhase m * -(u*h) = -(rayPhase m*(u*(star (1:ℂ)*h)))
    simp
  apply Quaternion.ext <;> simp [equalSignRay, ha, hb] <;> rfl

theorem twoEntryRay_orthogonal (u : ℂ) (m : Bool) :
    innerH (equalSignRay false false m u) twoEntryRay = 0 := by
  let q := equalSignRay false false m u
  let w : Quaternion ℝ := ((Real.sqrt 2 / 2 : ℝ) : Quaternion ℝ)
  change (∑ i, star (q i) * twoEntryRay i) = 0
  have hf : (∑ i, star (q i) * twoEntryRay i) = star (q 2)*w + star (q 3)*w := by
    simp [twoEntryRay, w, Fin.sum_univ_succ]
  rw [hf, show q 3 = -q 2 from opposite_middle_entries m u]
  have hneg : star (-(q 2)) * w = -(star (q 2) * w) :=
    (congrArg (fun x : Quaternion ℝ => x*w) (_root_.star_neg (q 2))).trans (neg_mul (star (q 2)) w)
  exact (congrArg (fun x => star (q 2) * w + x) hneg).trans (add_neg_cancel (star (q 2)*w))

/-- At the East endpoint of the first deposited cell the constructed ray
has physical trace one and satisfies both quaternionic bra equations. -/
theorem first_east_ray_probe :
    Normalized twoEntryRay ∧
    (∀ m, innerH (equalSignRay false false m (cayley .east (-1))) twoEntryRay = 0) ∧
    (∑ k : Fin 6, rayMinor twoEntryRay (.inl k) (.inr k)) = 1 :=
  ⟨twoEntryRay_normalized, twoEntryRay_orthogonal _, normalized_physical_trace _ twoEntryRay_normalized⟩

#print axioms first_east_ray_probe
end
end MUBFullBridge.QuaternionicBridge
