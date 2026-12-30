import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AdditiveFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem genusZero_FS_holds : HomsSeparateCosets := by
  intro p _ X V N g o n le hg
  by_contra! H
  have := Subgroup.quotient_finite_of_isOpen N o
  have := Fintype.ofFinite (X.Q ⧸ N)
  have oV : IsOpen (V : Set X.Q) := Subgroup.isOpen_mono le o
  have key (u : X.Q) (i : X.I) : ∃ h : X.Q ⧸ N → ℤ_[p], ∀ (y : X.Q) k, h (y * X.z k) - h y =
      if k = i then (if g⁻¹ * y * u ∈ V then 1 else 0) - if y * u ∈ V then 1 else 0 else 0 := by
    obtain ⟨f, c, a, b⟩ := exists_leftAdditive_generator_differences o fun x => if x.2 = i then (if x.1.out * u ∈ V then 1 else 0) else 0
    have e (y : X.Q) : (y : X.Q ⧸ N).out * u ∈ V ↔ y * u ∈ V := by
      rw [← V.mul_mem_cancel_left (le (QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (y : X.Q ⧸ N)).symm)), ← mul_assoc, div_mul_cancel]
    simp only [e] at b
    have d (v) (m : v ∈ V) (y) : f (v * y) = f v + f y := by
      have := mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{y | ∀ x, f (v * (x * y)) - f (x * y) = f (v * x) - f x}, fun s t x => by rw [← mul_assoc x, t, s]⟩, fun x => by rw [mul_one]⟩ (by
        show IsClosed {y | ∀ x, _}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const) (fun k x => by
          rw [← mul_assoc, b, b, mul_assoc, V.mul_mem_cancel_left m]; ring) y 1
      have f1 : f 1 = 0 := by simpa using a 1 N.one_mem 1
      simp only [one_mul, mul_one, f1] at this
      linear_combination this
    have r := H ((V : Set X.Q).indicator fun y => algebraMap ℚ_[p] ℂ_[p] (f y)) ⟨IsClopen.continuous_indicator ⟨V.isClosed_of_isOpen oV, oV⟩
      ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp c)), fun x => Set.indicator_of_notMem (f := _), fun x s y t => by
        simp [s, t, V.mul_mem s t, d x s]⟩
    refine ⟨Quotient.lift (fun y => f (g⁻¹ * y) - f y) fun x y s => ?_, fun y k => ?_⟩
    · obtain ⟨q, m, rfl⟩ : ∃ q ∈ N, x = q * y := ⟨x / y, QuotientGroup.eq_iff_div_mem.1 (Quotient.sound s), by simp⟩
      have m' := n.conj_mem' q m g
      have : f (g⁻¹ * q * g) = f q := Subtype.ext (by simpa [le m, le m'] using r q m)
      rw [show g⁻¹ * (q * y) = g⁻¹ * q * g * (g⁻¹ * y) by group, a _ m', a _ m, this]; ring
    · show f (g⁻¹ * (y * X.z k)) - f (y * X.z k) - (f (g⁻¹ * y) - f y) = _
      rw [← mul_assoc, b, b]
      split_ifs <;> ring
  obtain ⟨i, j, ij⟩ := exists_pair_ne X.I
  obtain ⟨h, b⟩ := key 1 i
  have s (y x : X.Q) : ∑ m ∈ Finset.range N.index, h ((y * X.z j ^ m : X.Q) * x) = N.index * h y := by
    refine (eq_apply_one_of_generator_invariant₂ (g := fun x : X.Q => ∑ m ∈ Finset.range N.index, h ((y * X.z j ^ m : X.Q) * x))
      ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o).comp fun x => ∑ m ∈ Finset.range N.index, h ((y * X.z j ^ m : X.Q) * x)) (fun x k => ?_) x).trans ?_
    · obtain ⟨h', b'⟩ := key x j
      have t := Finset.sum_range_sub (fun m => h' (y * X.z j ^ m : X.Q)) N.index
      rw [pow_zero, mul_one, QuotientGroup.mk_mul_of_mem y (N.pow_index_mem _), sub_self] at t
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp only [pow_succ, ← mul_assoc, QuotientGroup.mk_mul N _ (X.z _), b', if_true] at t ⊢
      simp only [← QuotientGroup.mk_mul N _ x, b, mul_one, ← mul_assoc]
      split_ifs
      exacts [t, Finset.sum_const_zero]
    · have (m : ℕ) : h (y * X.z j ^ m : X.Q) = h y := by
        induction m with
        | zero => simp
        | succ m ih => rw [← ih, pow_succ, ← mul_assoc, QuotientGroup.mk_mul N _ (X.z j), ← sub_eq_zero, b, if_neg ij.symm]
      simp only [QuotientGroup.mk_one, mul_one, this]
      simp
  have t (y : X.Q) : N.index * ∑ x, h x = N.index * (N.index * h y) := by
    have := Finset.sum_congr rfl fun (x : X.Q ⧸ N) (_ : x ∈ Finset.univ) => s y x.out
    rw [Finset.sum_comm] at this
    simpa [Subgroup.index_eq_card, fun a => show ∑ x, h (a * x) = ∑ x, h x from Equiv.sum_comp (Equiv.mulLeft a) h, -mul_eq_mul_left_iff] using this
  have := (t (1 * X.z i)).symm.trans (t 1)
  have z : (N.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have := (b 1 i).symm.trans (sub_eq_zero.2 (mul_left_cancel₀ z (mul_left_cancel₀ z this)))
  simp [hg] at this
end ProPGrothendieck.SurfaceGroupOuterActions.K
