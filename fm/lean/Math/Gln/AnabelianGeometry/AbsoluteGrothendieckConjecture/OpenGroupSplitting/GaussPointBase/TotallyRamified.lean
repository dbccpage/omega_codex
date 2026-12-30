import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.RamifiedBase.Norms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FixedFields

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

theorem finiteExt_discretely_valued : ∃ π ∈ K, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧
    ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨vq, hvq, h0, h1, -, -, hval⟩ := exists_value_group_generator_of_finite K
  exact ⟨vq, hvq, h0, h1, hval⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finiteExt_totally_ramified (E : IntermediateField K ℂ_[p])
    (hE : FiniteDimensional K E) :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ K, ‖π‖ = ‖vp‖ ^ Module.finrank K E) ∧
      (∀ x ∈ K, x ≠ 0 →
        ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank K E) → ℂ_[p],
        (∀ i, a i ∈ K) ∧ z = ∑ i, a i * vp ^ (i : ℕ)) := by
  classical
  have hEK : FiniteDimensional K E := hE
  have hE0 : FiniteDimensional (completedMaxUnramified p) E := Module.Finite.trans K E
  have hE1 : FiniteDimensional (completedMaxUnramified p) (E.restrictScalars (completedMaxUnramified p)) := hE0
  have hn : Module.finrank (completedMaxUnramified p) (E.restrictScalars (completedMaxUnramified p)) =
      Module.finrank (completedMaxUnramified p) K * Module.finrank K E := by
    have i1 : Module.Free K E := Module.Free.of_divisionRing _ _
    have i2 : Module.Free (completedMaxUnramified p) K := Module.Free.of_divisionRing _ _
    rw [Module.finrank_mul_finrank (completedMaxUnramified p) K E]; rfl
  obtain ⟨vp, hvpE, hvp0, hvp1, ⟨π0, hπ0K, hπ0n⟩, hdisc0, hval⟩ :=
    exists_value_group_generator_of_finite (E.restrictScalars (completedMaxUnramified p))
  obtain ⟨vq, hvqK, hvq0, hvq1, ⟨π1, hπ1K, hπ1⟩, hdisc1, hvalK⟩ := exists_value_group_generator_of_finite K
  set n := Module.finrank (completedMaxUnramified p) (E.restrictScalars (completedMaxUnramified p)) with hndef
  set D := Module.finrank (completedMaxUnramified p) K with hDdef
  set f := Module.finrank K E with hfdef
  have hD : 0 < D := Module.finrank_pos
  have hf : 0 < f := Module.finrank_pos
  have hvpE' : vp ∈ E := hvpE
  have hvqE : vq ∈ E := E.algebraMap_mem ⟨vq, hvqK⟩
  obtain ⟨k, hk⟩ := hval vq hvqE (norm_pos_iff.1 hvq0)
  have hπ10 : π1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ1; exact (pow_pos hvq0 D).ne' hπ1.symm
  have hπ00 : π0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ0n; exact (pow_pos hvp0 n).ne' hπ0n.symm
  obtain ⟨a, ha⟩ := hdisc0 π1 hπ1K hπ10
  obtain ⟨b, hb⟩ := hdisc1 π0 hπ0K hπ00
  have hinj := zpow_right_injective₀ hvp0 hvp1.ne
  have e1 : k * (D : ℤ) = (n : ℤ) * a := by
    apply hinj
    show ‖vp‖ ^ (k * (D : ℤ)) = ‖vp‖ ^ ((n : ℤ) * a)
    rw [← ha, hπ1, zpow_mul, ← hk, zpow_natCast]
  have e2 : (n : ℤ) = k * (D : ℤ) * b := by
    apply hinj
    show ‖vp‖ ^ (n : ℤ) = ‖vp‖ ^ (k * (D : ℤ) * b)
    rw [zpow_natCast, ← hπ0n, hb, zpow_mul, zpow_mul, zpow_mul, ← hk]
  have hnDf : (n : ℤ) = (D : ℤ) * f := by rw [hn]; push_cast; ring
  have hkpos : 0 < k := by
    by_contra hk0
    rw [not_lt] at hk0
    have : 1 ≤ ‖vp‖ ^ k := one_le_zpow_of_nonpos₀ hvp0 hvp1.le hk0
    rw [← hk] at this
    linarith
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hfz : (0 : ℤ) < f := by exact_mod_cast hf
  have hk1 : k = (f : ℤ) * a := by
    have : k * (D : ℤ) = ((f : ℤ) * a) * D := by rw [e1, hnDf]; ring
    exact mul_right_cancel₀ hDz.ne' this
  have hab : a * b = 1 := by
    have h2 : (D : ℤ) * f * 1 = (D : ℤ) * f * (a * b) := by
      calc (D : ℤ) * f * 1 = n := by rw [hnDf]; ring
        _ = k * D * b := e2
        _ = (D : ℤ) * f * (a * b) := by rw [hk1]; ring
    exact (mul_left_cancel₀ (mul_pos hDz hfz).ne' h2).symm
  have hapos : 0 < a := by
    by_contra ha0
    rw [not_lt] at ha0
    have : k ≤ 0 := by rw [hk1]; exact mul_nonpos_of_nonneg_of_nonpos hfz.le ha0
    linarith
  have ha1 : a = 1 := Int.eq_one_of_mul_eq_one_right hapos.le hab
  have hkf : k = f := by rw [hk1, ha1, mul_one]
  have hvq : ‖vq‖ = ‖vp‖ ^ f := by rw [hk, hkf, zpow_natCast]
  have hKval : ∀ x ∈ (K : Set ℂ_[p]), x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖vp‖ ^ ((f : ℤ) * j) := by
    intro x hx hx0
    obtain ⟨j, hj⟩ := hvalK x hx hx0
    exact ⟨j, by rw [hj, hvq, zpow_mul, zpow_natCast]⟩
  refine ⟨vp, hvpE', hvp0, hvp1, ⟨vq, hvqK, hvq⟩, hKval, ?_⟩
  let v : Fin f → E := fun i => (⟨vp, hvpE'⟩ : E) ^ (i : ℕ)
  have hv : ∀ i, ((v i : E) : ℂ_[p]) = vp ^ (i : ℕ) := fun i => rfl
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ j, ((g j : K) : ℂ_[p]) * vp ^ (j : ℕ) = 0 := by
      have := congrArg (fun z : E => (z : ℂ_[p])) hg
      simp only [IntermediateField.coe_sum, IntermediateField.coe_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [IntermediateField.coe_smul, hv, Algebra.smul_def]
      rfl
    have h1 := (norm_sum_pow_ge_and_mem_zpowers (K : Set ℂ_[p]) K.zero_mem hvp0 hvp1 f hf hKval vp rfl
      (fun j => ((g j : K) : ℂ_[p])) (fun j => (g j).2)).1 i
    rw [hsum, norm_zero] at h1
    have hpos : 0 < ‖vp‖ ^ (i : ℕ) := pow_pos hvp0 _
    have h4 : ‖((g i : K) : ℂ_[p])‖ ≤ 0 :=
      le_of_mul_le_mul_right (h1.trans (by rw [zero_mul])) hpos
    have h3 : ((g i : K) : ℂ_[p]) = 0 := norm_le_zero_iff.1 h4
    exact Subtype.ext h3
  have : Nonempty (Fin f) := ⟨⟨0, hf⟩⟩
  have hsp := hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin])
  intro z hz
  have hmem : (⟨z, hz⟩ : E) ∈ Submodule.span K (Set.range v) := by rw [hsp]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  refine ⟨fun i => ((c i : K) : ℂ_[p]), fun i => (c i).2, ?_⟩
  have := congrArg (fun z : E => (z : ℂ_[p])) hc
  simp only [IntermediateField.coe_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IntermediateField.coe_smul, hv, Algebra.smul_def]
  rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
