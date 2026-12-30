import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FullSubmodule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.SecondMomentDistributions Topology Filter
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem apply_one_eq_zero_of_additive_on_subgroup {F : Type} [Group F] (V : Subgroup F) {n : ℕ} (κ : F → Fin n → ℤ_[p])
    (hκ : ∀ v ∈ V, ∀ w ∈ V, κ (v * w) = κ v + κ w) : κ 1 = 0 := by
  have h := hκ 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem exists_submodule_eq_image_of_continuous_additive {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (V : Subgroup F) (hV : IsOpen (V : Set F)) {n : ℕ} (κ : F → Fin n → ℤ_[p]) (hc : Continuous κ)
    (hκ : ∀ v ∈ V, ∀ w ∈ V, κ (v * w) = κ v + κ w) :
    ∃ Λ : Submodule ℤ_[p] (Fin n → ℤ_[p]), ∀ y, y ∈ Λ ↔ ∃ v ∈ V, κ v = y := by
  have hK : IsClosed (κ '' (V : Set F)) :=
    ((V.isClosed_of_isOpen hV).isCompact.image hc).isClosed
  have hpow : ∀ v ∈ V, ∀ k : ℕ, κ (v ^ k) = (k : ℤ_[p]) • κ v := by
    intro v hv k
    induction k with
    | zero => simp [apply_one_eq_zero_of_additive_on_subgroup V κ hκ]
    | succ k ih => rw [pow_succ, hκ _ (V.pow_mem hv k) _ hv, ih]; push_cast; rw [add_smul, one_smul]
  have hsm : ∀ (c : ℤ_[p]), ∀ v ∈ V, c • κ v ∈ κ '' (V : Set F) := by
    intro c v hv
    have hS : IsClosed {c : ℤ_[p] | c • κ v ∈ κ '' (V : Set F)} :=
      hK.preimage (continuous_id.smul continuous_const)
    have hsub : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ {c : ℤ_[p] | c • κ v ∈ κ '' (V : Set F)} := by
      rintro _ ⟨k, rfl⟩
      exact ⟨v ^ k, V.pow_mem hv k, hpow v hv k⟩
    have := closure_minimal hsub hS
    rw [PadicInt.denseRange_natCast.closure_range] at this
    exact this (Set.mem_univ c)
  refine ⟨{ carrier := κ '' (V : Set F)
            add_mem' := ?_
            zero_mem' := ⟨1, V.one_mem, apply_one_eq_zero_of_additive_on_subgroup V κ hκ⟩
            smul_mem' := ?_ }, fun y => Iff.rfl⟩
  · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v * w, V.mul_mem hv hw, hκ v hv w hw⟩
  · rintro c _ ⟨v, hv, rfl⟩
    exact hsm c v hv

theorem div_cont {F : Type} [TopologicalSpace F] (V : Set F) (a : ℤ_[p]) (ha : a ≠ 0) (f g : F → ℤ_[p])
    (hg : Continuous g) (h : ∀ v ∈ V, a * f v = g v) : ContinuousOn f V := by
  intro b hb
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := Metric.tendsto_nhds.1 (hg.tendsto b) (ε * ‖a‖) (mul_pos hε ha')
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hvV
  rw [dist_eq_norm] at hv ⊢
  rw [← h v hvV, ← h b hb, ← mul_sub, norm_mul, mul_comm] at hv
  exact lt_of_mul_lt_mul_right hv ha'.le

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
