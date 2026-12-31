import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.FlowSeries

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem x2_D_pow {L : Subfield CC} {D : CC → CC}
    (hD : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) {c v : CC} (hc : c ∈ L) (hv : D c = v * c)
    (n : ℕ) : D (c ^ n) = n * v * c ^ n := by
  induction n with
  | zero =>
    have := hD 1 L.one_mem 1 L.one_mem
    rw [mul_one, one_mul, left_eq_add] at this
    simp [this]
  | succ n ih => rw [pow_succ, hD _ (L.pow_mem hc n) _ hc, ih, hv]; push_cast; ring

theorem x2_span (K L : Subfield CC) (hKL : K ≤ L) (D : CC → CC) (hDL : ∀ a ∈ L, D a ∈ L)
    (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hDK : ∀ a ∈ K, D a ∈ K) (Λ : ℝ)
    (hΛ : 0 ≤ Λ) (hK : ∀ a ∈ K, ‖D a‖ ≤ Λ * ‖a‖) (S : Set CC)
    (hS : ∀ r ∈ S, r ∈ L ∧ ∃ α ∈ K, ‖α‖ ≤ Λ ∧ D r = α * r) (z : CC) (hz : z ∈ Algebra.adjoin K S) :
    ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n := by
  have hM : ∀ m ∈ Submonoid.closure S, m ∈ L ∧ ∃ α ∈ K, ‖α‖ ≤ Λ ∧ D m = α * m := by
    intro m hm
    induction hm using Submonoid.closure_induction with
    | mem x hx => exact hS x hx
    | one =>
      refine ⟨L.one_mem, 0, K.zero_mem, by simpa using hΛ, ?_⟩
      rw [x2_D_one L D hadd hmul, zero_mul]
    | mul x y _ _ ihx ihy =>
      obtain ⟨hx, α, hα, hαn, hxe⟩ := ihx
      obtain ⟨hy, β, hβ, hβn, hye⟩ := ihy
      refine ⟨L.mul_mem hx hy, α + β, K.add_mem hα hβ,
        (IsUltrametricDist.norm_add_le_max α β).trans (max_le hαn hβn), ?_⟩
      rw [hmul x hx y hy, hxe, hye]; ring
  have hit : ∀ m ∈ Submonoid.closure S, ∀ b ∈ K, ∀ n : ℕ,
      ∃ b' ∈ K, ‖b'‖ ≤ ‖b‖ * Λ ^ n ∧ D^[n] (b * m) = b' * m := by
    intro m hm b hb n
    obtain ⟨hmL, α, hα, hαn, hme⟩ := hM m hm
    induction n with
    | zero => exact ⟨b, hb, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨b', hb', hn, he⟩ := ih
      refine ⟨b' * α + D b', K.add_mem (K.mul_mem hb' hα) (hDK b' hb'), ?_, ?_⟩
      · have h1 : Λ * ‖b'‖ ≤ ‖b‖ * Λ ^ (n + 1) := by
          rw [pow_succ, ← mul_assoc, mul_comm Λ]; exact mul_le_mul_of_nonneg_right hn hΛ
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hK b' hb').trans h1))
        rw [norm_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_right hαn (norm_nonneg _)).trans h1
      · rw [Function.iterate_succ_apply', he, hmul b' (hKL hb') m hmL, hme]; ring
  have hz' : z ∈ Submodule.span K (Submonoid.closure S : Set CC) := by
    rw [← Algebra.adjoin_eq_span]; exact hz
  have key : z ∈ L ∧ ∀ b ∈ K, ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] (b * z)‖ ≤ C * Λ ^ n := by
    clear hz
    induction hz' using Submodule.span_induction with
    | mem m hm =>
      refine ⟨(hM m hm).1, fun b hb => ⟨‖b‖ * ‖m‖, fun n => ?_⟩⟩
      obtain ⟨b', -, hn, he⟩ := hit m hm b hb n
      rw [he, norm_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    | zero => exact ⟨L.zero_mem, fun b _ => ⟨0, fun n => by simp [x2_iter_zero L D hadd]⟩⟩
    | add x y _ _ ihx ihy =>
      refine ⟨L.add_mem ihx.1 ihy.1, fun b hb => ?_⟩
      obtain ⟨C, hC⟩ := ihx.2 b hb
      obtain ⟨C', hC'⟩ := ihy.2 b hb
      refine ⟨C + C', fun n => ?_⟩
      rw [mul_add, x2_iter_add L D hDL hadd n _ (L.mul_mem (hKL hb) ihx.1) _ (L.mul_mem (hKL hb) ihy.1),
        add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n) (hC' n))
    | smul a x _ ih =>
      have e : a • x = (a : CC) * x := rfl
      refine ⟨by rw [e]; exact L.mul_mem (hKL a.2) ih.1, fun b hb => ?_⟩
      rw [e, ← mul_assoc]
      exact ih.2 _ (K.mul_mem hb a.2)
  simpa using key.2 1 K.one_mem

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
