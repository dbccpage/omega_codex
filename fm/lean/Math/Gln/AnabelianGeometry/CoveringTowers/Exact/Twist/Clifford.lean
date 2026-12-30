import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth

open Matrix

variable {K : Type*} [Field K]

theorem isNilpotent_mul {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] {J : Submodule K A}
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b ∈ J) (hnil : ∀ a ∈ J, IsNilpotent a) {c a : A}
    (hc : ∀ a ∈ J, ∃ b ∈ J, c * a = b * c) (ha : a ∈ J) : IsNilpotent (a * c) := by
  let B := Algebra.adjoin K (J : Set A)
  have : IsArtinianRing B := .of_finite K B
  have hB {x : A} (hx : x ∈ B) : ∀ b ∈ J, x * b ∈ J := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hJ x hx
    | algebraMap t => exact fun b hb => Algebra.smul_def t b ▸ J.smul_mem t hb
    | add x y _ _ hx hy => exact fun b hb => add_mul x y b ▸ add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => exact fun b hb => mul_assoc x y b ▸ hx _ (hy b hb)
  have hrad (b : B) (hb : b.1 ∈ J) : b ∈ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have : IsNilpotent (y * b) := (hnil _ (hB y.2 _ hb)).imp fun _ h => Subtype.ext h
    exact this.isUnit_add_one.exists_left_inv.imp fun z hz => by
      rwa [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one]
  have key (k : ℕ) :
      (∃ b ∈ J, c ^ k * a = b * c ^ k) ∧ ∃ y ∈ Ring.jacobson B ^ k, (a * c) ^ k = y.1 * c ^ k := by
    induction k with
    | zero => exact ⟨⟨a, ha, by simp⟩, 1, by simp [Submodule.pow_zero], by simp⟩
    | succ k ih =>
      obtain ⟨⟨b, hb, h⟩, y, hy, h'⟩ := ih
      obtain ⟨b', hb', h''⟩ := hc b hb
      refine ⟨⟨b', hb', by rw [pow_succ', mul_assoc, h, ← mul_assoc, h'', mul_assoc]⟩,
        y * ⟨b, Algebra.subset_adjoin hb⟩, Submodule.pow_succ (Ring.jacobson B) ▸ Ideal.mul_mem_mul hy (hrad _ hb), ?_⟩
      rw [pow_succ, h', mul_assoc, ← mul_assoc _ a, h]
      simp [pow_succ, mul_assoc]
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := B)
  obtain ⟨y, hy, h⟩ := (key k).2
  obtain rfl : y = 0 := by simpa [hk] using hy
  exact ⟨k, by simpa using h⟩

variable [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]

theorem isNilpotent_of_trace_pow {a : Matrix n n K} (h : ∀ k, (a ^ (k + 1)).trace = 0) : IsNilpotent a := by
  have := Charpoly.eq_of_trace_pow_eq (A := a) (B := 0) fun k => by cases k <;> simp [h]
  exact ⟨Fintype.card n, by simpa [this] using a.aeval_self_charpoly⟩

theorem exists_trace_eq_on_coset {H B : Type*} [Monoid H] [Ring B] [Algebra K B] (r : H →ₙ* Matrix n n K)
    (R : H →* B) {S : Submonoid H} (hS : Submodule.span K (R '' S) = ⊤) (l : B →ₗ[K] K)
    (hl : ∀ s ∈ S, (r s).trace = l (R s)) {c : H} (hu : IsUnit c) (hc : ∀ s ∈ S, ∃ t ∈ S, c * s = t * c) :
    ∃ ψ : B →ₗ[K] K, (∀ a b, ψ (a * b) = ψ (b * a)) ∧ ∀ s ∈ S, (r (s * c)).trace = ψ (R (s * c)) := by
  let φ := r.prod R.toMulHom
  let P := Submodule.span K (φ '' S)
  have mem {s : H} (hs : s ∈ S) : φ s ∈ P := Submodule.subset_span ⟨s, hs, rfl⟩
  have hmul : P * P ≤ P := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    simpa using mem (mul_mem hs ht)
  have htr : P ≤ LinearMap.eqLocus (traceLinearMap n K K ∘ₗ .fst K _ B) (l ∘ₗ .snd K _ B) :=
    Submodule.span_le.2 (Set.image_subset_iff.2 hl)
  have hnorm : P ≤ (P.map (.mulRight K (φ c))).comap (.mulLeft K (φ c)) :=
    Submodule.span_le.2 <| Set.image_subset_iff.2 fun s hs =>
      (hc s hs).elim fun t h => ⟨_, mem h.1, by simpa using congrArg φ h.2.symm⟩
  let J := P.comap (.inl K _ B)
  have hJ (a) (ha : a ∈ J) (b) (hb : b ∈ J) : a * b ∈ J := by
    simpa [J] using hmul (Submodule.mul_mem_mul ha hb)
  have hzero {a} (ha : a ∈ J) : (a * r c).trace = 0 := by
    refine (isNilpotent_trace_of_isNilpotent (isNilpotent_mul hJ (fun a ha => ?_) (fun a ha => ?_) ha)).eq_zero
    · refine isNilpotent_of_trace_pow fun k => ?_
      have : a ^ (k + 1) ∈ J := k.rec (by simpa) fun _ h => pow_succ a _ ▸ hJ _ h a ha
      simpa using htr this
    · obtain ⟨⟨b, z⟩, hb, h⟩ := hnorm ha
      obtain rfl : z = 0 := (hu.map R).mul_left_eq_zero.1 (congr($h.2).trans (mul_zero _))
      exact ⟨b, hb, congr($h.1).symm⟩
  obtain ⟨σ, hσ⟩ := (LinearMap.snd K _ B ∘ₗ P.subtype).exists_rightInverse_of_surjective <|
    eq_top_mono (Submodule.span_le.2 <| Set.image_subset_iff.2 fun s hs => ⟨⟨_, mem hs⟩, rfl⟩) hS
  obtain ⟨u, hu⟩ := hu.map R
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B →ₗ[K] K, ∀ s ∈ S, (r (s * c)).trace = ψ (R (s * c)) := by
    refine ⟨traceLinearMap n K K ∘ₗ .mulRight K (r c) ∘ₗ .fst K _ B ∘ₗ P.subtype ∘ₗ σ ∘ₗ .mulRight K ↑u⁻¹,
      fun s hs => ?_⟩
    have : r s - (σ (R s)).1.1 ∈ J := by
      rw [Submodule.mem_comap]
      convert sub_mem (mem hs) (σ (R s)).2
      exact Prod.ext rfl (sub_eq_zero.2 congr($hσ (R s)).symm).symm
    simpa [← hu, sub_mul, sub_eq_zero] using hzero this
  refine ⟨ψ, fun a b => ?_, hψ⟩
  have : ((LinearMap.mul K B).compl₂ (.mulRight K (R c))).compr₂ ψ =
      ((LinearMap.mul K B).flip.compl₂ (.mulRight K (R c))).compr₂ ψ := by
    refine LinearMap.ext_on hS <| Set.forall_mem_image.2 fun s hs =>
      LinearMap.ext_on hS <| Set.forall_mem_image.2 fun t ht => ?_
    obtain ⟨s', hs', h⟩ := hc s hs
    have h₁ := hψ _ (mul_mem hs ht)
    have h₂ := hψ _ (mul_mem ht hs')
    rw [mul_assoc, ← h, ← mul_assoc, map_mul r, trace_mul_comm, ← map_mul, ← mul_assoc, h₁] at h₂
    simpa [mul_assoc] using h₂
  simpa [← hu] using congr($this a (b * ↑u⁻¹))

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth
