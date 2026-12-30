import Mathlib
namespace ArtinAllFields.Common
open IsLocalRing Ideal
variable {A B : Type} [CommRing A] [CommRing B]

def Apart (I K X : Ideal A) : Prop := ∀ a ∈ X, (∀ k ∈ K, k * a ∈ I) → a ∈ I

theorem mem_sup_span {I : Ideal A} {a t : A} : a ∈ I ⊔ span {t} ↔ ∃ r, a - t * r ∈ I := by
  rw [sup_comm, mem_span_singleton_sup]
  exact exists_congr fun r => ⟨by rintro ⟨b, hb, rfl⟩; simpa [mul_comm] using hb, fun h => ⟨_, h, by ring⟩⟩

theorem mem_of_forall_pow [IsNoetherianRing A] [IsLocalRing A] {I : Ideal A} {a : A}
    (h : ∀ n : ℕ, a ∈ I ⊔ maximalIdeal A ^ (n + 1)) : a ∈ I := by
  rw [← Quotient.eq_zero_iff_mem, ← Submodule.mem_bot A,
    ← iInf_pow_smul_eq_bot_of_isLocalRing (M := A ⧸ I) _ (maximalIdeal.isMaximal A).ne_top, Submodule.mem_iInf]
  intro n
  obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
  convert Submodule.smul_mem_smul (pow_le_pow_right n.le_succ hb) (Submodule.mem_top (x := (1 : A ⧸ I)))
  simp [Quotient.eq_zero_iff_mem.2 hi, Algebra.smul_def]

theorem dvd_of_stable [IsDomain A] [IsIntegrallyClosed A] {M : Ideal A} (fg : M.FG) {u v : A} (hu : u ∈ M) (h0 : u ≠ 0)
    (h : ∀ m ∈ M, ∃ m' ∈ M, v * m = u * m') : u ∣ v := by
  let j := algebraMap A (FractionRing A)
  have hj : j u ≠ 0 := by simpa [j] using h0
  have := isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap A (FractionRing A)) M)
    ((Submodule.ne_bot_iff _).2 ⟨_, ⟨u, hu, rfl⟩, hj⟩) (Submodule.FG.map _ fg) (j v / j u) (by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨m', h1, h2⟩ := h m hm
      refine ⟨m', h1, ?_⟩
      change j m' = j v / j u * j m
      rw [div_mul_eq_mul_div, ← j.map_mul, h2, j.map_mul, mul_div_cancel_left₀ _ hj])
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨r, IsFractionRing.injective A (FractionRing A) (by rw [RingHom.map_mul, hr]; exact (mul_div_cancel₀ _ hj).symm)⟩

variable [IsNoetherianRing A] [IsLocalRing A]

theorem eq_bot_of_divisible {t : A} (ht : t ∈ maximalIdeal A) {M : Ideal A} (h : ∀ m ∈ M, ∃ m' ∈ M, m = t * m') : M = ⊥ :=
  Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) M (IsNoetherian.noetherian _)
    (fun m hm => by obtain ⟨m', h1, rfl⟩ := h m hm; exact Submodule.smul_mem_smul ht h1) (maximalIdeal_le_jacobson _)

theorem hironaka_bot [IsDomain B] [IsIntegrallyClosed B] (φ : A →+* B) (su : Function.Surjective φ) {t : A}
    (ht : IsLeftRegular t) (h0 : φ t = 0) {M : Ideal A} (ne : M ≠ ⊥) (hM : ∀ m ∈ M, φ m = 0 → ∃ m' ∈ M, m = t * m') :
    ∃ X : Ideal A, (∀ a, t * a ∈ X → a ∈ X) ∧ (∀ a, φ a = 0 ↔ ∃ r, a - t * r ∈ X) ∧ X ⊓ M = ⊥ := by
  have tm : t ∈ maximalIdeal A := fun h => (h.map φ).ne_zero h0
  obtain ⟨u, hu, u0⟩ : ∃ u ∈ M, φ u ≠ 0 := by
    by_contra! h
    exact ne (eq_bot_of_divisible tm fun m hm => hM m hm (h m hm))
  obtain ⟨X, hX⟩ : ∃ X : Ideal A, ∀ a, a ∈ X ↔ a * u = 0 := ⟨(⊥ : Ideal A).colon {u}, by simp⟩
  have h1 : ∀ a, t * a ∈ X → a ∈ X := fun a h => (hX a).2 (ht (by simpa [hX, mul_assoc] using h))
  have h2 : ∀ a ∈ X, φ a = 0 := fun a h => by simpa [u0] using congrArg φ ((hX a).1 h)
  refine ⟨X, h1, fun a => ⟨fun ha => ?_, fun ⟨r, h⟩ => by simpa [h0] using h2 _ h⟩, eq_bot_of_divisible tm fun m hm => ?_⟩
  · have H : ∀ n : ℕ, ∃ r, ∀ m ∈ M, ∃ m' ∈ M, (a - t * r) * m = t ^ (n + 1) * m' := fun n => by
      induction n with
      | zero => exact ⟨0, fun m hm => by simpa using hM (a * m) (M.mul_mem_left a hm) (by simp [ha])⟩
      | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        choose! f hf e using hr
        have hc : ∀ m ∈ M, φ (f u) * φ m = φ u * φ (f m) := fun m hm => by
          rw [← φ.map_mul, ← φ.map_mul]
          exact congrArg φ (ht.pow (n + 1) (by linear_combination u * e m hm - m * e u hu))
        obtain ⟨z, hz⟩ := dvd_of_stable (Ideal.FG.map (IsNoetherian.noetherian M) φ) (mem_map_of_mem φ hu) u0 (v := φ (f u)) fun m h => by
          obtain ⟨m, hm, rfl⟩ := (mem_map_iff_of_surjective φ su).1 h
          exact ⟨_, mem_map_of_mem φ (hf m hm), hc m hm⟩
        obtain ⟨z, rfl⟩ := su z
        refine ⟨r + t ^ n * z, fun m hm => ?_⟩
        obtain ⟨m', h3, h4⟩ := hM (f m - z * m) (M.sub_mem (hf m hm) (M.mul_mem_left z hm))
          (mul_left_cancel₀ u0 (by rw [φ.map_sub, φ.map_mul]; linear_combination φ m * hz - hc m hm))
        exact ⟨m', h3, by linear_combination e m hm + t ^ (n + 1) * h4⟩
    obtain ⟨r, hr⟩ : t * u ∣ a * u := mem_span_singleton.1 <| mem_of_forall_pow fun n => by
      obtain ⟨r, hr⟩ := H n
      obtain ⟨m, -, hm⟩ := hr u hu
      exact mem_span_singleton_sup.2 ⟨r, _, mul_mem_right m _ (pow_mem_pow tm (n + 1)), by linear_combination -hm⟩
    exact ⟨r, (hX _).2 (by linear_combination hr)⟩
  · obtain ⟨m', h3, rfl⟩ := hM m hm.2 (h2 m hm.1)
    exact ⟨m', ⟨h1 _ hm.1, h3⟩, rfl⟩

theorem hironaka {J K 𝔢 : Ideal A} [IsDomain (A ⧸ 𝔢)] [IsIntegrallyClosed (A ⧸ 𝔢)] {t : A} (le : J ≤ 𝔢) (te : t ∈ 𝔢)
    (ht : ∀ a, t * a ∈ J → a ∈ J) (h : Apart (J ⊔ span {t}) K 𝔢) {u : A} (u0 : u ∉ J) (hu : ∀ k ∈ K, k * u ∈ J) :
    ∃ X, J ≤ X ∧ (∀ a, t * a ∈ X → a ∈ X) ∧ X ⊔ span {t} = 𝔢 ∧ Apart J K X := by
  have su := Ideal.Quotient.mk_surjective (I := J)
  have := (Quotient.factor le).domain_nontrivial
  have := IsLocalRing.of_surjective' _ su
  obtain ⟨M, hM⟩ : ∃ M : Ideal (A ⧸ J), ∀ a, Ideal.Quotient.mk J a ∈ M ↔ ∀ k ∈ K, k * a ∈ J :=
    ⟨(J.colon K).map (Ideal.Quotient.mk J), fun a => by
      rw [mem_quotient_iff_mem le_colon]; simp [Submodule.mem_colon, mul_comm]⟩
  have hφ : ∀ a, Quotient.factor le (Ideal.Quotient.mk J a) = 0 ↔ a ∈ 𝔢 := fun a => Quotient.eq_zero_iff_mem
  obtain ⟨X, h1, h2, h3⟩ := hironaka_bot (Quotient.factor le) (Quotient.factor_surjective le) (t := Ideal.Quotient.mk J t) (M := M)
    (su.forall₂.2 fun a b h => Ideal.Quotient.eq.2 (ht _ (by rw [mul_sub]; exact Ideal.Quotient.eq.1 h))) ((hφ t).2 te)
    ((Submodule.ne_bot_iff _).2 ⟨_, (hM u).2 hu, mt Quotient.eq_zero_iff_mem.1 u0⟩) (su.forall.2 fun m hm m0 => by
      rw [hM] at hm
      obtain ⟨r, hr⟩ := mem_sup_span.1 (h m ((hφ m).1 m0) fun k hk => mem_sup_left (hm k hk))
      refine ⟨_, (hM r).2 fun k hk => ht _ ?_, Ideal.Quotient.eq.2 hr⟩
      convert J.sub_mem (hm k hk) (J.mul_mem_left k hr) using 1; ring)
  refine ⟨X.comap (Ideal.Quotient.mk J), fun a ha => by simp [Quotient.eq_zero_iff_mem.2 ha], fun a => h1 (Ideal.Quotient.mk J a), ?_,
    fun a ha hk => Quotient.eq_zero_iff_mem.1 (h3.le ⟨ha, (hM a).2 hk⟩)⟩
  ext a
  rw [mem_sup_span, ← hφ, h2, su.exists]
  rfl

end ArtinAllFields.Common
