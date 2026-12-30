import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Vandermonde

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module IsLocalRing Filter

theorem exists_le_of_windows {f : ℕ → ℕ} {w b d : ℕ} (hw : 0 < w)
    (h : ∀ᶠ n in atTop, f (n + w) ≤ f n + w * b * (n + w) ^ d) :
    ∃ C, ∀ n, f n ≤ b * n ^ (d + 1) + C := by
  obtain ⟨n₀, h⟩ := eventually_atTop.1 h
  refine ⟨(Finset.range (n₀ + w)).sup f, fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases! hn : n < n₀ + w
  · exact le_add_left (Finset.le_sup (Finset.mem_range.2 hn))
  obtain ⟨n, rfl⟩ : ∃ m, n = m + w := ⟨n - w, by omega⟩
  have h₁ := h n (by omega)
  have h₂ := ih n (by omega)
  have h₃ : b * n * n ^ d ≤ b * n * (n + w) ^ d := by gcongr; omega
  rw [pow_succ] at h₂ ⊢
  linarith

variable {k R H : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] [AddCommGroup H]
  [Module k H] [Module R H] [IsScalarTower k R H]

variable (R) in
abbrev fixedSocle (e : End k H) (n : ℕ) : Submodule k H := socle k R H n ⊓ LinearMap.ker (e - 1)

theorem mem_fixedSocle {e : End k H} {n : ℕ} {η : H} :
    η ∈ fixedSocle R e n ↔ η ∈ socle k R H n ∧ e η = η := and_congr_right' sub_eq_zero

variable [IsNoetherianRing R] [∀ n, FiniteDimensional k (socle k R H n)] {d : ℕ} {X : Fin (d + 2) → R}
  {e : End k H} {σ : R ≃+* R} (hX : Ideal.span (Set.range X) = maximalIdeal R)
  (he : ∀ (a : R) η, e (a • η) = σ a • e η) (hσ : IsAperiodic σ)
include hX he hσ

theorem exists_window (δ : ℕ) : ∃ b : ℕ, ∀ l > 0, ∃ t > 0, ∀ ν ∉ maximalIdeal R ^ δ, ∀ n,
    finrank k ↥(fixedSocle R e (n + l * t) ⊓ (socle k R H (n - δ)).comap (Algebra.lsmul k k H ν)) ≤
      finrank k (fixedSocle R e n) + t * b * (n + l * t) ^ d := by
  obtain ⟨b, hb⟩ := exists_finrank_inf_socle_le k H hX δ
  refine ⟨2 * b, fun l hl => ?_⟩
  obtain ⟨D, hD⟩ := exists_mul_finrank_le he hσ ⊥ l
  obtain ⟨t, ht⟩ := exists_gt D
  refine ⟨t, by omega, fun ν hν n => ?_⟩
  set A := (socle k R H (n - δ)).comap (Algebra.lsmul k k H ν)
  set V := fixedSocle R e (n + l * t) ⊓ A
  have h₁ := hD n V (A ⊓ socle k R H (n + l * t)) (fun η h => ⟨(mem_fixedSocle.1 h.1).2, fun a =>
    ⟨show ν • a • η ∈ socle k R H _ from smul_comm a ν η ▸ smul_mem_socle a h.2,
      smul_mem_socle a h.1.1⟩⟩) (by simp)
  rw [inf_assoc A, inf_of_le_right (socle_mono (Nat.le_add_right n _))] at h₁
  have h₂ := hb ν hν n A (fun _ h => h) (l * t)
  have h₃ : finrank k V ≤ finrank k ↥(V ⊓ socle k R H (n + D)) + t * b * (n + l * t) ^ d :=
    Nat.le_of_mul_le_mul_left (by linarith) hl
  have h₄ := hb ν hν n V (fun _ h => h.2) D
  have h₅ : finrank k ↥(V ⊓ socle k R H n) ≤ finrank k (fixedSocle R e n) :=
    Submodule.finrank_mono fun _ h => ⟨h.2, h.1.1.2⟩
  have h₆ : D * b * (n + D) ^ d ≤ t * b * (n + l * t) ^ d := by
    gcongr
    exact ht.le.trans (Nat.le_mul_of_pos_left t hl)
  linarith

theorem frequently_exists_annihilator_le [Finite k] [Finite (R ⧸ maximalIdeal R)] (hd : d ≠ 0) {c : ℕ}
    (hc : ∃ᶠ n in atTop, n ^ (d + 1) ≤ c * finrank k (fixedSocle R e n)) (δ : ℕ) :
    ∃ᶠ n in atTop, ∃ B ≤ fixedSocle R e n, finrank k B = n ∧
      ∀ η ∈ B, η ≠ 0 → ∀ ν : R, ν • η = 0 → ν ∈ maximalIdeal R ^ δ := by
  intro hno
  obtain ⟨b, hb⟩ := exists_window hX he hσ δ
  obtain ⟨l, hl⟩ := exists_gt (c * (b + 2))
  obtain ⟨t, ht, hb⟩ := hb l (by omega)
  have := Ideal.finite_quotient_pow (I := maximalIdeal R) (IsNoetherian.noetherian _) (l * t + δ)
  let ι := Ideal.Quotient.mk (maximalIdeal R ^ (l * t + δ)) '' {ν | ν ∉ maximalIdeal R ^ δ}
  choose ν hν hmk using fun i : ι => i.2
  obtain ⟨C, hC⟩ := exists_le_of_windows (f := fun n => l * finrank k (fixedSocle R e n))
      (w := l * t) (b := b + 2) (d := d) (Nat.mul_pos (by omega) ht) <| by
    filter_upwards [(tendsto_add_atTop_nat (l * t)).eventually hno, eventually_ge_atTop (Nat.card ι)]
      with n hno hn
    rw [mul_assoc l, mul_assoc l, ← mul_add]
    refine Nat.mul_le_mul_left l (le_of_not_gt fun hlt => hno ?_)
    have : n + l * t ≤ t * (n + l * t) ^ d := (Nat.le_self_pow hd _).trans (Nat.le_mul_of_pos_left _ ht)
    obtain ⟨B, hle, hB, hdisj⟩ := exists_forall_disjoint (V := fixedSocle R e (n + l * t))
      (m := n + l * t) _ (fun i : ι => hb (ν i) (hν i) n) (by linarith [(l * t).zero_le])
    refine ⟨B, hle, hB, fun η hη h0 a ha => by_contra fun haδ => h0 ?_⟩
    let i : ι := ⟨_, a, haδ, rfl⟩
    refine Submodule.disjoint_def.1 (hdisj i) η hη ⟨hle hη, ?_⟩
    have := (mem_socle_add (n := n - δ)).1 (socle_mono (by omega) (hle hη).1) _
      (Ideal.Quotient.eq.1 (hmk i))
    rwa [sub_smul, ha, sub_zero] at this
  obtain ⟨n, h₁, h₂⟩ := (hc.and_eventually (eventually_gt_atTop (c * C))).exists
  have h₃ : n ≤ n ^ (d + 1) := Nat.le_self_pow d.succ_ne_zero n
  have h₄ : (c * (b + 2) + 1) * n ^ (d + 1) ≤ _ := Nat.mul_le_mul hl h₁
  linarith [Nat.mul_le_mul_left c (hC n)]

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
