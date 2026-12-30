import Mathlib

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem as_fix {S : Set F} (s : F →+* F) (hc : ∀ c, s (algebraMap κ F c) = algebraMap κ F c) (hS : ∀ z ∈ S, s z = z) :
    ∀ z ∈ adjoin κ S, s z = z := by
  intro z hz
  induction hz using adjoin_induction with
  | mem z hz => exact hS z hz
  | algebraMap c => exact hc c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem as_pow {K : Type} [Field K] [Algebra K F] (s : F →ₐ[K] F) {x w : F} (hx : s x = x) (hw : s w = w + 1) (n : ℕ) :
    (s ^ n) x = x ∧ (s ^ n) w = w + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgHom.mul_apply, AlgHom.mul_apply, hx, hw, map_add, map_one, ih.1, ih.2]
    exact ⟨rfl, by push_cast; ring⟩

theorem as_ord {l : ℕ} [CharP F l] (s : F →ₐ[κ] F) {x w : F} (hx : s x = x) (hw : s w = w + 1) (h : adjoin κ {x, w} = ⊤) :
    s ^ l = 1 := by
  ext z
  refine as_fix (κ := κ) (S := {x, w}) (s ^ l).toRingHom (s ^ l).commutes ?_ z (h ▸ mem_top)
  rintro _ (rfl | rfl)
  · exact (as_pow s hx hw l).1
  · have := (as_pow s hx hw l).2
    rw [CharP.cast_eq_zero, add_zero] at this
    exact this

theorem as_fixed {l : ℕ} [CharP F l] (hl : 2 ≤ l) (s : F ≃ₐ[κ] F) {x w : F} (hx : s x = x) (hw : s w = w + 1)
    (h : adjoin κ {x, w} = ⊤) (he : w ^ l - w = x ^ 2) (z : F) (hz : s z = z) : z ∈ κ⟮x⟯ := by
  have hK : ∀ c : κ⟮x⟯, s.toRingEquiv (algebraMap κ⟮x⟯ F c) = algebraMap κ⟮x⟯ F c := fun c =>
    as_fix (κ := κ) (S := {x}) s.toRingEquiv.toRingHom s.commutes (by rintro _ rfl; exact hx) c c.2
  let t : F ≃ₐ[κ⟮x⟯] F := AlgEquiv.ofRingEquiv hK
  have ht : ∀ y, t y = s y := fun _ => rfl
  have htop : κ⟮x⟯⟮w⟯ = ⊤ := by
    apply restrictScalars_injective κ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact h
  let x' : κ⟮x⟯ := ⟨x, mem_adjoin_simple_self κ x⟩
  let p : Polynomial κ⟮x⟯ := X ^ l - (X + C (x' ^ 2))
  have hd : (X + C (x' ^ 2) : Polynomial κ⟮x⟯).degree < l := by
    rw [degree_X_add_C]; exact_mod_cast hl
  have hm : p.Monic := monic_X_pow_sub hd
  have hp : aeval w p = 0 := by
    simp only [p, map_sub, map_add, map_pow, aeval_X, aeval_C]
    rw [show algebraMap κ⟮x⟯ F x' = x from rfl, ← he]; ring
  have hint : IsIntegral κ⟮x⟯ w := ⟨p, hm, hp⟩
  have hpd : p.natDegree = l := by
    apply natDegree_eq_of_degree_eq_some
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have : FiniteDimensional κ⟮x⟯ (⊤ : IntermediateField κ⟮x⟯ F) := htop ▸ adjoin.finiteDimensional hint
  have : FiniteDimensional κ⟮x⟯ F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hr : Module.finrank κ⟮x⟯ F ≤ l := by
    rw [← finrank_top', ← htop, adjoin.finrank hint, ← hpd]
    exact natDegree_le_natDegree (minpoly.min _ _ hm hp)
  have ho : l ≤ orderOf t := by
    have h1 := (as_pow (t : F →ₐ[κ⟮x⟯] F) (x := x) (w := w) hx hw (orderOf t)).2
    have h2 : ((t : F →ₐ[κ⟮x⟯] F) ^ orderOf t) w = (t ^ orderOf t) w := by
      rw [AlgHom.coe_pow, AlgEquiv.coe_pow]; rfl
    rw [h2, pow_orderOf_eq_one] at h1
    have h3 : ((orderOf t : ℕ) : F) = 0 := by simpa using h1
    exact Nat.le_of_dvd (orderOf_pos t) ((CharP.cast_eq_zero_iff F l _).1 h3)
  have h4 := finrank_fixedField_eq_card (Subgroup.zpowers t)
  rw [Nat.card_zpowers] at h4
  have h5 := Module.finrank_mul_finrank κ⟮x⟯ (fixedField (Subgroup.zpowers t)) F
  have h6 : 0 < Module.finrank κ⟮x⟯ (fixedField (Subgroup.zpowers t)) := Module.finrank_pos
  have h7 : Module.finrank κ⟮x⟯ (fixedField (Subgroup.zpowers t)) = 1 := by
    rw [h4] at h5
    nlinarith
  have h8 : z ∈ fixedField (Subgroup.zpowers t) := by
    rw [mem_fixedField_iff]
    intro f hf
    have : Subgroup.zpowers t ≤ MulAction.stabilizer _ z := Subgroup.zpowers_le.2 hz
    exact this hf
  rw [finrank_eq_one_iff.1 h7, mem_bot] at h8
  obtain ⟨c, rfl⟩ := h8
  exact c.2

theorem as_gen (x : F) : adjoin κ {(⟨x, mem_adjoin_simple_self κ x⟩ : κ⟮x⟯)} = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top]

theorem as_orb {S : Set F} (s : F ≃+* F) (hc : ∀ c, ∃ N > 0, (s ^ N) (algebraMap κ F c) = algebraMap κ F c) (hS : ∀ z ∈ S, s z = z) :
    ∀ z ∈ adjoin κ S, ∃ N > (0 : ℕ), (s ^ N) z = z := by
  have fp : ∀ (N M : ℕ) (z : F), (s ^ N) z = z → (s ^ (N * M)) z = z := by
    intro N M z h
    induction M with
    | zero => rfl
    | succ M ih => rw [Nat.mul_succ, pow_add]; show (s ^ (N * M)) ((s ^ N) z) = z; rw [h, ih]
  intro z hz
  induction hz using adjoin_induction with
  | mem z hz => exact ⟨1, one_pos, by simpa using hS z hz⟩
  | algebraMap c => exact hc c
  | add a b _ _ ha hb =>
    obtain ⟨N, hN, h⟩ := ha
    obtain ⟨M, hM, h'⟩ := hb
    exact ⟨N * M, Nat.mul_pos hN hM, by rw [map_add, fp N M a h, mul_comm, fp M N b h']⟩
  | inv a _ ha =>
    obtain ⟨N, hN, h⟩ := ha
    exact ⟨N, hN, by rw [map_inv₀, h]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨N, hN, h⟩ := ha
    obtain ⟨M, hM, h'⟩ := hb
    exact ⟨N * M, Nat.mul_pos hN hM, by rw [map_mul, fp N M a h, mul_comm N, fp M N b h']⟩
end ProPGrothendieck.AbsoluteGenusZero.N
