import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.HeightImagePreimage

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace HeightLimitLattices.Wa
open AbcFoundations FiniteLengthSystem

variable {A : Arith} {dg : Degree A} {C : ℝ} {L : Type} [Field L] [NumberField L] {G : Type} [Fintype G]

structure Bud (L : Type) [Field L] [NumberField L] (G : Type) [Fintype G] (c H : ℝ) : Prop where
  one : 1 ≤ H
  small : Small L (c * H)
  log : Real.log (2 * card (G × B L) + 2) ≤ c * H

theorem card_B_pos : 0 < card (B L) := by
  rw [← Module.finrank_eq_card_basis (integralBasis L)]
  exact Module.finrank_pos

namespace Bud
variable {c H : ℝ} (b : Bud L G c H)
include b
theorem mu_le : mu (card (G × B L)) ≤ c * (H * card (G × B L)) := by
  have := mul_le_mul_of_nonneg_left b.log (Nat.cast_nonneg (card (G × B L)))
  unfold mu; linarith
theorem mu_le' {n : ℕ} (h : n ≤ 4 * card (G × B L)) : mu n ≤ 16 * c * (H * card (G × B L)) := by
  have h1 := mu_mono (show n ≤ 2 * (2 * card (G × B L)) by omega)
  linarith [mu_two_mul (2 * card (G × B L)), mu_two_mul (card (G × B L)), b.mu_le]
theorem errorTerm_le_two_mul : er (c * H) (card (G × B L)) ≤ 2 * c * (H * card (G × B L)) := by
  have := b.mu_le
  unfold er; linarith
theorem m_le : (card (G × B L) : ℝ) ≤ H * card (G × B L) := le_mul_of_one_le_left (Nat.cast_nonneg _) b.one
theorem cH : 0 ≤ c * H := (log_nonneg' _).trans b.log
theorem card_le : (card G : ℝ) ≤ Real.exp (c * H) := by
  have h := (Real.log_le_iff_le_exp (by positivity)).1 b.log
  have : card G ≤ card (G × B L) := by rw [card_prod]; exact Nat.le_mul_of_pos_right _ card_B_pos
  have : (card G : ℝ) ≤ card (G × B L) := by exact_mod_cast this
  linarith [(Nat.cast_nonneg (card (G × B L)) : (0 : ℝ) ≤ _)]
theorem lower (hC : 0 ≤ C) (F : FieldLaws dg C L) (S : A.M.Sub (G × B L)) (hS : A.Word S) :
    -(C * (2 * c * (H * card (G × B L)))) ≤ HeightForForm dg S (EmbeddingNormSqForm L G) :=
  (neg_le_neg (mul_le_mul_of_nonneg_left b.errorTerm_le_two_mul hC)).trans (F.lower G S _ b.small hS)
theorem upper (hC : 0 ≤ C) (F : FieldLaws dg C L) (S : A.M.Sub G) (hS : A.Word S) (hd : -(card G : ℝ) ≤ dg.deg S) :
    HeightForForm dg (ext L S) (EmbeddingNormSqForm L G) ≤ (1 + C * (2 * c)) * (H * card (G × B L)) := by
  have h1 := F.upper G S _ b.small hS
  have h2 := mul_le_mul_of_nonneg_left b.errorTerm_le_two_mul hC
  have h3 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (card (B L)))
  have h4 := b.m_le
  have h5 : (card (G × B L) : ℝ) = card G * card (B L) := by rw [card_prod]; push_cast; rfl
  linarith
theorem sup_inf (H' : HtLaws dg C) (F : FieldLaws dg C L) (K : ChartLaws L) {S S' : A.M.Sub (G × B L)}
    (hS : A.Word S) (hS' : A.Word S') {a a' : ℝ} (ha : HeightForForm dg S (EmbeddingNormSqForm L G) ≤ a * (H * card (G × B L)))
    (ha' : HeightForForm dg S' (EmbeddingNormSqForm L G) ≤ a' * (H * card (G × B L))) :
    HeightForForm dg (S ⊔ S') (EmbeddingNormSqForm L G) ≤ (a + a' + 3 * C * c) * (H * card (G × B L)) ∧
    HeightForForm dg (S ⊓ S') (EmbeddingNormSqForm L G) ≤ (a + a' + 3 * C * c) * (H * card (G × B L)) := by
  have hC : 0 ≤ C := zero_le_one.trans H'.one_le
  have h1 := H'.sup_inf S S' _ hS hS' (K.pos G)
  have h2 := b.lower hC F _ (Arith.word_sup hS hS')
  have h3 := b.lower hC F _ (Arith.word_inf hS hS')
  have h4 := mul_le_mul_of_nonneg_left b.mu_le hC
  constructor <;> linarith
open Classical in
theorem op (T : TauLaws dg) (H' : HtLaws dg C) (F : FieldLaws dg C L) (K : ChartLaws L)
    (hd : -(card G : ℝ) ≤ dg.deg (⊤ : A.M.Sub G)) {θ q₁ q₂ : Matrix G G L} (hu : IsUnit q₂) (e : q₂ * θ = q₁)
    {c₁ c₂ : ℝ} (h₁ : ∀ g g', IsIntegral ℤ (q₁ g g') ∧ ∀ σ : L →+* ℂ, ‖σ (q₁ g g')‖ ≤ Real.exp (c₁ * H))
    (h₂ : ∀ g g', IsIntegral ℤ (q₂ g g') ∧ ∀ σ : L →+* ℂ, ‖σ (q₂ g g')‖ ≤ Real.exp (c₂ * H))
    {S : A.M.Sub (G × B L)} (hS : A.Word S) {a : ℝ} (ha : HeightForForm dg S (EmbeddingNormSqForm L G) ≤ a * (H * card (G × B L))) :
    HeightForForm dg (S.map (ratM θ) : A.M.Sub (G × B L)) (EmbeddingNormSqForm L G) ≤
      (a + 2 + 2 * c + |c₁| + |c₂| + 70 * C * c) * (H * card (G × B L)) := by
  have hC : 0 ≤ C := zero_le_one.trans H'.one_le
  have hH : 0 ≤ H := zero_le_one.trans b.one
  have ab : ∀ x : ℝ, Real.exp (x * H) ≤ Real.exp (|x| * H) := fun x =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self x) hH)
  obtain ⟨t₁, e₁, n₁⟩ := int_mat K q₁ b.card_le fun g g' => ⟨(h₁ g g').1, fun σ => ((h₁ g g').2 σ).trans (ab _)⟩
  obtain ⟨t₂, e₂, n₂⟩ := int_mat K q₂ b.card_le fun g g' => ⟨(h₂ g g').1, fun σ => ((h₂ g g').2 σ).trans (ab _)⟩
  obtain ⟨p, hp⟩ := hu.exists_left_inv
  have hp' : ratM p * intCastMatrix₂ ℚ t₂ = 1 := by rw [← e₂, ← K.rat_mul, hp, K.rat_one]
  have a1 := ht_map T H' (K.pos G) (add_nonneg b.cH (by positivity)) (b.lower hC F) t₁ n₁ hS
  have a2 := ht_back T H' (K.pos G) (add_nonneg b.cH (by positivity)) (b.lower hC F) t₂ _ hp' n₂
    (Arith.word_map (ratM θ) hS)
  rw [PP.Sub.map_map, ← e₂, ← K.rat_mul, e, e₁] at a2
  have a3 := b.upper hC F ⊤ Arith.word_top hd
  rw [ext, PP.Sub.pi_top] at a3
  have a4 := mul_le_mul_of_nonneg_left (b.mu_le' (show 3 * card (G × B L) ≤ _ by omega)) hC
  have a5 := mul_le_mul_of_nonneg_left (b.mu_le' (show card (G × B L) + card (G × B L) ≤ _ by omega)) hC
  have a6 := b.m_le
  linarith
end Bud

theorem exists_iso {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N]
    (U : RkLat.IsUltra 𝒰 T N) (f g : ∀ j, T j → T j) (hf : ∀ j, Monotone (f j)) (hg : ∀ j, Monotone (g j))
    (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ x, f j (g j x) = x ∧ g j (f j x) = x ∧ val (f j x) = val x) :
    ∃ e : N ≃o N, (∀ x, val (e x) = val x) ∧ ∀ x, e (U.cls x) = U.cls fun j => f j (x j) := by
  obtain ⟨F, hF, -⟩ := U.exists_map U f 1 (h.mono fun j h => ⟨hf j, fun a b _ => by rw [(h a).2.2, (h b).2.2, one_mul]⟩)
  obtain ⟨F', hF', -⟩ := U.exists_map U g 1 (h.mono fun j h => ⟨hg j, fun a b _ => by
    rw [← (h (g j a)).2.2, ← (h (g j b)).2.2, (h a).1, (h b).1, one_mul]⟩)
  refine ⟨OrderIso.ofHomInv F F' (OrderHom.ext _ _ (funext (U.surj.forall.2 fun x => ?_)))
    (OrderHom.ext _ _ (funext (U.surj.forall.2 fun x => ?_))), U.surj.forall.2 fun x => ?_, hF⟩
  · change F (F' _) = U.cls x
    rw [hF', hF]
    exact U.cls_congr (h.mono fun j h => (h _).1)
  · change F' (F _) = U.cls x
    rw [hF, hF']
    exact U.cls_congr (h.mono fun j h => (h _).2.1)
  · change val (F _) = _
    rw [hF, U.val_cls, U.val_cls]
    exact ultralimit_congr (h.mono fun j h => (h _).2.2)

end HeightLimitLattices.Wa
