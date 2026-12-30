import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.SeparatingFlags
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ShuffleRules
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ChosenPositions
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.PermutationCode

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Permutations Finset Lin.Sub Equiv
open scoped BigOperators
variable {L : Lin} [World L] {α κ I : Type} [Fintype α] [Nonempty α] [Fintype κ] [Nonempty κ] {F : ℕ → L.Sub α} {T N j₀ : ℕ} {c v : ℝ}

theorem exists_padded (g : Mat (κ × α) (κ × α)) :
    ∃ g' : Mat (Bits (Nat.clog 2 (Fintype.card κ)) × α) _, ∀ X Y : L.Sub α, cross g X Y ≤ 2 * cross g' X Y := by
  obtain ⟨e⟩ : Nonempty (κ ↪ Bits (Nat.clog 2 (Fintype.card κ))) := Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_pow_clog one_lt_two _)
  obtain ⟨r, i⟩ := e.injective.hasLeftInverse
  let g' := (Mat.pull (Prod.map r id)).comp (g.comp (.pull (Prod.map e id)))
  have b : 2 ^ Nat.clog 2 (Fintype.card κ) ≤ 2 * Fintype.card κ := by
    rcases h : Nat.clog 2 (Fintype.card κ) with _ | j
    · have := Fintype.card_pos (α := κ); omega
    · have := Nat.pow_lt_of_lt_clog (show j < Nat.clog 2 (Fintype.card κ) by omega); omega
  refine ⟨g', fun X Y => ?_⟩
  have : exc ((X.right κ).map g) (Y.right κ) ≤ exc ((X.right _).map g') (Y.right _) := by
    refine le_trans (excess_mono₃ (map_le_iff.2 fun x m => ?_) (map_le_iff.2 fun x m => ?_)) (excess_map_le₃ (.pull (Prod.map e id)) ..)
    · exact ⟨_, ⟨fun p => x (r p.1, p.2), mem_right.2 fun b => mem_right.1 m (r b), rfl⟩, by simp [g', i _, Prod.map]⟩
    · simpa using fun _ => mem_right.1 m _
  rw [cross, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), mul_div_assoc, ← mul_assoc, cross]
  simp only [Nat.card_eq_fintype_card]; gcongr
  exacts [exc_nonneg .., by simpa using (Nat.cast_le (α := ℝ)).2 b]

def Passes (N T : ℕ) (F : ℕ → L.Sub α) (g : Mat (κ × α) (κ × α)) : Prop := ∀ k : ℕ, Fintype.card κ ≤ 2 ^ k → ∀ v ∈ Set.Icc (0 : ℝ) 1, 68 * (k + 1) ≤ v ^ 2 * N →
  (∀ t < T, moved (F t) g ≤ v) ∧ squares T F g ≤ Nat.card κ * Nat.card α * (T ^ 2 * v ^ 2 + 2)

theorem HasChains.exists_passes (h : HasChains L c j₀) {l : ℕ} (o : j₀ ≤ l) (T) {κ₁ κ₂ κ₃ κ₄ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
    [Nonempty κ₁] [Nonempty κ₂] [Nonempty κ₃] [Nonempty κ₄] (g₁ g₂ g₃ g₄) : ∃ F : ℕ → L.Sub (Bits (2 ^ l)), Chain T F ∧ (∀ t, Neutral (F t)) ∧
      (∀ t < T, c ≤ moved (F t) (.pull Prod.swap)) ∧ Passes (κ := κ₁) (2 ^ l) T F g₁ ∧ Passes (κ := κ₂) (2 ^ l) T F g₂ ∧
        Passes (κ := κ₃) (2 ^ l) T F g₃ ∧ Passes (κ := κ₄) (2 ^ l) T F g₄ := by
  have key {κ : Type} [Fintype κ] [Nonempty κ] (g) : ∃ p : Σ k, Mat (Bits k × Bits (2 ^ l)) (Bits k × Bits (2 ^ l)), ∀ Z : ℕ → L.Sub _,
      (p.1 ≤ 2 ^ l → Gentle T Z p.2 ((4 + √p.1) / √(2 ^ l))) → Passes (κ := κ) (2 ^ l) T (fun t => if t < T then Z t else ⊥) g := by
    obtain ⟨g', e⟩ := exists_padded (L := L) g
    refine ⟨⟨_, g'⟩, fun Z h k l' v ⟨v0, v1⟩ b => ?_⟩
    grw [← Nat.clog_le_of_le_pow l'] at b; push_cast at b; dsimp only at h
    replace h := h (by rify; grw [v1] at b; linarith [(Nat.clog 2 (Fintype.card κ)).cast_nonneg (α := ℝ)])
    have u : (4 + √(Nat.clog 2 (Fintype.card κ))) / √(2 ^ l) ≤ v / 2 := by
      generalize Nat.clog 2 (Fintype.card κ) = k at b
      refine le_of_sq_le_sq ?_ (by positivity); rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      linarith [Real.sq_sqrt k.cast_nonneg, sq_nonneg (4 * √k - 1)]
    refine ⟨fun t m => by simp only [m, ite_true]; exact (e ..).trans (by linarith [(h t m).1]), ?_⟩
    simp only [squares, drop]; rw [sum_comm, ← div_le_iff₀' (mul_pos (Scales.card_pos _) (Scales.card_pos _)), sum_div]
    refine (sum_le_card_nsmul _ _ (T * v ^ 2 + 2 / T) fun t m => ?_).trans ?_
    · have k := (h t (mem_range.1 m)).2; grw [u] at k
      rw [sum_div]; refine (sum_le_sum (g := fun d => 2 * cross g' (Z (t + d)) (Z t)) fun d _ => le_trans ?_ (e ..)).trans ?_
      · simp only [cross, mem_range.1 m, ite_true]; gcongr; split <;> simp
      rw [← mul_sum, div_eq_mul_one_div]; linarith [show 0 ≤ T * v ^ 2 by positivity]
    rw [card_range, nsmul_eq_mul, mul_add, mul_div_left_comm]; linarith [div_self_le_one (T : ℝ)]
  obtain ⟨⟨p₁, h₁⟩, p₂, h₂⟩ := And.intro (key g₁) (key g₂)
  obtain ⟨⟨p₃, h₃⟩, p₄, h₄⟩ := And.intro (key g₃) (key g₄)
  obtain ⟨Z, n, a, f, g⟩ := h ⟨l, 4, _, fun j => (![p₁, p₂, p₃, p₄] j).2⟩ o T
  refine ⟨_, ⟨fun s t l => ?_, fun l => by simp [l]⟩, fun t => ?_, fun t l => by simpa [l] using! f t, h₁ Z (g 0), h₂ Z (g 1), h₃ Z (g 2), h₄ Z (g 3)⟩
  · beta_reduce; split_ifs; exacts [a l, by omega, bot_le, le_rfl]
  · split; exacts [n t, Neutral.bot]

theorem exists_split_test [Fintype I] [DecidableEq I] [Nonempty I] (g : ℕ) [NeZero g] (π : α → I → I) :
    ∃ m : Mat (((I → Fin (g * g)) × (Fin (Fintype.card I / g) → I)) × α) _, ∀ X : L.Sub α, ∃ B : (I → Fin (g * g)) → L.Sub α,
      (∀ ω, ∀ i ∈ chosen ω, ∀ j, CutBy {a | π a i = j} (B ω)) ∧ 𝔼 ω, dist X (B ω) / Nat.card α ≤ 2 * moved X m + 1 / g := by
  have g0 := NeZero.pos g
  have (S : Finset I) : ∃ σ : Fin (Fintype.card I / g) → I, #S ≤ Fintype.card I / g → ∀ i ∈ S, ∃ t, σ t = i :=
    ⟨fun t => S.toList.getD t (Classical.arbitrary I), fun l i m =>
      let ⟨t, k, e⟩ := List.getElem_of_mem (mem_toList.2 m); ⟨⟨t, k.trans_le (by simpa)⟩, (List.getD_eq_getElem _ _ k).trans e⟩⟩
  choose σ e using this
  obtain ⟨m, h⟩ := exists_message_test (K := L) fun (ω : I → Fin (g * g)) a t => π a (σ (chosen ω) t)
  refine ⟨m, fun X => ?_⟩
  obtain ⟨B, s, d⟩ := h X
  refine ⟨fun ω => if #(chosen ω) ≤ Fintype.card I / g then B ω else ⊤, fun ω i m j => ?_, ?_⟩
  · beta_reduce; split_ifs with l
    · obtain ⟨t, rfl⟩ := e _ l i m; exact s ω {f | f t = j}
    · exact fun _ _ => trivial
  have : 𝔼 ω : I → Fin (g * g), (#(chosen ω) : ℝ) ≤ Fintype.card I / (g * g) := by
    simpa [expect_neg_distrib, neg_div] using expect_chosen (I := I) (h := g * g) (φ := fun _ _ => -1) (d := 0) (by simp) (by simp)
  calc _ ≤ 𝔼 ω, (dist X (B ω) / Nat.card α + g * #(chosen ω) / Fintype.card I) := expect_le_expect fun ω _ => by
        beta_reduce; split_ifs with l
        · exact le_add_of_nonneg_right (by positivity)
        rw [not_le, Nat.div_lt_iff_lt_mul g0, mul_comm] at l
        exact le_add_of_nonneg_of_le (by positivity) ((div_le_one_of_le₀ (by simp [dist_of_le le_top]) (by simp)).trans ((one_le_div (by positivity)).2 (mod_cast l.le)))
    _ ≤ _ := by grw [expect_add_distrib, ← expect_div, ← expect_div, ← mul_expect, this, d]; exact le_of_eq (by field_simp)

theorem exists_perms {b : ℕ} (o : 8 ≤ b) (e : 2 ^ b * b = 4 * N) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (π : Bits N → Perm I),
    Fintype.card I = 2 ^ b ∧ Pairwise fun x y => Fintype.card I ≤ 16 * #{i | π x i ≠ π y i} := by
  obtain ⟨π, -, h⟩ := Permutations.exists_code (α := Bits N) (κ := Fin b) (r := 1) (N := N) (by simpa) (by simp) (by simp [e])
  refine ⟨_, inferInstance, inferInstance, inferInstance, π, by simp, fun x y n => Nat.le_of_mul_le_mul_right (c := Fintype.card (Fin b)) ?_ (by simp; omega)⟩
  rw [← Fintype.card_prod]; refine le_trans (h n) ?_; rw [mul_assoc, ← card_univ, ← card_product]
  exact Nat.mul_le_mul_left _ (card_le_card (by grind))

end GaussianFoundations.Points.Hardness
