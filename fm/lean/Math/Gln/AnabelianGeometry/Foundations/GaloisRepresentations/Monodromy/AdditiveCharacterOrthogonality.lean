import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Finset
namespace PadicSections.G.FunctionFieldLanglands.MomentCountOrthogonality
variable {I X : Type} [Fintype I] [Fintype X]
theorem cnt [Nonempty X] (m : ℕ) (S : Finset (I → X)) (h : ∀ z ∈ S, (univ.image z).card ≤ m) : S.card ≤ Fintype.card X ^ m * m ^ Fintype.card I := by
  refine (card_le_card (t := univ.image fun q : (Fin m → X) × (I → Fin m) => q.1 ∘ q.2) fun z hz => ?_).trans (card_image_le.trans (by simp))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := univ.image z) (β := Fin m) (by simpa only [Fintype.card_coe, Fintype.card_fin] using h z hz)
  exact mem_image.2 ⟨(Function.extend e Subtype.val fun _ => Classical.arbitrary X, fun a => e ⟨z a, by simp⟩), mem_univ _, funext fun a => by simp [e.injective.extend_apply]⟩
omit [Fintype X] in
theorem img {z : I → X} (h : ∀ a, ∃ b ≠ a, z b = z a) : (univ.image z).card * 2 ≤ Fintype.card I ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c → z b = z a → z c = z a → (univ.image z).card * 2 < Fintype.card I := by
  have : ∀ x ∈ univ.image z, 2 ≤ #{a | z a = x} := fun x hx => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    obtain ⟨b, h1, h2⟩ := h a
    exact one_lt_card.2 ⟨b, by simpa, a, by simp, h1⟩
  rw [← card_univ, card_eq_sum_card_image z univ, ← smul_eq_mul, ← sum_const]
  exact ⟨sum_le_sum this, fun a b c _ _ _ _ _ => sum_lt_sum this ⟨z a, by simp, two_lt_card_iff.2 ⟨a, b, c, by simp [*]⟩⟩⟩
omit [Fintype I] in
theorem pb {F : I → ℂ} {B : ℝ} (h : ∀ a, ‖F a‖ ≤ B) (s : Finset I) : ‖∏ a ∈ s, F a‖ ≤ B ^ s.card := by
  rw [norm_prod, ← prod_const]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => h a
theorem sb {α : Type} {S : Finset α} {f : α → ℂ} {t c : ℝ} (t0 : 0 ≤ t) (h : ∀ a ∈ S, ‖f a‖ ≤ t) (hc : S.card ≤ c) : ‖∑ a ∈ S, f a‖ ≤ c * t :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans (by rw [nsmul_eq_mul]; gcongr))
def ker (z : I → X) (c c' : I) : Prop := z c = z c'
theorem pair [Nonempty X] {F : I → X → ℂ} {B η : ℝ} (B1 : 1 ≤ B) (h : ∀ a x, ‖F a x‖ ≤ B) {z₀ : I → X} {a b : I} (ab : a ≠ b) (h1 : z₀ b = z₀ a) (h2 : ∀ c, c ≠ a → c ≠ b → z₀ c ≠ z₀ a)
    (h3 : ∀ a, ∃ b ≠ a, z₀ b = z₀ a) {m : ℕ} (hm : Fintype.card I = (m + 1) * 2) (h4 : ‖∑ x, F a x * F b x‖ ≤ η) :
    ‖∑ z : I → X with ker z = ker z₀, ∏ c, F c (z c)‖ ≤ Fintype.card X ^ m * (m + 1) ^ Fintype.card I * (B ^ Fintype.card I * (η + Fintype.card I * (B * B))) := by
  have η0 := (norm_nonneg _).trans h4
  let J : Finset I := {a, b}ᶜ
  have hJ : ∀ c, c ∈ J ↔ c ≠ a ∧ c ≠ b := by simp [J]
  have hk : ∀ {z : I → X}, ker z = ker z₀ ↔ ∀ c c', z c = z c' ↔ z₀ c = z₀ c' := by simp [funext_iff, ker]
  rw [← sum_fiberwise_of_maps_to (g := fun (z : I → X) (c : J) => z c) fun z hz => mem_image_of_mem _ hz]
  refine sb (by positivity) (fun r hr => ?_) ?_
  · obtain ⟨z₁, hz, rfl⟩ := mem_image.1 hr
    have hz := hk.1 (mem_filter.1 hz).2
    rw [sum_bij' (t := (J.image z₁)ᶜ) (g := fun u => (∏ c ∈ J, F c (z₁ c)) * (F a u * F b u)) (fun z _ => z a) (fun u _ c => if c ∈ J then z₁ c else u), ← mul_sum, norm_mul]
    · refine mul_le_mul ((pb (fun _ => h _ _) J).trans (pow_le_pow_right₀ B1 (card_le_univ _))) ?_ (by positivity) (by positivity)
      rw [eq_sub_of_add_eq' (sum_add_sum_compl (J.image z₁) fun u => F a u * F b u)]
      exact (norm_sub_le _ _).trans (add_le_add h4 (sb (by positivity) (fun u _ => norm_mul_le_of_le (h _ _) (h _ _)) (by exact_mod_cast card_image_le.trans (card_le_univ _))))
    all_goals simp only [mem_filter, mem_univ, true_and, hk, funext_iff, Subtype.forall, mem_compl, mem_image, not_exists, not_and]
    · intro z ⟨e1, e2⟩ c hc; grind
    · intro u hu; refine ⟨fun c c' => ?_, fun c hc => if_pos hc⟩; grind
    · intro z ⟨e1, e2⟩ c; grind
    · intro u hu; grind
    · intro z ⟨e1, e2⟩
      rw [← prod_compl_mul_prod {a, b}, prod_pair ab, (e1 b a).2 h1]
      exact congrArg (· * _) (prod_congr rfl fun c hc => by rw [e2 c hc])
  · norm_cast
    refine (cnt m _ fun r hr => ?_).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left m.le_succ _).trans (Nat.pow_le_pow_right m.succ_pos (Fintype.card_subtype_le _))))
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    have hz := hk.1 (mem_filter.1 hz).2
    have := (img (z := z) (by simpa only [hz] using h3)).1
    refine (card_le_card (t := (univ.image z).erase (z a)) fun x hx => ?_).trans (by rw [card_erase_of_mem (by simp)]; omega)
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    have := (hJ c).1 c.2
    simpa [hz] using h2 c this.1 this.2
omit [Fintype I] in
theorem pd {a b : I → ℂ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h : ∀ i, ‖a i - b i‖ ≤ δ) (hb : ∀ i, ‖b i‖ ≤ 1) (s : Finset I) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ 3 ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, show ∀ x y z w : ℂ, x * y - z * w = x * (y - w) + (x - z) * w by intros; ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le_of_le ((norm_le_insert' _ _).trans (add_le_add (hb i) ((h i).trans h1))) ih) (norm_mul_le_of_le (h i) (pb hb s))).trans ?_)
    have := le_mul_of_one_le_left h0 (one_le_pow₀ (n := s.card) (show (1 : ℝ) ≤ 3 by norm_num))
    rw [one_pow, pow_succ]; linarith
def HasDivisibleSignedCounts (p : ℕ) (ε : I → ℤ) (z : I → X) : Prop := ∀ a, (p : ℤ) ∣ ∑ c, if ker z c a then ε c else 0
theorem orth {V : Type} [Fintype V] [AddCommGroup V] {p : ℕ} (e : X → AddChar V ℂ) (h : ∀ c : X →₀ ℤ, c.support.card ≤ Fintype.card I → ((c.prod fun x n => e x ^ n) = 1 ↔ ∀ x, (p : ℤ) ∣ c x))
    (ε : I → ℤ) (F : I → X → ℂ) : ∑ g, ∏ a, ∑ x, F a x * (e x ^ ε a) g = Fintype.card V * ∑ z with HasDivisibleSignedCounts p ε z, ∏ a, F a (z a) := by
  simp only [prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, ← AddChar.prod_apply]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have := h (∑ a, Finsupp.single (z a) (ε a)) ((card_le_card (t := univ.image z) fun x hx => by
    obtain ⟨a, -, ha⟩ := Finsupp.mem_support_finsetSum _ hx
    simp [(Finsupp.mem_support_single _ _ _).1 ha |>.1]).trans card_image_le)
  rw [← Finsupp.prod_finsetSum_index (by simp) (by simp [zpow_add]), prod_congr rfl fun a _ => Finsupp.prod_single_index (zpow_zero _)] at this
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at this
  rw [← mul_sum, AddChar.sum_eq_ite, if_congr (P := ∏ a, e (z a) ^ ε a = 0) (Q := HasDivisibleSignedCounts p ε z) (this.trans ⟨fun H a => H _, fun H x => ?_⟩) rfl rfl]
  · split_ifs <;> simp [mul_comm]
  · by_cases hx : ∃ a, z a = x
    · obtain ⟨a, rfl⟩ := hx; exact H a
    · simp [not_exists.1 hx]
end PadicSections.G.FunctionFieldLanglands.MomentCountOrthogonality
