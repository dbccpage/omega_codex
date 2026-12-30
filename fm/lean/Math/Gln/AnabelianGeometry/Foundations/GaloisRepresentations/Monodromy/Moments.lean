import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.AdditiveCharacterOrthogonality
noncomputable section
open Classical Finset
namespace PadicSections.G.FunctionFieldLanglands.InjectiveTupleMomentEstimates
open MomentCountOrthogonality
variable {X : Type} [Fintype X] {k p : ℕ}
def sg (k : ℕ) : Fin k ⊕ Fin k → ℤ := Sum.elim 1 (-1)
omit [Fintype X] in
theorem par (hp : 2 ≤ p) {z : Fin k ⊕ Fin k → X} (h : HasDivisibleSignedCounts p (sg k) z) (a) : ∃ b ≠ a, z b = z a := by
  by_contra! hn
  have := h a
  rw [sum_eq_single a (fun b _ hb => by exact if_neg (hn b hb)) (by simp), if_pos (show ker z a a from rfl)] at this
  have : (p : ℤ) ∣ 1 := by cases a <;> simpa [sg] using this
  have := Int.le_of_dvd one_pos this
  omega
theorem t1 (hp : 2 ≤ p) (F G : Fin k → X → ℂ) : ∑ z ∈ (univ.filter (HasDivisibleSignedCounts p (sg k))).filter (fun z => Function.Injective (z ∘ Sum.inl)), ∏ a, Sum.elim F G a (z a) =
    ∑ σ : Equiv.Perm (Fin k), ∑ y : Fin k → X with Function.Injective y, ∏ s, F (σ s) (y s) * G s (y s) := by
  rw [← sum_product']
  refine (sum_bij (fun q _ => Sum.elim (q.2 ∘ q.1.symm) q.2) ?_ ?_ ?_ ?_).symm
  all_goals simp only [mem_filter, mem_univ, true_and, mem_product, Prod.forall, Prod.exists, Prod.mk.injEq]
  · refine fun σ y hy => ⟨fun a => ?_, hy.comp σ.symm.injective⟩
    unfold ker
    generalize Sum.elim (y ∘ σ.symm) y a = x
    rw [Fintype.sum_sum_type, ← Equiv.sum_comp σ, ← sum_add_distrib, sum_eq_zero fun s _ => by by_cases h : y s = x <;> simp [sg, h]]
    exact dvd_zero _
  · intro σ y hy σ' y' _ e
    obtain rfl : y = y' := funext fun s => congrFun e (.inr s)
    exact ⟨Equiv.symm_bijective.1 (Equiv.ext fun s => hy (congrFun e (.inl s))), rfl⟩
  · intro z ⟨h1, h2⟩
    have : ∀ s, ∃ t, z (.inr t) = z (.inl s) := fun s => by
      obtain ⟨t | t, a, b⟩ := par hp h1 (.inl s)
      exacts [(a (congrArg _ (h2 b))).elim, ⟨t, b⟩]
    choose τ h using this
    let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 fun s t e => h2 ((h s).symm.trans (e ▸ h t)))
    refine ⟨σ.symm, z ∘ .inr, .of_comp_right (g := σ) (by convert h2 using 1; exact funext h) σ.surjective, funext ?_⟩
    rintro (s | s); exacts [h s, rfl]
  · intro σ y _
    rw [Fintype.prod_sum_type, prod_mul_distrib, eq_comm, ← Equiv.prod_comp σ]; simp
theorem t2 [Nonempty X] (hp : 2 ≤ p) {m : ℕ} {F : Fin (m + 1) ⊕ Fin (m + 1) → X → ℂ} {B η : ℝ} (B1 : 1 ≤ B) (η0 : 0 ≤ η) (h : ∀ a x, ‖F a x‖ ≤ B)
    (h4 : p = 2 → ∀ s t, ‖∑ x, F (.inl s) x * F (.inl t) x‖ ≤ η) {c : ℕ} (hc : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = c) :
    ‖∑ z ∈ (univ.filter (HasDivisibleSignedCounts p (sg (m + 1)))).filter (fun z => ¬ Function.Injective (z ∘ Sum.inl)), ∏ a, F a (z a)‖ ≤
      (2 ^ c) ^ c * (Fintype.card X ^ m * (m + 1) ^ c * (B ^ c * (η + c * (B * B)))) := by
  have hm : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = (m + 1) * 2 := by simp [mul_two]
  subst hc
  rw [← sum_fiberwise_of_maps_to (g := ker) fun z hz => mem_image_of_mem _ hz]
  refine sb (by positivity) (fun r hr => ?_) (by exact_mod_cast (card_le_univ _).trans (by simp only [Fintype.card_fun, Fintype.card_prop, le_refl]))
  obtain ⟨z₀, hz, rfl⟩ := mem_image.1 hr
  simp only [mem_filter, mem_univ, true_and] at hz
  obtain ⟨s, t, e, st⟩ := Function.not_injective_iff.1 hz.2
  have hk : ∀ {z : _ → X}, ker z = ker z₀ → ∀ c c', z c = z c' ↔ z₀ c = z₀ c' := fun H c c' => iff_of_eq (congrFun (congrFun H c) c')
  rw [filter_filter, filter_filter, filter_congr (q := fun z => ker z = ker z₀) fun z _ => ⟨fun H => H.2.2, fun H =>
    ⟨by have := hz.1; unfold HasDivisibleSignedCounts at this ⊢; rwa [H], fun i => st (i ((hk H _ _).2 e)), H⟩⟩]
  by_cases h2 : ∀ c, c ≠ .inl s → c ≠ .inl t → z₀ c ≠ z₀ (.inl s)
  · convert pair B1 h (by simpa) e.symm h2 (par hp hz.1) hm (h4 ?_ s t)
    have := hz.1 (.inl s)
    rw [← sum_subset (subset_univ {.inl s, .inl t}) (fun c _ hc => by exact if_neg (h2 c (by grind) (by grind))), sum_pair (by simpa), if_pos (show ker z₀ _ _ from rfl), if_pos (show ker z₀ _ _ from e.symm)] at this
    have := Int.le_of_dvd (b := 2) two_pos this
    omega
  push Not at h2
  obtain ⟨c, c1, c2, c3⟩ := h2
  refine sb (by positivity) (fun z _ => (pb (fun _ => h _ _) _).trans (le_mul_of_one_le_right (by positivity) ?_)) ?_
  · exact le_add_of_nonneg_of_le η0 (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) (by nlinarith))
  · norm_cast
    refine (cnt m _ fun z hz' => ?_).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m.le_succ _))
    have H := hk (mem_filter.1 hz').2
    have := (img (z := z) (by simpa only [H] using par hp hz.1)).2 (.inl s) (.inl t) c (by simpa) c1.symm c2.symm ((H _ _).2 e.symm) ((H _ _).2 c3)
    omega
theorem t3 [Nonempty X] {m : ℕ} {F : Fin (m + 1) → X → ℂ} {b : Fin (m + 1) → ℂ} {B δ : ℝ} (B0 : 0 ≤ B) (h : ∀ a x, ‖F a x‖ ≤ B) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h2 : 1 ≤ δ * Fintype.card X)
    (h3 : ∀ s, ‖(∑ x, F s x) / Fintype.card X - b s‖ ≤ δ) (hb : ∀ s, ‖b s‖ ≤ 1) :
    ‖(∑ y : Fin (m + 1) → X with Function.Injective y, ∏ s, F s (y s)) / Fintype.card X ^ (m + 1) - ∏ s, b s‖ ≤ (3 ^ (m + 1) + m ^ (m + 1) * B ^ (m + 1)) * δ := by
  have e1 := pd h0 h1 h3 hb univ
  have e2 := sb (S := univ.filter fun y : Fin (m + 1) → X => ¬ Function.Injective y) (f := fun y => ∏ s, F s (y s)) (by positivity) (fun y _ => pb (fun _ => h _ _) _)
    (Nat.cast_le.2 (cnt m _ fun y hy => by
      have := (card_image_le (s := univ) (f := y)).lt_of_ne fun e => (mem_filter.1 hy).2 (by simpa using card_image_iff.1 e)
      simp only [card_univ, Fintype.card_fin] at this; omega))
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ] at e1
  simp only [card_univ, Fintype.card_fin, prod_const] at e1 e2
  have n0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [eq_sub_of_add_eq (sum_filter_add_sum_filter_not univ _ fun y : Fin (m + 1) → X => ∏ s, F s (y s)), sub_div, sub_right_comm, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add e1 ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine e2.trans ((le_mul_of_one_le_right (by positivity) h2).trans (le_of_eq ?_))
  push_cast; ring
theorem _root_.PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups.monodromyMoments_holds : CompactMatrixGroups.TestFunctionMomentBound := by
  intro N k B₀ ε e0
  rcases k with _ | m
  · exact ⟨1, one_pos, fun X V _ _ _ p e f w w' _ _ _ _ _ => by simp [Subsingleton.elim _ w', e0.le]⟩
  obtain ⟨B, B1, B2⟩ : ∃ B, 1 ≤ B ∧ B₀ ≤ B := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = c := ⟨_, rfl⟩
  let C₁ : ℝ := 3 ^ (m + 1) + m ^ (m + 1) * (B * B) ^ (m + 1)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin (m + 1))) * C₁ + (2 ^ c) ^ c * ((m + 1) ^ c * (B ^ c * (1 + c * (B * B))))
  have C0 : 0 < C := by positivity
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ C * δ ≤ ε := ⟨min 1 (ε / C), by positivity, min_le_left _ _, (le_div_iff₀' C0).1 (min_le_right _ _)⟩
  refine ⟨δ, d0, fun X V _ _ _ p e f w w' hp h1 h2 h3 h4 => le_trans ?_ d2⟩
  have n0 : (0 : ℝ) < Fintype.card X := pos_of_mul_pos_right (one_pos.trans_le h1) d0.le
  have : Nonempty X := Fintype.card_pos_iff.1 (by exact_mod_cast n0)
  have h2 := fun i x => (h2 i x).trans B2
  have e1 := orth e (I := Fin (m + 1) ⊕ Fin (m + 1)) (by simpa [two_mul] using h3) (sg _) (Sum.elim (fun s => f (w s)) fun s x => star (f (w' s) x))
  have e2 := t2 hp (F := Sum.elim (fun s => f (w s)) fun s x => star (f (w' s) x)) (η := δ * Fintype.card X) B1 (by positivity) (by rintro (s | s) x <;> simp [h2])
    (fun h s t => by have := (h4 (w s) (w t)).2 h; rwa [norm_div, Complex.norm_natCast, div_le_iff₀ n0] at this) hc
  rw [sum_congr (s₂ := univ.filter (HasDivisibleSignedCounts p (sg (m + 1)))) (by ext; simp) fun _ _ => rfl, ← sum_filter_add_sum_filter_not _ fun z => Function.Injective (z ∘ Sum.inl), t1 hp] at e1
  generalize Finset.sum (M := ℂ) ((univ.filter (HasDivisibleSignedCounts p (sg (m + 1)))).filter fun z : _ → X => ¬ Function.Injective (z ∘ Sum.inl)) _ = R at e1 e2
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, sg, Pi.neg_apply, Pi.one_apply, zpow_neg, zpow_one, AddChar.inv_apply', AddChar.inv_apply_eq_conj] at e1
  have e3 : (Nat.card {s : Equiv.Perm (Fin (m + 1)) // w ∘ s = w'} : ℂ) = ∑ σ : Equiv.Perm (Fin (m + 1)), ∏ s, if w (σ s) = w' s then 1 else 0 := by
    simp [Fintype.prod_boole, Fintype.card_subtype, funext_iff]
    rw [natCast_card_filter]; exact sum_congr rfl fun _ _ => by congr
  simp only [prod_div_distrib, prod_mul_distrib (f := fun s => ∑ x, _), ← sum_div, star_sum, star_mul', prod_const, card_univ, Fintype.card_fin]
  erw [e1]
  rw [e3, div_right_comm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), add_div, add_sub_right_comm, sum_div, ← sum_sub_distrib, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add (sb (by positivity) (fun σ _ => t3 (F := fun s x => f (w (σ s)) x * star (f (w' s) x)) (by positivity)
    (fun s x => norm_mul_le_of_le (h2 _ _) (by simp [h2])) d0.le d1 h1 (fun s => (h4 _ _).1) fun s => by split_ifs <;> simp) le_rfl) ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine e2.trans (le_trans (b := (2 ^ c) ^ c * (Fintype.card X ^ m * (m + 1) ^ c * (B ^ c * (δ * Fintype.card X + c * (B * B) * (δ * Fintype.card X))))) ?_ (le_of_eq (by ring)))
  gcongr _ * (_ * (_ * (_ + ?_)))
  exact le_mul_of_one_le_right (by positivity) h1
end PadicSections.G.FunctionFieldLanglands.InjectiveTupleMomentEstimates
