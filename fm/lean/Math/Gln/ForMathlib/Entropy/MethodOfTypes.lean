import Gln.ForMathlib.Analysis.TensorPowerTrick

open Real Finset

namespace Discrete

variable {α : Type*} {n : ℕ}

open Classical in
noncomputable def letterCount (w : Fin n → α) (a : α) : ℕ := #{l | w l = a}

theorem letterCount_comp_perm (w : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    letterCount (w ∘ σ) = letterCount w :=
  funext fun _ ↦ card_equiv σ (by simp)

theorem exists_perm_of_letterCount_eq {w w₀ : Fin n → α} (eq : letterCount w = letterCount w₀) :
    ∃ σ : Equiv.Perm (Fin n), w = w₀ ∘ σ := by
  classical
  have e (a : α) : {l // w l = a} ≃ {l // w₀ l = a} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, letterCount] using congr($eq a))
  exact ⟨Equiv.ofFiberEquiv e, funext fun l ↦ (Equiv.ofFiberEquiv_map e l).symm⟩

theorem card_image_le_of_comp_perm [Fintype α] {β : Type*} [DecidableEq β] {τ : (Fin n → α) → β}
    (hτ : ∀ w (σ : Equiv.Perm (Fin n)), τ (w ∘ σ) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) := ⟨letterCount (w b) a, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_of_letterCount_eq (funext fun a ↦ congr(($same a).val))
    rw [Subtype.ext_iff, ← eq, ← eq, hσ, hτ]
  simpa using Fintype.card_le_of_injective count injective

def Rearrangement (w₀ : Fin n → α) := {w : Fin n → α // letterCount w = letterCount w₀}

namespace Rearrangement

variable (w₀ : Fin n → α)

noncomputable instance instFintype [Fintype α] : Fintype (Rearrangement w₀) := Subtype.fintype _

instance instInhabited : Inhabited (Rearrangement w₀) := ⟨⟨w₀, rfl⟩⟩

instance : MulAction (Equiv.Perm (Fin n)) (Rearrangement w₀) where
  smul σ w := ⟨w.1 ∘ σ.symm, (letterCount_comp_perm ..).trans w.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Rearrangement w₀) where
  exists_smul_eq w w' :=
    have ⟨σ, eq⟩ := exists_perm_of_letterCount_eq (w'.2.trans w.2.symm)
    ⟨σ⁻¹, Subtype.ext eq.symm⟩

variable {w₀} in
@[to_additive]
theorem prod_comp {M : Type*} [CommMonoid M] (w : Rearrangement w₀) (f : α → M) :
    ∏ l, f (w.1 l) = ∏ l, f (w₀ l) := by
  obtain ⟨σ, eq⟩ := exists_perm_of_letterCount_eq w.2
  exact eq ▸ Equiv.prod_comp σ fun l ↦ f (w₀ l)

open Classical in
theorem sum_prod_eq_card_mul [Fintype α] (a : α → ℝ) :
    ∑ w with letterCount w = letterCount w₀, ∏ l : Fin n, a (w l) =
      Fintype.card (Rearrangement w₀) * ∏ l, a (w₀ l) :=
  calc _ = ∑ w : Rearrangement w₀, ∏ l, a (w.1 l) := sum_subtype _ (by simp) _
    _ = _ := by simp [prod_comp _ a]

theorem card_mul_prod_le [Fintype α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Fintype.card (Rearrangement w₀) * ∏ l, a (w₀ l) ≤ (∑ i, a i) ^ n := by
  rw [← sum_prod_eq_card_mul, Fintype.sum_pow]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ ha _

end Rearrangement

theorem sum_le_of_card_mul_prod_le [Fintype α] {a : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (w : Fin n → α), Fintype.card (Rearrangement w) * ∏ l, a (w l) ≤ b ^ n) :
    ∑ i, a i ≤ b := by
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) hb fun (n : ℕ) ↦ ?_
  let types := univ.image (letterCount : (Fin n → α) → _)
  calc (∑ i, a i) ^ n = ∑ c ∈ types, ∑ w : Fin n → α with letterCount w = c, ∏ l, a (w l) := by
        rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
    _ ≤ #types • b ^ n := sum_le_card_nsmul _ _ _ <| forall_mem_image.2 fun w _ ↦
        (Rearrangement.sum_prod_eq_card_mul w a).trans_le (h n w)
    _ ≤ (n + 1) ^ Fintype.card α • b ^ n := by
        grw [card_image_le_of_comp_perm letterCount_comp_perm]
    _ = _ := by simp [exp_nat_mul, exp_log n.cast_add_one_pos, mul_comm]

end Discrete
