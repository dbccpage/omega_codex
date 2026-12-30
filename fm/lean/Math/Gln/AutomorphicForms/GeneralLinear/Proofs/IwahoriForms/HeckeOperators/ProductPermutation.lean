import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.DigitExpansion

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃
open GeneralLinearForms.Proofs₂.TypeSubgroup

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def Q {ρ : Type} (r : ρ → K) (i j : ℕ) (τ : Kˣ) (b : Blk n i → ρ) (c : Blk n j → ρ) (b' : Blk n i → ρ) (c' : Blk n j → ρ) : Prop :=
  (∀ p, p.1.2.val < j → b' p = b p) ∧ (∀ p, i ≤ p.1.1.val → c' p = c p) ∧ ∃ δ : Blk n i → K, (∀ p, ‖δ p‖ ≤ 1) ∧
    Z i τ (fun p => r (b p)) (fun p => r (c p)) = blk (fun p => r (c' p)) + blk (sc j τ ((fun p => r (b' p)) + sc i τ δ))

theorem exi {ρ : Type} (r : ρ → K) (le1 : ∀ o, ‖r o‖ ≤ 1) (ex : ∀ x : K, ‖x‖ ≤ 1 → ∃ o, ‖x - r o‖ < 1) (τ : Kˣ)
    (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖) {i j : ℕ} (hij : i ≤ j) (b : Blk n i → ρ) (c : Blk n j → ρ) :
    ∃ b' c', Q r i j τ b c b' c' := by
  have hZ : IsIntegralMatrix₁₄ (Z i τ (fun p => r (b p)) (fun p => r (c p))) := integral_blockProduct_of_norm_le_one hij τ hτ.le (fun _ => le1 _) (fun _ => le1 _)
  choose x y d hd hz using fun a e => scal r ex τ hs _ (hZ a e)
  refine ⟨fun p => if p.1.2.val < j then b p else y p.1.1 p.1.2, fun p => if p.1.1.val < i then x p.1.1 p.1.2 else c p,
    fun p h => if_pos h, fun p h => if_neg (by omega), fun p => if p.1.2.val < j then 0 else d p.1.1 p.1.2, ?_, ?_⟩
  · intro p
    dsimp only
    split_ifs
    · simp
    · exact hd _ _
  · ext a e
    by_cases ha : a.val < i
    · by_cases he : j ≤ e.val
      · rw [digit_expansion_entry hij τ _ _ _ ha he, hz a e]
        simp only [if_pos ha, if_neg (not_lt.2 he)]
      · have he' : e.val < j := by omega
        unfold Z
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, blk_mul_blk_eq_zero_of_col_lt _ _ he', blk_not (i := j) _ (by omega),
          blk_not (i := j) _ (by omega)]
        by_cases h : a.val < i ∧ i ≤ e.val
        · rw [blk_of _ h, blk_of _ h, sc_hi hij, Pi.add_apply, sc_self]
          simp only [if_pos he']
          have := τ.ne_zero
          simp
          field_simp
        · rw [blk_not _ h, blk_not _ h]; simp
    · unfold Z
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, blk_mul_blk_eq_zero_of_le_row _ _ (by omega), blk_not (i := i) _ (by omega),
        blk_not (i := i) _ (by omega)]
      by_cases h : a.val < j ∧ j ≤ e.val
      · rw [blk_of _ h, blk_of _ h, sc_lo hij]
        simp only [if_neg ha]
        simp
      · rw [blk_not _ h, blk_not _ h]; simp

theorem inj2 {ρ : Type} (r : ρ → K) (le1 : ∀ o, ‖r o‖ ≤ 1) (inj : ∀ o o', ‖r o - r o'‖ < 1 → o = o') (τ : Kˣ)
    (hτ : ‖(τ : K)‖ < 1) {i j : ℕ} (hij : i ≤ j) (b₁ b₂ b' : Blk n i → ρ) (c₁ c₂ c' : Blk n j → ρ)
    (h₁ : Q r i j τ b₁ c₁ b' c') (h₂ : Q r i j τ b₂ c₂ b' c') : b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨p1, q1, δ₁, d1, z1⟩ := h₁
  obtain ⟨p2, q2, δ₂, d2, z2⟩ := h₂
  have sm : ∀ w : K, ‖w‖ ≤ 1 → ‖(τ : K) * w‖ < 1 := fun w hw => by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw) hτ
  have P : blk (fun p => r (b₁ p)) * blk (sc i τ fun p => r (c₁ p)) = blk (fun p => r (b₂ p)) * blk (sc i τ fun p => r (c₂ p)) :=
    blockUnipotent_mul_congr _ _ _ _ (fun p h => by rw [← p1 p h, ← p2 p h]) (fun p h => by rw [sc_lo hij, sc_lo hij, ← q1 p h, ← q2 p h])
  have key : ∀ (a e : Fin n) (ha : a.val < i) (he : j ≤ e.val),
      b₁ ⟨(a, e), ha, hij.trans he⟩ = b₂ ⟨(a, e), ha, hij.trans he⟩ ∧ c₁ ⟨(a, e), ha.trans_le hij, he⟩ = c₂ ⟨(a, e), ha.trans_le hij, he⟩ := by
    intro a e ha he
    have e1 := congrFun (congrFun z1 a) e
    have e2 := congrFun (congrFun z2 a) e
    rw [block_product_entry hij τ _ _ ha he, digit_expansion_entry hij τ _ _ _ ha he] at e1 e2
    rw [P] at e1
    have e3 : r (b₁ ⟨(a, e), ha, hij.trans he⟩) - r (b₂ ⟨(a, e), ha, hij.trans he⟩) =
        τ * (τ * (δ₁ ⟨(a, e), ha, hij.trans he⟩ - δ₂ ⟨(a, e), ha, hij.trans he⟩) -
          (r (c₁ ⟨(a, e), ha.trans_le hij, he⟩) - r (c₂ ⟨(a, e), ha.trans_le hij, he⟩))) := by
      linear_combination e1 - e2
    have hb := inj _ _ (by rw [e3]; exact sm _ (norm_sub_le_one_of_le_one₂ (sm _ (norm_sub_le_one_of_le_one₂ (d1 _) (d2 _))).le (norm_sub_le_one_of_le_one₂ (le1 _) (le1 _))))
    refine ⟨hb, inj _ _ ?_⟩
    rw [hb, sub_self] at e3
    have e4 := (mul_eq_zero.1 e3.symm).resolve_left τ.ne_zero
    rw [← sub_eq_zero.1 e4]
    exact sm _ (norm_sub_le_one_of_le_one₂ (d1 _) (d2 _))
  constructor
  · funext p
    by_cases h : p.1.2.val < j
    · rw [← p1 p h, ← p2 p h]
    · exact (key p.1.1 p.1.2 p.2.1 (by omega)).1
  · funext p
    by_cases h : i ≤ p.1.1.val
    · rw [← q1 p h, ← q2 p h]
    · exact (key p.1.1 p.1.2 (by omega) p.2.2).2

theorem permP2 {ρ : Type} (r : ρ → K) (le1 : ∀ o, ‖r o‖ ≤ 1) (ex : ∀ x : K, ‖x‖ ≤ 1 → ∃ o, ‖x - r o‖ < 1)
    (inj : ∀ o o', ‖r o - r o'‖ < 1 → o = o') (τ : Kˣ)
    (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖) {i j : ℕ} (hij : i ≤ j) :
    ∃ σ : (Blk n i → ρ) × (Blk n j → ρ) → (Blk n i → ρ) × (Blk n j → ρ), Function.Injective σ ∧
      ∀ x, ∃ δ : Blk n i → K, (∀ p, ‖δ p‖ ≤ 1) ∧
        (uni (fun p => r (x.1 p)) : GL (Fin n) K) * blockScalarDiagonal i τ * (uni (fun p => r (x.2 p)) * blockScalarDiagonal j τ) =
          uni (fun p => r ((σ x).2 p)) * blockScalarDiagonal j τ * (uni (fun p => r ((σ x).1 p)) * blockScalarDiagonal i τ) * uni δ := by
  choose f g hfg using fun x : (Blk n i → ρ) × (Blk n j → ρ) => exi r le1 ex τ hτ hs hij x.1 x.2
  refine ⟨fun x => (f x, g x), fun x y e => ?_, fun x => ?_⟩
  · have e1 : f x = f y := congrArg Prod.fst e
    have e2 : g x = g y := congrArg Prod.snd e
    have hy := hfg y
    rw [← e1, ← e2] at hy
    obtain ⟨u, w⟩ := inj2 r le1 inj τ hτ hij _ _ _ _ _ _ (hfg x) hy
    exact Prod.ext u w
  · obtain ⟨-, -, δ, hδ, hz⟩ := hfg x
    exact ⟨δ, hδ, asm hij τ _ _ _ _ _ hz⟩

end GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃
