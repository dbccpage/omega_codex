import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.GridConditions
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.MonomialCounts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open FiniteLengthSystem PP ValLat
variable {V Z K : Type} [Fintype V] [DecidableEq V] [Field Z] [Field K] {M : FiniteLengthSystem.{0} K} {ι : Z →+* K}
  {z : (V → Z) → M.Sub Unit} {m n : ℕ} {p δ γ : ℝ} {V₁ : Set V} {c : (V → Z) → V → Z}

def dA (m n : ℕ) (A : Finset V) (v : V) : ℕ := if v ∈ A then n else m
def gA (c : (V → Z) → V → Z) (A : Finset V) (y : V → ℕ) (v : V) : Z := y v + if v ∈ A then c (fun v => y v) v else 0
def GridPointSet (m n : ℕ) (c : (V → Z) → V → Z) (A : Finset V) : Set (V → Z) := Set.range fun e : ExponentBox₇ (dA m n A) => gA c A (bu _ e)

structure Hyp (ι : Z →+* K) (z : (V → Z) → M.Sub Unit) (m n : ℕ) (p δ γ : ℝ) : Prop where
  le : m ≤ n
  cast : ∀ i j : ℕ, i < j → j < n → (j : Z) ≠ i
  near : ∀ x, |lg (z x) - p| ≤ δ
  ov : OneVariableCondition ι z m (m + n) (m * (p - γ))
  pos : 0 ≤ δ + γ

theorem step (H : Hyp ι z m n p δ γ) (c0 : ∀ x, ∀ v ∉ V₁, c x v = 0) (c1 : ∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x')
    {A : Finset V} {v : V} (hv : v ∉ A) (h : v ∈ V₁ ∨ ∀ a ∈ insert v A, a ∉ V₁) :
    rel (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c A)) (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c (insert v A))) ≤ n ^ card V * (δ + γ) := by
  classical
  have dv : dA m n A v = m := if_neg hv
  have dl : ∀ v, m ≤ dA m n A v ∧ dA m n A v ≤ n := fun v => by have := H.le; unfold dA; split_ifs <;> omega
  let f : ExponentBox₇ (fun _ : V => m) → ExponentBox₇ (dA m n A) := fun e v => ⟨e v, (e v).2.trans_le (dl v).1⟩
  have e : bu (fun _ : V => m) = bu _ ∘ f := rfl
  rw [e, ← gridCondition_comap, ← gridCondition_comap]
  refine (rel_comap _ _ _).trans ?_
  have up := length_gridCondition_le (ι := ι) (z := z) (tri (u := bu (dA m n A)) (fun a b h => funext fun v => Fin.ext (congrFun h v))
    (fun e y l => ⟨fun v => ⟨y v, (l v).trans_lt (e v).2⟩, rfl⟩)
    (fun s v i l => H.cast _ _ l ((s v).2.trans_le (dl v).2)) V₁
    (fun s v => if v ∈ A then c (fun v => bu _ s v) v else 0) (fun s v l => by simp [c0 _ v l])
    fun s s' l => by rw [c1 _ (fun v => bu _ s' v) fun v k => by rw [l v k]]) (p := p + δ)
    fun x => by linarith [(abs_le.1 (H.near x)).2]
  have key : ∀ y₀ : V → ℕ, (∀ v', v' ≠ v → y₀ v' < dA m n A v') → ∃ y : ExponentBox₇ (Function.update (dA m n A) v 1),
      (∀ v', v' ≠ v → bu _ y v' = y₀ v') ∧ ∀ a ∈ insert v A, c (fun v => y₀ v) a = c (fun v => bu _ y v) a := fun y₀ l => by
    refine ⟨fun v' => ⟨Function.update y₀ v 0 v', by
      by_cases k : v' = v
      · subst k; simp
      · simpa [k] using l v' k⟩, fun v' k => Function.update_of_ne k _ _, fun a ha => ?_⟩
    rcases h with h | h
    · rw [c1 _ _ fun v' k => ?_]
      exact congrArg _ (Function.update_of_ne (fun e => k (by rw [e]; exact h)) 0 y₀).symm
    · rw [c0 _ _ (h a ha), c0 _ _ (h a ha)]
  obtain ⟨lo, cd⟩ := lines (ι := ι) (z := z) (dA m n A) v (by rw [dv]; exact H.ov) (fun y => gA c A (bu _ y))
    (fun y => (Finset.range m).image (fun i : ℕ => (i : Z)) ∪ (Finset.range n).image fun i : ℕ => (i : Z) + c (fun v => bu _ y v) v)
    (fun y => (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp)))) (X := GridPointSet m n c A ∪ GridPointSet m n c (insert v A)) (by
      rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · obtain ⟨y, a, b⟩ := key (bu _ e) fun v' _ => (e v').2
        refine ⟨y, _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ((e v).2.trans_eq dv))), ?_⟩
        funext v'
        by_cases k : v' = v
        · subst k; simp [gA, hv, bu]
        · rw [Function.update_of_ne k]
          simp only [gA, a v' k]
          split_ifs with l
          · rw [b v' (Finset.mem_insert_of_mem l)]
          · rfl
      · obtain ⟨y, a, b⟩ := key (bu _ e) fun v' k => (e v').2.trans_eq (by simp [dA, k])
        refine ⟨y, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2
          ((e v).2.trans_eq (by simp [dA])))), ?_⟩
        funext v'
        by_cases k : v' = v
        · subst k
          rw [Function.update_self, ← b _ (Finset.mem_insert_self _ _)]
          simp [gA, bu]
        · rw [Function.update_of_ne k]
          simp only [gA, a v' k, Finset.mem_insert, k, false_or]
          split_ifs with l
          · rw [b v' (Finset.mem_insert_of_mem l)]
          · rfl)
  have l₂ := subobject_length_mono₂ (le_inf (gridCondition_anti (ι := ι) (z := z) (u := bu (dA m n A))
    (Set.subset_union_left (s := GridPointSet m n c A) (t := GridPointSet m n c (insert v A)))) (gridCondition_anti Set.subset_union_right))
  have cl : card (ExponentBox₇ (dA m n A)) ≤ n ^ card V := by
    simp only [card_pi, card_fin]
    exact Finset.prod_le_pow_card _ _ _ fun v _ => (dl v).2
  have cl' := mul_le_mul_of_nonneg_right (show (card (ExponentBox₇ (dA m n A)) : ℝ) ≤ n ^ card V by exact_mod_cast cl) H.pos
  rw [dv] at cd
  rw [← mul_assoc, mul_comm _ (m : ℝ), ← Nat.cast_mul, ← cd] at lo
  change lg (PolynomialsWithValuesIn ι z _ (GridPointSet m n c A)) ≤ _ at up
  rw [rel, val_eq_length, val_eq_length]
  linarith

theorem chain (H : Hyp ι z m n p δ γ) (c0 : ∀ x, ∀ v ∉ V₁, c x v = 0) (c1 : ∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x')
    (A : Finset V) : rel (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c ∅)) (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c A)) ≤
      A.card * (n ^ card V * (δ + γ)) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
  rcases A.eq_empty_or_nonempty with rfl | ⟨v₀, h₀⟩
  · simp [rel_of_le]
  obtain ⟨v, hv, h⟩ : ∃ v ∈ A, v ∈ V₁ ∨ ∀ a ∈ A, a ∉ V₁ := by
    by_cases k : ∃ v ∈ A, v ∈ V₁
    · exact k.imp fun v a => ⟨a.1, .inl a.2⟩
    · exact ⟨v₀, h₀, .inr fun a l l' => k ⟨a, l, l'⟩⟩
  have s := step H c0 c1 (Finset.notMem_erase v A) (by rwa [Finset.insert_erase hv])
  rw [Finset.insert_erase hv] at s
  have := ih _ (Finset.erase_ssubset hv)
  rw [← Finset.card_erase_add_one hv]
  push_cast
  linarith [rel_triangle (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c ∅)) (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c (A.erase v)))
    (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m n c A))]

theorem simplex {T k : ℕ} (H : Hyp ι z m (T + 1) p δ γ) (c0 : ∀ x, ∀ v ∉ V₁, c x v = 0)
    (c1 : ∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x') (hk : m * (k + card V) ≤ T) :
    d1 (PolynomialsWithValuesIn ι z (fun (s : Mon V T) v => s.1 v) (Set.range fun s : Mon V T => ptM Z s))
      (PolynomialsWithValuesIn ι z (fun (s : Mon V T) v => s.1 v) (Set.range fun s : Mon V T => ptM Z s + c (ptM Z s))) ≤
    2 * (card (Mon V T) * (p + δ)) - 2 * (card (Mon V k) *
      (m ^ card V * (p - δ) - 2 * (card V * ((T + 1 : ℕ) ^ card V * (δ + γ))))) := by
  classical
  have lt : ∀ (s : Mon V T) v, s.1 v < T + 1 := fun s v => Nat.lt_succ_of_le ((Finsupp.le_degree v s.1).trans s.2)
  have up : ∀ c : (V → Z) → V → Z, (∀ x, ∀ v ∉ V₁, c x v = 0) → (∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x') →
      lg (PolynomialsWithValuesIn ι z (fun (s : Mon V T) v => s.1 v) (Set.range fun s : Mon V T => ptM Z s + c (ptM Z s))) ≤ card (Mon V T) * (p + δ) ∧
      rel (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m (T + 1) 0 ∅))
        (PolynomialsWithValuesIn ι z (bu fun _ => m) (Set.range fun s : Mon V T => ptM Z s + c (ptM Z s))) ≤
        card V * ((T + 1 : ℕ) ^ card V * (δ + γ)) := fun c c0 c1 => by
    constructor
    · exact length_gridCondition_le (tri (u := fun (s : Mon V T) v => s.1 v) (fun a b h => Subtype.ext (Finsupp.ext (congrFun h)))
        (fun e y l => ⟨⟨Finsupp.equivFunOnFinite.symm y, by
          refine le_trans ?_ e.2
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun v _ => l v⟩, rfl⟩)
        (fun s v i l => H.cast _ _ l (lt s v)) V₁ (fun s => c (ptM Z s)) (fun s => c0 _)
        fun s s' l => c1 _ _ fun v k => congrArg _ (l v k)) fun x => by linarith [(abs_le.1 (H.near x)).2]
    · refine (rel_anti_right _ (gridCondition_anti ?_)).trans (chain H c0 c1 Finset.univ)
      rintro _ ⟨s, rfl⟩
      refine ⟨fun v => ⟨s.1 v, (lt s v).trans_eq (by simp [dA])⟩, funext fun v => ?_⟩
      simp only [gA, Finset.mem_univ, if_true]
      rfl
  obtain ⟨u₁, r₁⟩ := up 0 (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨u₂, r₂⟩ := up c c0 c1
  simp only [Pi.zero_apply, add_zero] at u₁ r₁
  generalize (Set.range fun s : Mon V T => ptM Z s) = X at *
  generalize (Set.range fun s : Mon V T => ptM Z s + c (ptM Z s)) = X' at *
  have un : ∀ {I : Type} [Fintype I] (u : I → V → ℕ), PolynomialsWithValuesIn ι z u (X ∪ X') = PolynomialsWithValuesIn ι z u X ⊓ PolynomialsWithValuesIn ι z u X' := fun u =>
    le_antisymm (le_inf (gridCondition_anti Set.subset_union_left) (gridCondition_anti Set.subset_union_right))
      (le_gridCondition_iff.2 fun x hx => hx.elim (fun a => inf_le_left.trans (gridCondition_le u a)) fun a => inf_le_right.trans (gridCondition_le u a))
  have lo : card (ExponentBox₇ fun _ : V => m) * (p - δ) ≤ lg (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m (T + 1) 0 ∅)) :=
    le_length_gridCondition (bu fun _ : V => m) (fun e => gA 0 ∅ (bu _ e)) fun x => by linarith [(abs_le.1 (H.near x)).1]
  rw [card_fun, card_fin, Nat.cast_pow] at lo
  have r := rel_inf_right_le (PolynomialsWithValuesIn ι z (bu fun _ => m) (GridPointSet m (T + 1) 0 ∅)) (PolynomialsWithValuesIn ι z (bu fun _ => m) X) (PolynomialsWithValuesIn ι z (bu fun _ => m) X')
  rw [← un, rel, val_eq_length, val_eq_length] at r
  have r' := subobject_length_mono₂ (inf_le_right (a := PolynomialsWithValuesIn ι z (bu fun _ : V => m) (GridPointSet m (T + 1) 0 ∅)) (b := PolynomialsWithValuesIn ι z (bu fun _ => m) (X ∪ X')))
  have bl := blocks (ι := ι) (z := z) (I := Mon V T) (J := Mon V k) (u := fun s v => s.1 v) (u₀ := bu fun _ => m)
    (w := fun β v => m * β.1 v) (f := fun q => ⟨Finsupp.equivFunOnFinite.symm fun v => q.1 v + m * q.2.1 v, by
      have := q.2.2
      rw [Finsupp.degree_eq_sum] at this ⊢
      refine le_trans ?_ hk
      change ∑ v, ((q.1 v : ℕ) + m * q.2.1 v) ≤ _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, add_comm]
      refine add_le_add (Nat.mul_le_mul_left _ this) ?_
      simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ m fun v _ => (q.1 v).2.le⟩)
    (fun a b e => by
      have e' : ∀ v, (a.1 v : ℕ) + m * a.2.1 v = b.1 v + m * b.2.1 v := DFunLike.congr_fun (congrArg Subtype.val e)
      have h₁ : ∀ v, (a.1 v : ℕ) = b.1 v := fun v => by
        have := congrArg (· % m) (e' v)
        simpa [Nat.mod_eq_of_lt (a.1 v).2, Nat.mod_eq_of_lt (b.1 v).2] using this
      refine Prod.ext (funext fun v => Fin.ext (h₁ v)) (Subtype.ext (Finsupp.ext fun v => ?_))
      have := e' v
      rw [h₁] at this
      exact Nat.eq_of_mul_eq_mul_left (a.1 v).pos (Nat.add_left_cancel this)) (fun _ _ => rfl) (X ∪ X')
  have := mul_le_mul_of_nonneg_left (show m ^ card V * (p - δ) - 2 * (card V * ((T + 1 : ℕ) ^ card V * (δ + γ))) ≤
    lg (PolynomialsWithValuesIn ι z (bu fun _ => m) (X ∪ X')) by linarith) (Nat.cast_nonneg (card (Mon V k)))
  rw [un fun (s : Mon V T) v => s.1 v] at bl
  rw [d1, val_eq_length, val_eq_length]
  linarith [length_modular₂ (PolynomialsWithValuesIn ι z (fun (s : Mon V T) v => s.1 v) X) (PolynomialsWithValuesIn ι z (fun (s : Mon V T) v => s.1 v) X')]
end Ta
end HeightLimitLattices
