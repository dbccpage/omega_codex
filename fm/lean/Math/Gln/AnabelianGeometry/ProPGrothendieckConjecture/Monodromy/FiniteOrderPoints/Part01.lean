import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.DecomposableVector

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module Matrix Submodule
open ProPGrothendieck.MonodromyTensorLemmas.D (We IsAlternatingDecomposableInKer)
section
variable {k n : Type} [Field k] {r : ℕ}
theorem mem_iff_wedge_eq_zero {δ : (Fin r → n) → k} {w} : w ∈ DecomposableVectorSpace δ ↔ We δ w := ⟨fun m => span_induction (fun _ => id) (fun s => by simp) (fun a b _ _ u v s => by simpa [mul_add, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) (u s) (v s))
  (fun a b _ u s => by simpa [Finset.mul_sum, mul_left_comm a, mul_assoc] using congrArg (a * ·) (u s)) m, fun m => subset_span m⟩
theorem alternating_sum_cons (δ : (Fin (r + 1) → n) → k) (w : n → k) (i t) : ∑ j : Fin (r + 2), (-1) ^ j.1 * w (Fin.cons (α := fun _ => n) i t j) * δ (Fin.cons (α := fun _ => n) i t ∘ j.succAbove) = w i * δ t - ∑ j : Fin (r + 1), (-1) ^ j.1 * w (t j) * δ (Fin.cons i (t ∘ j.succAbove)) := by
  rw [Fin.sum_univ_succ]; simp [Fin.cons_comp_succ_succAbove, pow_succ, sub_eq_add_neg]; rfl
theorem fw_le_of_cons_mem {δ : (Fin (r + 1) → n) → k} {S : Submodule k (n → k)} (h : δ ≠ 0) (l : ∀ u, (fun i => δ (Fin.cons i u)) ∈ S) : DecomposableVectorSpace δ ≤ S := fun w m => by
  obtain ⟨t, o⟩ := Function.ne_iff.1 h
  rw [← S.smul_mem_iff o, show δ t • w = ∑ j : Fin (r + 1), ((-1) ^ j.1 * w (t j)) • fun i => δ (Fin.cons i (t ∘ j.succAbove)) from funext fun i => by simpa [mul_comm (δ t), sub_eq_zero] using (alternating_sum_cons δ w i t).symm.trans (mem_iff_wedge_eq_zero.1 m _)]
  exact sum_mem fun j _ => S.smul_mem _ (l _)
end
theorem decomposableVectorStatement_holds : DecomposableVectorStatement := by
  classical
  intro k I n _ _ _ r ω A δ al δ0 H
  have sl : ∀ ξ s j, (fun i => δ ξ (Function.update s j i)) ∈ DecomposableVectorSpace (δ ξ) := fun ξ s j => mem_iff_wedge_eq_zero.2 (((H ξ).2 s).2 j _ rfl).2
  obtain ⟨s₀⟩ : Nonempty (Fin (r + 1) → n) := by_contra fun o => δ0 (LinearMap.ext fun ξ => funext fun s => (o ⟨s⟩).elim)
  refine ⟨fun ξ o => ?_, fun Z hZ => ?_⟩
  · obtain ⟨t, o⟩ := Function.ne_iff.1 o
    refine (LinearEquiv.ofBijective (LinearMap.funLeft k k t ∘ₗ (DecomposableVectorSpace (δ ξ)).subtype) ⟨(injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (funext fun i => ?_), fun v => ⟨⟨_, sum_mem fun j (_ : j ∈ Finset.univ) => smul_mem _ (v j / δ ξ t) (sl ξ t j)⟩, funext fun i => ?_⟩⟩).finrank_eq.trans (finrank_fin_fun k)
    · simpa [show ∀ j, w.1 (t j) = 0 from congrFun e, show δ ξ t ≠ 0 from o] using (alternating_sum_cons (δ ξ) w.1 i t).symm.trans (mem_iff_wedge_eq_zero.1 w.2 _)
    refine (Finset.sum_apply (t i) .univ fun j => (v j / δ ξ t) • fun i => δ ξ (Function.update t j i)).trans ((Finset.sum_eq_single (s := .univ) (f := fun j => v j / δ ξ t * δ ξ (Function.update t j (t i))) i (fun j _ q => mul_eq_zero_of_right _ (self_eq_neg.1 ?_)) (by simp)).trans (show _ = v i by simp [div_mul_cancel₀ _ o]))
    simpa [q, Equiv.comp_swap_eq_update, q.symm, Function.update_comm q (t i) (t i) t] using ((H ξ).2 (Function.update t j (t i))).1 (.swap j i)
  let β : (I → k) →ₗ[k] (n → k) →ₗ[k] k := (dotProductBilin k k).comp (ω.vecMulLinear.comp A)
  have hβ : ∀ x w, A x ᵥ* ω ⬝ᵥ w = β x w := fun _ _ => rfl
  have an : ∀ x y, β x (A y) = -β y (A x) := fun x y => show A x ᵥ* ω ⬝ᵥ A y = -(A y ᵥ* ω ⬝ᵥ A x) by rw [← dotProduct_mulVec, ← vecMul_transpose, al, vecMul_neg, dotProduct_neg, dotProduct_comm]
  have a0 : ∀ x, β x (A x) = 0 := fun x => self_eq_neg.1 (an x x)
  have xF := fun x => mem_iff_wedge_eq_zero.2 (H x).1
  have c0 : ∀ x u, β x (fun i => δ x (Fin.cons i u)) = 0 := fun x u => by simpa using! (((H x).2 (Fin.cons (s₀ 0) u)).2 0 _ rfl).1
  have pe : ∀ x, δ x ≠ 0 → ∀ w ∈ DecomposableVectorSpace (δ x), β x w = 0 := fun x o => fw_le_of_cons_mem (S := LinearMap.ker (β x)) o (c0 x)
  have po : ∀ x y (s : Fin (r + 2) → n), ∑ j : Fin (r + 2), (-1) ^ j.1 * A x (s j) * δ y (s ∘ j.succAbove) + ∑ j : Fin (r + 2), (-1) ^ j.1 * A y (s j) * δ x (s ∘ j.succAbove) = 0 := fun x y s => by
    simpa [mul_add, add_mul, Finset.sum_add_distrib, (H x).1 s, (H y).1 s, add_comm] using (H (x + y)).1 s
  have key : ∀ x y t, β x (A y) * δ x t = ∑ j : Fin (r + 1), (-1) ^ j.1 * A x (t j) * β x fun i => δ y (Fin.cons i (t ∘ j.succAbove)) := fun x y t => by
    have := congrArg (β x) (show δ y t • A x - ∑ j : Fin (r + 1), ((-1) ^ j.1 * A x (t j)) • (fun i => δ y (Fin.cons i (t ∘ j.succAbove))) + (δ x t • A y - ∑ j : Fin (r + 1), ((-1) ^ j.1 * A y (t j)) • fun i => δ x (Fin.cons i (t ∘ j.succAbove))) = 0 from
      funext fun i => by simpa [alternating_sum_cons, mul_comm (δ _ t)] using po x y (Fin.cons i t))
    exact .symm (by simpa [a0, c0, neg_add_eq_zero, mul_comm (δ x t)] using this)
  have k2 : ∀ x y u, β x (A y) • (fun i => δ x (Fin.cons i u)) - β x (fun i => δ y (Fin.cons i u)) • A x ∈ DecomposableVectorSpace (δ y) := fun x y u => by
    cases r with
    | zero => exact (congrArg _ (funext fun i => by simp [key, mul_comm, Subsingleton.elim (_ ∘ _) u])).mp (zero_mem _)
    | succ r =>
      convert neg_mem (sum_mem fun j (_ : j ∈ Finset.univ) => smul_mem _ ((-1) ^ j.1 * A x (u j)) (sum_mem fun l (_ : l ∈ Finset.univ) => smul_mem _ ((A x ᵥ* ω) l) (sl y (Fin.cons l (Fin.cons l (u ∘ j.succAbove))) (.succ 0)))) using 1
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, key, alternating_sum_cons (fun u => β x fun i => δ y (Fin.cons i u)), ← Fin.cons_update, Fin.update_cons_zero, Pi.neg_apply, Finset.sum_apply, mul_comm (A x i), sub_sub_cancel_left]; rfl
  have T : ∀ x y, β x (A y) ≠ 0 → δ x ≠ 0 → DecomposableVectorSpace (δ x) ≤ DecomposableVectorSpace (δ y) ⊔ k ∙ A x := fun x y o q => fw_le_of_cons_mem q fun u => by
    rw [← smul_mem_iff _ o, ← sub_add_cancel (_ • _) _]; exact add_mem_sup (k2 x y u) (smul_mem _ _ (mem_span_singleton_self _))
  have un : ∀ {P Q : (I → k) → Prop}, (∀ a b, P (a + b) → P b → P a) → (∀ a b, Q (a + b) → Q a → Q b) → ∀ {a b}, ¬ P a → ¬ Q b → ∃ c, (c = a ∨ c = b ∨ c = a + b) ∧ ¬ P c ∧ ¬ Q c := fun u v a b s t => by
    by_contra! o; exact t (v a b (o _ (.inr (.inr rfl)) fun q => s (u a b q (by_contra fun w => t (o b (.inr (.inl rfl)) w)))) (o a (.inl rfl) s))
  simp only [hβ] at hZ ⊢
  clear_value β
  replace hZ : ∀ ξ, ξ ∈ Z ↔ ∃ η, β η (A ξ) ≠ 0 := fun ξ => hZ ▸ .rfl
  have nz : ∀ y ∈ Z, δ y ≠ 0 := fun y m q => by
    obtain ⟨a, s⟩ := (hZ y).1 m
    obtain ⟨b, t⟩ := DFunLike.ne_iff.1 δ0
    obtain ⟨c, -, u, v⟩ := un (P := (β · (A y) = 0)) (Q := (δ · = 0)) (fun a b u v => by simpa [v] using u) (fun a b u v => by simpa [v] using u) s t
    exact v (funext fun t => by simpa [q, u, show (fun _ : n => (0 : k)) = 0 from rfl] using key c y t)
  have sy : ∀ {x y}, β x (A y) ≠ 0 → β y (A x) ≠ 0 := fun {x y} o => an y x ▸ neg_ne_zero.2 o
  have cn : ∀ P : (I → k) → Prop, (∀ x y, β x (A y) ≠ 0 → P y → P x) → ∀ y ∈ Z, P y → ∀ x ∈ Z, P x := fun P h y m o x q => by
    obtain ⟨c, -, u, v⟩ := un (P := (β · (A y) = 0)) (Q := (β · (A x) = 0)) (fun a b u v => by simpa [v] using u) (fun a b u v => by simpa [v] using u) ((hZ y).1 m).choose_spec ((hZ x).1 q).choose_spec
    exact h _ _ (sy v) (h _ _ u o)
  have nz' : ∀ {x y}, β x (A y) ≠ 0 → δ y ≠ 0 := fun o => nz _ ((hZ _).2 ⟨_, o⟩)
  refine ⟨nz, ?_, fun ζ ⟨y, m⟩ h => ?_⟩
  swap
  · have q : ∀ x ∈ Z, A x ∈ DecomposableVectorSpace (δ ζ) := fun x o => mem_iff_wedge_eq_zero.2 fun s => by simpa [mem_iff_wedge_eq_zero.1 (h x o) s] using po x ζ s
    rintro _ ⟨x, rfl⟩
    exact by_contra fun o => o (q x (by_contra fun u => o (by simpa [Submodule.add_mem_iff_left _ (q y m)] using q (x + y) ((hZ _).2 (((hZ y).1 m).imp fun η v => by simpa [not_not.1 fun w => u ((hZ x).2 ⟨η, w⟩)] using v)))))
  by_cases bg : ∀ y ∈ Z, ∀ x, β x (A y) = 0 → A x ∈ DecomposableVectorSpace (δ y)
  · rcases Z.eq_empty_or_nonempty with e | ⟨y, m⟩
    · exact ⟨⊤, .inr (by simp [e])⟩
    have le : ∀ {x y}, β x (A y) ≠ 0 → DecomposableVectorSpace (δ x) ⊔ A.range ≤ DecomposableVectorSpace (δ y) ⊔ A.range := fun o => sup_le ((T _ _ o (nz' (sy o))).trans (sup_le_sup_left ((span_singleton_le_iff_mem ..).2 (LinearMap.mem_range_self A _)) _)) le_sup_right
    refine ⟨DecomposableVectorSpace (δ y) ⊔ A.range, .inr ⟨le_sup_right, fun x o w => ?_⟩⟩
    rw [← cn (fun x => DecomposableVectorSpace (δ x) ⊔ A.range = DecomposableVectorSpace (δ y) ⊔ A.range) (fun a b u v => ((le u).antisymm (le (sy u))).trans v) y m rfl x o]
    refine ⟨fun q => ⟨mem_sup_left q, pe x (nz x o) w q⟩, fun ⟨q, u⟩ => ?_⟩
    obtain ⟨f, f1, _, ⟨a, rfl⟩, rfl⟩ := mem_sup.1 q
    exact add_mem f1 (bg x o a (by simpa [pe x (nz x o) f f1, an x a] using show β x _ = 0 from u))
  push Not at bg
  obtain ⟨y, m, a, a1, a2⟩ := bg
  have sm : ∀ b, β b (A y) = 0 → ∀ w ∈ DecomposableVectorSpace (δ y), β b w = 0 := fun b b1 w o => by_contra fun q => by
    obtain ⟨c, e, u, v⟩ := un (P := (A · ∈ DecomposableVectorSpace (δ y))) (Q := (β · w = 0)) (fun a b u v => by simpa [Submodule.add_mem_iff_left _ v] using u) (fun a b u v => by simpa [v] using u) a2 q
    refine v (fw_le_of_cons_mem (S := LinearMap.ker (β c)) (nz y m) (fun t => by_contra fun z => u ?_) o)
    simpa [show β c (A y) = 0 by rcases e with rfl | rfl | rfl <;> simp [a1, b1], smul_mem_iff _ z] using k2 c y t
  obtain ⟨S, hS, e⟩ : ∃ S : Submodule k (n → k), (∀ v ∈ S, ∀ η, β η v = 0) ∧ DecomposableVectorSpace (δ y) = S ⊔ k ∙ A y := ⟨DecomposableVectorSpace (δ y) ⊓ LinearMap.ker β.flip, fun v o η => congr($(o.2) η), le_antisymm (fun w o => by
    obtain ⟨b, t⟩ := (hZ y).1 m
    rw [← sub_add_cancel w ((β b w / β b (A y)) • A y)]
    refine add_mem_sup ⟨sub_mem o (smul_mem _ _ (xF y)), LinearMap.ext fun η => ?_⟩ (smul_mem _ _ (mem_span_singleton_self _))
    have := sm (η - (β η (A y) / β b (A y)) • b) (by simp [t]) w o
    simp at this ⊢; linear_combination this) (sup_le inf_le_left ((span_singleton_le_iff_mem ..).2 (xF y)))⟩
  refine ⟨S, .inl ⟨hS, cn _ (fun x z u v => le_antisymm (fun w o => ?_) (sup_le (fun w o => ?_) ((span_singleton_le_iff_mem ..).2 (xF x)))) y m e⟩⟩
  all_goals have q := pe x (nz' (sy u))
  · obtain ⟨f, f1, _, g, rfl⟩ := mem_sup.1 ((v ▸ T x z u (nz' (sy u)) :).trans (sup_right_comm ..).le o)
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 g
    have : β x f = 0 := (sup_le (fun v o => hS v o x) ((span_singleton_le_iff_mem ..).2 (a0 x)) : _ ≤ LinearMap.ker (β x)) f1
    simpa [show c = 0 by simpa [this, u] using q _ o] using f1
  obtain ⟨f, f1, _, g, rfl⟩ := mem_sup.1 (T z x (sy u) (nz' u) (v.ge (mem_sup_left o)))
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 g
  simpa [show c = 0 by simpa [q f f1, u] using hS _ o x] using f1
end ProPGrothendieck.MonodromyTensorLemmas.S
