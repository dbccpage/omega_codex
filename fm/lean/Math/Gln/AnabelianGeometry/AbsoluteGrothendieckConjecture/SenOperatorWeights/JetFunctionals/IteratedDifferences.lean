import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.OpenSubgroupModule.JetA
open AbsoluteGrothendieck.SenOperatorTraceBound

theorem iteratedDifference_congr {F A : Type} [Group F] [AddCommGroup A] (N : Subgroup F) :
    ∀ (L : List F), (∀ v ∈ L, v ∈ N) → ∀ f g : F → A, (∀ z ∈ N, f z = g z) → dif L f = dif L g
  | [], _, _, _, hfg => hfg 1 N.one_mem
  | v :: L, hL, f, g, hfg => by
    refine iteratedDifference_congr N L (fun w hw => hL w (by simp [hw])) _ _ fun z hz => ?_
    show f (v * z) - f z = g (v * z) - g z
    rw [hfg _ (N.mul_mem (hL v (by simp)) hz), hfg z hz]

theorem iteratedDifference_zero₄ {F A : Type} [Group F] [AddCommGroup A] : ∀ L : List F, dif L (fun _ => (0 : A)) = 0
  | [] => rfl
  | v :: L => by
    show dif L (fun _ => (0 : A) - 0) = 0
    simp only [sub_self]
    exact iteratedDifference_zero₄ L

theorem iteratedDifference_twistedCocycle {F A B : Type} [Group F] [AddCommGroup A] (N : Subgroup F) (j : ℕ) (ord : ℕ → B → Prop)
    (nx : B → F → B) (k c : B → F → A) (hnx : ∀ m P, ord m P → ∀ v ∈ N, ord (m + 1) (nx P v))
    (hk : ∀ P, ∀ v ∈ N, ∀ z ∈ N, k P (v * z) - k P z = c P v + k (nx P v) z)
    (hk0 : ∀ m P, ord m P → j ≤ m → ∀ z, k P z = 0) (hc0 : ∀ m P, ord m P → j ≤ m → ∀ z, c P z = 0) :
    ∀ (L : List F), (∀ v ∈ L, v ∈ N) → ∀ m P (a : A), ord m P → j + 1 ≤ m + L.length →
      dif L (fun z => a + k P z) = if L = [] then a else 0
  | [], _, m, P, a, hP, hm => by
    show a + k P 1 = _
    rw [hk0 m P hP (by simp at hm; omega), add_zero, if_pos rfl]
  | v :: L, hL, m, P, a, hP, hm => by
    have hv := hL v (by simp)
    have hL' : ∀ w ∈ L, w ∈ N := fun w hw => hL w (by simp [hw])
    show dif L (fun z => a + k P (v * z) - (a + k P z)) = _
    rw [iteratedDifference_congr N L hL' _ (fun z => c P v + k (nx P v) z) fun z hz => by
      rw [add_sub_add_left_eq_sub, hk P v hv z hz],
      iteratedDifference_twistedCocycle N j ord nx k c hnx hk hk0 hc0 L hL' (m + 1) _ _ (hnx m P hP v hv)
        (by simp at hm; omega), if_neg (List.cons_ne_nil v L)]
    split_ifs with e
    · subst e
      exact hc0 m P hP (by simp at hm; omega) v
    · rfl

end AbsoluteGrothendieck.OpenSubgroupModule.JetA
