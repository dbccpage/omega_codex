import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination

namespace GaussianCohomology.Window
open Finset RamanujanBound.Koszul
variable {τ σ Γ C : Type} [LinearOrder τ] [LinearOrder σ] [AddCommGroup Γ] [AddCommGroup C]

def kos (x : τ → C →+ C) (c : Finset τ → C) (T : Finset τ) : C := ∑ i ∈ T, sign i T • x i (c (T.erase i))

theorem kos_congr (x : τ → C →+ C) {c b : Finset τ → C} {T} (h : ∀ i ∈ T, c (T.erase i) = b (T.erase i)) : kos x c T = kos x b T :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem map_kos {C' : Type} [AddCommGroup C'] {x : τ → C →+ C} {y : τ → C' →+ C'} (f : C →+ C') (h : ∀ i c, f (x i c) = y i (f c)) (c T) :
    f (kos x c T) = kos y (fun U => f (c U)) T := by simp [kos, h]

theorem kos_insert (x : τ → C →+ C) (c) {a : τ} {T} (h : a ∉ T) :
    sign a T • kos x c (insert a T) = x a (c T) - kos x (fun U => sign a U • c (insert a U)) T := by
  rw [kos, sum_insert h, smul_add, sign_insert _ h, erase_insert h, ite_eq_right (lt_irrefl a), smul_smul, RamanujanBound.Koszul.sign_mul_self, one_smul, sub_eq_add_neg, smul_sum, kos, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have n : a ≠ i := by rintro rfl; exact h hi
  rw [sign_insert _ h, sign_erase _ hi, erase_insert_of_ne n]
  obtain l | l := n.lt_or_gt <;> simp [l, l.not_gt, smul_comm (sign a T)]

def Strand (x : σ → C →+ C) (P : Finset σ → AddSubgroup C) : Prop := ∀ c : Finset σ → C, (∀ T, c T ∈ P T) → (∀ T, kos x c T = 0) → ∃ b : Finset σ → C, (∀ T, b T ∈ P T) ∧ ∀ T, kos x b T = c T

structure Cx (w : τ → Γ) (δ : Γ) where
  C : Type
  [group : AddCommGroup C]
  deg : Γ → AddSubgroup C
  d : C →+ C
  x : τ → C →+ C
  d_mem {γ c} : c ∈ deg γ → d c ∈ deg (γ + δ)
  x_mem (i) {γ c} : c ∈ deg γ → x i c ∈ deg (γ + w i)
  d_d (c) : d (d c) = 0
  d_x (i c) : d (x i c) = x i (d c)
  x_x (i j c) : x i (x j c) = x j (x i c)

namespace Cx
attribute [instance] group
variable {w : τ → Γ} {δ γ γ' : Γ} (K : Cx w δ) {W T : Finset τ} {a : τ} {l l' : List τ}

def D (ε : ℤ) (c : Finset τ → K.C) (T : Finset τ) : K.C := kos K.x c T + ε • K.d (c T)

def Coch (W : Finset τ) (γ : Γ) (c : Finset τ → K.C) : Prop := ∀ T ⊆ W, c T ∈ K.deg (γ + ∑ i ∈ T, (w i - δ))

def mono : List τ → K.C →+ K.C
  | [] => .id _
  | a :: l => (K.x a).comp (mono l)

def Kills (l : List τ) (W : Finset τ) (γ : Γ) : Prop := ∀ ε : ℤ, ε * ε = 1 → ∀ c, K.Coch W γ c → (∀ T ⊆ W, K.D (-ε) c T = 0) →
  ∃ b, K.Coch W (γ + (l.map w).sum - δ) b ∧ ∀ T ⊆ W, K.D ε b T = K.mono l (c T)

def join (a : τ) (c b : Finset τ → C) (T : Finset τ) : C := if a ∈ T then sign a (T.erase a) • b (T.erase a) else c T

variable {K}

omit [LinearOrder τ] in
theorem cast {c} (h : c ∈ K.deg γ) (e : γ = γ') : c ∈ K.deg γ' := e ▸ h

omit [LinearOrder τ] in
theorem mono_mem {c} (h : c ∈ K.deg γ) (l) : K.mono l c ∈ K.deg (γ + (l.map w).sum) := by
  induction l with
  | nil => exact cast h (by simp)
  | cons a l ih => exact cast (K.x_mem a ih) (by simp; abel)

omit [LinearOrder τ] in
theorem mono_append (c) : K.mono (l' ++ l) c = K.mono l' (K.mono l c) := by induction l' <;> simp [mono, *]

theorem D_x (ε c T) : K.D ε (fun U => K.x a (c U)) T = K.x a (K.D ε c T) := by simp [D, map_kos (K.x a) (K.x_x a), K.d_x]

theorem D_mono (ε c T) : K.D ε (fun U => K.mono l (c U)) T = K.mono l (K.D ε c T) := by induction l <;> simp [mono, D_x, *]

theorem D_sub (ε) (c b : Finset τ → K.C) (T) : K.D ε (fun U => c U - b U) T = K.D ε c T - K.D ε b T := by simp [D, kos, smul_sub]; abel

theorem D_insert (ε c) (h : a ∉ T) : sign a T • K.D ε c (insert a T) = K.x a (c T) - K.D (-ε) (fun U => sign a U • c (insert a U)) T := by
  simp [D, kos_insert _ _ h, smul_comm ε]; abel

theorem D_congr (ε) {c b} (h : a ∉ T) (e : ∀ U, a ∉ U → c U = b U) : K.D ε c T = K.D ε b T := by
  rw [D, e T h, kos_congr (b := b) _ fun i _ => e _ (by simp [h]), D]

theorem D_join (ε c b) (h : a ∉ T) : K.D ε (join a c b) T = K.D ε c T := D_congr ε h (by simp +contextual [join])

theorem D_join_insert (ε c b) (h : a ∉ T) : K.D ε (join a c b) (insert a T) = sign a T • (K.x a (c T) - K.D (-ε) b T) := by
  have := congrArg (sign a T • ·) (K.D_insert ε (join a c b) h)
  rw [D_congr (b := b) _ h (by simp +contextual [join, smul_smul, RamanujanBound.Koszul.sign_mul_self])] at this
  simpa only [smul_smul, RamanujanBound.Koszul.sign_mul_self, one_smul, show join a c b T = c T from ite_eq_right h] using this

theorem forall_insert {P : Finset τ → Prop} (n : a ∉ W) (h : ∀ T ⊆ W, a ∉ T → P T ∧ P (insert a T)) : ∀ T ⊆ insert a W, P T := fun T s => by
  have := h _ (subset_insert_iff.1 s) fun m => n (subset_insert_iff.1 s m)
  by_cases m : a ∈ T
  exacts [insert_erase m ▸ this.2, erase_eq_of_notMem m ▸ this.1]

theorem Coch.join {c b} (n : a ∉ W) (hc : K.Coch W γ c) (hb : K.Coch W γ' b) (e : γ' = γ + w a - δ) : K.Coch (insert a W) γ (join a c b) :=
  forall_insert n fun T s m => ⟨by simpa only [Cx.join, ite_eq_right m] using hc T s, by
    rw [Cx.join, ite_eq_left (mem_insert_self ..), erase_insert m, sum_insert m]; exact zsmul_mem (cast (hb T s) (by rw [e]; abel)) _⟩

theorem Kills.up (n : a ∉ W) (h : K.Kills l W γ) (h' : K.Kills l' W (γ + (l.map w).sum + w a - δ)) : K.Kills (l' ++ l) (insert a W) γ := by
  intro ε hε c hc z
  have sub {T} (s : T ⊆ W) := s.trans (subset_insert a W)
  obtain ⟨b, hb, e⟩ := h ε hε c (fun T s => hc T (sub s)) fun T s => z T (sub s)
  obtain ⟨b', hb', e'⟩ := h' (-ε) (by simpa) (fun U => K.x a (b U) - K.mono l (sign a U • c (insert a U)))
    (fun T s => sub_mem (cast (K.x_mem a (hb T s)) (by abel))
      (cast (mono_mem (zsmul_mem (hc _ (insert_subset_insert a s)) _) l) (by rw [sum_insert (mt (@s a) n)]; abel))) fun T s => by
      have := K.D_insert (-ε) c (mt (@s a) n)
      rw [z _ (insert_subset_insert a s), smul_zero, eq_comm, sub_eq_zero] at this
      rw [D_sub, D_x, D_mono, ← this, neg_neg, e T s, sub_eq_zero]
      clear h h' hb e
      induction l <;> simp [mono, K.x_x a, *]
  refine ⟨join a (fun U => K.mono l' (b U)) b', .join n (fun T s => cast (mono_mem (hb T s) l') (by simp; abel)) hb' (by simp; abel), forall_insert n fun T s m => ?_⟩
  have q (c) : K.mono l' (K.x a c) = K.x a (K.mono l' c) := by clear h' hb' e'; induction l' <;> simp [mono, K.x_x a, *]
  simp [D_join _ _ _ m, D_join_insert _ _ _ m, D_mono, e T s, e' T s, mono_append, q, smul_smul, RamanujanBound.Koszul.sign_mul_self]

theorem Kills.down (n : a ∉ W) (h : K.Kills (a :: l) W γ) (h' : K.Kills [] (insert a W) (γ + (l.map w).sum)) : K.Kills l W γ := by
  intro ε hε c hc z
  obtain ⟨b, hb, e⟩ := h ε hε c hc z
  obtain ⟨b', hb', e'⟩ := h' ε hε (join a (fun U => K.mono l (c U)) b) (.join n (fun T s => cast (mono_mem (hc T s) l) (by abel)) hb (by simp; abel)) <|
    forall_insert n fun T s m => by simp [D_join _ _ _ m, D_join_insert _ _ _ m, D_mono, z T s, e T s, mono]
  have sub {T} (s : T ⊆ W) := s.trans (subset_insert a W)
  exact ⟨b', fun T s => by simpa using hb' T (sub s), fun T s => (e' T (sub s)).trans (ite_eq_right (mt (@s a) n))⟩

theorem kills_empty (h : ∀ c ∈ K.deg γ, K.d c = 0 → ∃ b ∈ K.deg (γ + (l.map w).sum - δ), K.d b = K.mono l c) : K.Kills l ∅ γ := fun ε hε c hc z => by
  obtain ⟨b, hb, e⟩ := h (c ∅) (by simpa using hc ∅) (by simpa [D, kos, smul_smul, hε] using congrArg (ε • ·) (z ∅ le_rfl))
  exact ⟨fun _ => ε • b, by simpa [Coch] using zsmul_mem hb ε, by simp [D, kos, smul_smul, hε, e]⟩

theorem Kills.exact (h : K.Kills [] ∅ γ) {c} (hc : c ∈ K.deg γ) (z : K.d c = 0) : ∃ b ∈ K.deg (γ - δ), K.d b = c := by
  obtain ⟨b, hb, e⟩ := h 1 rfl (fun _ => c) (by simpa [Coch]) (by simpa [D, kos])
  exact ⟨b ∅, by simpa using hb ∅, by simpa [D, kos, mono] using e ∅⟩

theorem kills_of_strand [Fintype σ] (ι : σ ↪o τ) (h : ∀ p ≤ Fintype.card σ, Strand (fun i => K.x (ι i)) fun T => K.deg (γ - p • δ + ∑ i ∈ T, w (ι i))) :
    K.Kills [] (univ.map ι.toEmbedding) γ := by
  intro ε _ c hc z
  let x (i) := K.x (ι i)
  have tr (c T) : kos K.x c (T.map ι.toEmbedding) = kos x (fun U => c (U.map ι.toEmbedding)) T := by simp [kos, sign, x]
  have sub (T : Finset σ) : T.map ι.toEmbedding ⊆ univ.map ι.toEmbedding := by simp
  have key (p) (hp : p ≤ Fintype.card σ + 1) : ∃ b : Finset σ → K.C, (∀ T, b T ∈ K.deg (γ - δ + ∑ i ∈ T, (w (ι i) - δ))) ∧ (∀ T, #T + 1 < p → b T = 0) ∧
      ∀ T, p ≤ #T → kos x b T + ε • K.d (b T) = c (T.map ι.toEmbedding) := by
    induction hp using Nat.decreasingInduction with
    | self => exact ⟨0, by simp, by simp, fun T h => by have := card_le_univ T; omega⟩
    | of_succ p hp ih =>
      obtain ⟨b, hb, o, e⟩ := ih
      obtain ⟨b', hb', e'⟩ := h p (by omega) (fun T => if #T = p then c (T.map ι.toEmbedding) - ε • K.d (b T) else 0)
        (fun T => by
          split_ifs with q
          exacts [sub_mem (cast (hc _ (sub T)) (by simp [q]; abel)) (zsmul_mem (cast (K.d_mem (hb T)) (by simp [q]; abel)) _), zero_mem _]) fun T => by
          by_cases q : #T = p + 1
          · rw [kos_congr (b := fun T => c (T.map ι.toEmbedding) - ε • K.d (b T)) _ (by simp +contextual [q]), ← z _ (sub T), D, tr, ← e T q.ge]
            simp [kos, K.d_d, K.d_x, x, smul_sub, smul_sum, smul_comm ε, sub_eq_add_neg, sum_add_distrib]
          · rw [kos_congr (b := 0) _ fun i hi => ite_eq_right (by have := card_erase_add_one hi; omega)]; simp [kos]
      refine ⟨fun T => if #T + 1 = p then b' T else b T, fun T => ?_, fun T q => by simp [q.ne, o T (by omega)], fun T q => ?_⟩
      · dsimp only; split_ifs with q
        exacts [cast (hb' T) (by simp [← q, add_smul]; abel), hb T]
      obtain q | q := q.eq_or_lt
      · rw [kos_congr (b := b') _ fun i hi => ite_eq_left (by rw [card_erase_add_one hi, q]), e']; simp [q]
      · rw [kos_congr (b := b) _ fun i hi => ite_eq_right (by rw [card_erase_add_one hi]; omega), ← e T q]; simp [show #T + 1 ≠ p by omega]
  obtain ⟨b, hb, -, e⟩ := key 0 (by simp)
  refine ⟨fun T => b (T.preimage ι.toEmbedding ι.toEmbedding.injective.injOn), fun T s => ?_, fun T s => ?_⟩ <;> obtain ⟨T, -, rfl⟩ := subset_map_iff.1 s
  · simp only [preimage_map]; simpa using hb T
  · simp only [D, tr, preimage_map]; exact e T (by simp)

theorem eventually_exact [Fintype τ] (F : Filter (Cx w δ)) (P : Set Γ) (hw : ∀ γ ∈ P, ∀ i, γ + w i ∈ P) (hδ : ∀ γ ∈ P, γ - δ ∈ P)
    (h : ∀ W : Finset τ, (∃ U ⊆ W, ∀ γ, ∀ᶠ K in F, K.Kills [] U γ) ∨ ∀ γ ∈ P, ∃ l : List τ, (∀ a ∈ l, a ∉ W) ∧ ∀ᶠ K in F, K.Kills l ∅ γ) (W : Finset τ) :
    ∀ γ ∈ P, ∀ᶠ K in F, K.Kills [] W γ := by
  have hl {γ} (hγ : γ ∈ P) (l : List τ) : γ + (l.map w).sum ∈ P := by
    induction l with
    | nil => simpa
    | cons a l ih => convert hw _ ih a using 1; simp; abel
  have up (Q : τ → Prop) {U W : Finset τ} (s : U ⊆ W) (h : ∀ γ ∈ P, ∃ l : List τ, (∀ a ∈ l, Q a) ∧ ∀ᶠ K in F, K.Kills l U γ) :
      ∀ γ ∈ P, ∃ l : List τ, (∀ a ∈ l, Q a) ∧ ∀ᶠ K in F, K.Kills l W γ := by
    rw [← union_eq_left.2 s]; clear s
    induction W using Finset.induction with
    | empty => simpa using h
    | insert a W _ ih =>
      rw [insert_union]
      by_cases n : a ∈ W ∪ U
      · rwa [insert_eq_of_mem n]
      intro γ hγ
      obtain ⟨l, q, e⟩ := ih γ hγ
      obtain ⟨l', q', e'⟩ := ih _ (hδ _ (hw _ (hl hγ l) a))
      exact ⟨l' ++ l, List.forall_mem_append.2 ⟨q', q⟩, (e.and e').mono fun K e => e.1.up n e.2⟩
  induction W using WellFoundedGT.induction with | _ W ih
  intro γ hγ
  obtain ⟨U, s, h⟩ | h := h W
  · obtain ⟨l, q, e⟩ := up (fun _ => False) s (fun γ _ => ⟨[], by simp, h γ⟩) γ hγ
    rwa [List.eq_nil_iff_forall_not_mem.2 q] at e
  obtain ⟨l, q, e⟩ := up (· ∉ W) (empty_subset W) h γ hγ
  induction l with
  | nil => exact e
  | cons a l r =>
    rw [List.forall_mem_cons] at q
    exact r q.2 ((e.and (ih _ (ssubset_insert q.1) _ (hl hγ l))).mono fun K e => e.1.down q.1 e.2)

end Cx
end GaussianCohomology.Window
