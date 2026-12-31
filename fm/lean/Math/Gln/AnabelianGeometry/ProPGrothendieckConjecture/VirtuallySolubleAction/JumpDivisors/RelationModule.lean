import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix
open scoped Classical
variable {R J C : Type} [CommRing R] {ξ η : J → R}
theorem rq_of_signed_reindex (h : IsRegularInEveryOrder ξ) {σ : J → J} (i : Function.Injective σ) (e : ∀ j, η j = ξ (σ j) ∨ η j = -ξ (σ j)) : IsRegularInEveryOrder η := fun T j n a m => by
  have : Ideal.span (η '' T) = Ideal.span (ξ '' (σ '' T)) := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨k, o, rfl⟩
      have := Ideal.subset_span (s := ξ '' (σ '' T)) ⟨_, ⟨k, o, rfl⟩, rfl⟩
      rcases e k with e | e <;> simpa [e] using this
    · rintro _ ⟨_, ⟨k, o, rfl⟩, rfl⟩
      have := Ideal.subset_span (s := η '' T) ⟨k, o, rfl⟩
      rcases e k with e | e <;> simpa [e] using this
  rw [this] at m ⊢
  refine h _ (σ j) (by rwa [i.mem_set_image]) a ?_
  rcases e j with e | e <;> simpa [e] using m
variable [Fintype J]
theorem koszul_exact_degree_three (h : IsRegularInEveryOrder η) (n : 4 ≤ Fintype.card J) (t : J → J → J → R) (a0 : ∀ o j, t o j j = 0) (a1 : ∀ o j k, t o j k = -t o k j) (a2 : ∀ o i j k, η i * t o j k + η j * t o k i + η k * t o i j = η o * t i j k) :
    ∃ s : J → J → R, ∀ i j k, s i i = 0 ∧ s i j = -s j i ∧ t i j k = η i * s j k + η j * s k i + η k * s i j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := J) (by simpa using n)
  have h1 := h {f 0, f 1, f 2} (f 3) (by simp) (t (f 0) (f 1) (f 2))
  have h2 := h {f 0, f 1} (f 2) (by simp)
  have h3 := fun x y => koszul_exists_eq_mul_of_mul_eq_mul h (a := f 0) (b := f 1) (by simp) (x := x) (y := y)
  generalize f 0 = o, f 1 = a, f 2 = b, f 3 = c at h1 h2 h3
  rw [Set.image_insert_eq, Set.image_pair, Ideal.mem_span_insert, Ideal.mem_span_insert] at h1
  simp only [Set.image_pair, Ideal.mem_span_pair] at h1 h2
  obtain ⟨r, _, ⟨u, v, rfl⟩, e⟩ := h1 ⟨t a b c, _, ⟨-t o b c, -t o c a, rfl⟩, by linear_combination a2 o a b c⟩
  choose ρ w hw using fun j => h2 (t o a j - v * η j) ⟨r * η j - t a b j, t o b j + u * η j, by linear_combination a2 o a b j - η b * a1 o j a - η j * e⟩
  choose s hs using fun i j => h3 (t o i j - (η i * w j - η j * w i)) (t a i j + η i * ρ j - η j * ρ i) (by linear_combination a2 o a i j - η i * a1 o j a - η i * hw j + η j * hw i)
  exact ⟨s, fun i j k => ⟨koszul_eq_zero_of_mul_eq_zero h o (by linear_combination a0 o i - hs i i), sub_eq_zero.1 (koszul_eq_zero_of_mul_eq_zero h o (by linear_combination a1 o i j - hs i j - hs j i)),
    sub_eq_zero.1 (koszul_eq_zero_of_mul_eq_zero h o (by linear_combination -a2 o i j k + η i * hs j k + η j * hs k i + η k * hs i j))⟩⟩
variable (η ξ) in
def isSaturatedRelationSubmodule (W : Submodule R (J → R)) : Prop := (∀ w ∈ W, η ⬝ᵥ w = 0) ∧ ξ ∈ W ∧ ∀ (a : R) w, a ≠ 0 → η ⬝ᵥ w = 0 → a • w ∈ W → w ∈ W
variable (η) in
def koszulRelation (i j : J) : J → R := Pi.single j (η i) - Pi.single i (η j)
theorem dotProduct_koszulRelation (i j) : η ⬝ᵥ koszulRelation η i j = 0 := by simp [koszulRelation, mul_comm]
variable [IsDomain R] {W W' : Submodule R (J → R)}
theorem mem_sup_of_dvd_minors (h : IsRegularInEveryOrder ξ) (n : 3 ≤ Fintype.card J) (s : isSaturatedRelationSubmodule ξ η W) (s' : isSaturatedRelationSubmodule ξ η W') {f : R} (f0 : f ≠ 0) {z w w'} (m : w ∈ W) (m' : w' ∈ W') (e : w + w' = f • z) (d : ∀ i j, f ∣ ξ i * w j - ξ j * w i) : z ∈ W ⊔ W' := by
  obtain ⟨k1, k2⟩ := (koszulExactAtEnds_holds R J ξ h).2 n
  choose q hq using d
  obtain ⟨u, hu⟩ := k2 q fun i j k => ⟨mul_left_cancel₀ f0 (by linear_combination -hq i i), mul_left_cancel₀ f0 (by linear_combination -hq i j - hq j i),
    mul_left_cancel₀ f0 (by linear_combination -ξ i * hq j k - ξ j * hq k i - ξ k * hq i j)⟩
  obtain ⟨a, ha⟩ := k1 (w - f • u) fun i j => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hq i j + f * hu i j
  have k : ∀ {W}, isSaturatedRelationSubmodule ξ η W → ∀ y, f • y ∈ W → y ∈ W := fun s y m => s.2.2 f y f0 (by simpa [f0] using s.1 _ m) m
  refine Submodule.mem_sup.2 ⟨u, k s u ?_, z - u, k s' _ ?_, add_sub_cancel u z⟩
  · convert sub_mem m (W.smul_mem a s.2.1) using 1
    rw [← ha, sub_sub_cancel]
  · convert add_mem m' (W'.smul_mem a s'.2.1) using 1
    rw [← ha, smul_sub, ← e]
    ring
omit [Fintype J] in
theorem exists_map_ne_zero_of_prime_cancel [UniqueFactorizationMonoid R] [Field C] (e : R →+* C) {P : R → Prop} (st : ∀ f, Prime f → e f = 0 → ∀ c, P (f * c) → P c) {d : R} (n : d ≠ 0) (h : P d) : ∃ d, e d ≠ 0 ∧ P d := by
  suffices ∀ c, e c ≠ 0 → P (d * c) → ∃ d, e d ≠ 0 ∧ P d from this 1 (by simp) (by simpa)
  clear h
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n rfl).elim
  | h₂ x u => exact fun c o h => ⟨_, by rw [map_mul]; exact mul_ne_zero (u.map e).ne_zero o, h⟩
  | h₃ a f n' q i =>
    intro c o h
    by_cases z : e f = 0
    · exact i n' c o (st f q z _ (by rwa [← mul_assoc]))
    · exact i n' (f * c) (by rw [map_mul]; exact mul_ne_zero z o) (by rwa [← mul_assoc, mul_comm a])
variable [Field C] [CharZero C] (e : R →+* C) (h : IsRegularInEveryOrder η) (z : ∀ i, e (η i) = 0)
include h z
theorem mem_of_dotProduct_eq_zero_of_koszulRelation_mem (s : isSaturatedRelationSubmodule ξ η W) (A : Matrix J J R) {a : R} (m : ∀ i j, A *ᵥ koszulRelation η i j ∈ W) (c : η ᵥ* A = a • η) (n : e a ≠ 0) (w) (o : η ⬝ᵥ w = 0) : w ∈ W := by
  have k := (koszulExactAtEnds_holds R J η h).1
  have d : e A.det ≠ 0 := by
    rw [RingHom.map_det, show e.mapMatrix A = diagonal fun _ => e a from ext fun l j => ?_]
    · simp [n]
    obtain ⟨q, -, b⟩ := k (fun l => A l j - diagonal (fun _ => a) l j) (by
      have := congrFun c j
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (this.trans (by simp [diagonal_apply, mul_comm])))
    have := congrArg e (congrFun b l)
    simpa [mulVec, dotProduct, z, sub_eq_zero, diagonal_apply, apply_ite e] using this
  have y : A *ᵥ A.adjugate *ᵥ w = A.det • w := by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  obtain ⟨q, q1, q2⟩ := k (A.adjugate *ᵥ w) (mul_left_cancel₀ (fun o => n (by rw [o, map_zero]) : a ≠ 0) (by
    change a * η ⬝ᵥ _ = _
    rw [← smul_eq_mul, ← smul_dotProduct, ← c, ← dotProduct_mulVec, y, dotProduct_smul, o, smul_zero, mul_zero]))
  refine s.2.2 (2 * A.det) w (fun o => d (by simpa [map_ofNat] using congrArg e o)) o ?_
  rw [mul_smul, ← y, ← mulVec_smul, show (2 : R) • A.adjugate *ᵥ w = ∑ i, ∑ j, q j i • koszulRelation η i j from funext fun l => ?_]
  · simp only [mulVec_sum, mulVec_smul]
    exact sum_mem fun i _ => sum_mem fun j _ => W.smul_mem _ (m i j)
  simp only [q2, koszulRelation, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [two_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => (congrArg (· * η j) (q1 l j).2).trans (neg_mul ..))
theorem relationModule_le_or_le_of_mem_sup (n : 4 ≤ Fintype.card J) (s : isSaturatedRelationSubmodule ξ η W) (s' : isSaturatedRelationSubmodule ξ η W') {l} (x0 : ξ l ≠ 0) (i : ∀ w ∈ W, w ∈ W' → ∃ a : R, w = a • ξ) {d : R} (d0 : e d ≠ 0) (m : ∀ i j, d • koszulRelation η i j ∈ W ⊔ W') :
    (∀ w, η ⬝ᵥ w = 0 → w ∈ W) ∨ ∀ w, η ⬝ᵥ w = 0 → w ∈ W' := by
  obtain ⟨k1, k2⟩ := (koszulExactAtEnds_holds R J η h).2 (by omega)
  choose u u1 u' u2 u3 using fun i j => Submodule.mem_sup.1 (m i j)
  have w1 : ∀ i j, u i j - u j i ∈ W := fun i j => sub_mem (u1 i j) (u1 j i)
  have w2 : ∀ i j, (2 * d) • koszulRelation η i j - (u i j - u j i) ∈ W' := fun i j => by
    convert sub_mem (u2 i j) (u2 j i) using 1
    rw [eq_sub_of_add_eq' (u3 i j), eq_sub_of_add_eq' (u3 j i), koszulRelation, koszulRelation]
    module
  choose t ht using fun a b c => i (η a • (u b c - u c b) + η b • (u c a - u a c) + η c • (u a b - u b a)) (add_mem (add_mem (W.smul_mem _ (w1 b c)) (W.smul_mem _ (w1 c a))) (W.smul_mem _ (w1 a b))) (by
    convert neg_mem (add_mem (add_mem (W'.smul_mem (η a) (w2 b c)) (W'.smul_mem (η b) (w2 c a))) (W'.smul_mem (η c) (w2 a b))) using 1
    ext k
    simp only [koszulRelation, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring)
  replace ht := fun a b c k => congrFun (ht a b c) k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at ht
  obtain ⟨r, hr⟩ := koszul_exact_degree_three h n t (fun o j => mul_right_cancel₀ x0 (by linear_combination -ht o j j l)) (fun o j k => mul_right_cancel₀ x0 (by linear_combination -ht o j k l - ht o k j l))
    fun o i j k => mul_right_cancel₀ x0 (by linear_combination -η i * ht o j k l - η j * ht o k i l - η k * ht o i j l + η o * ht i j k l)
  choose A hA using fun l => k2 (of fun i j => u i j l - u j i l - r i j * ξ l) fun i j k => by
    simp only [of_apply]
    exact ⟨by rw [(hr i j k).1]; ring, by rw [(hr i j k).2.1]; ring, by linear_combination ht i j k l + ξ l * (hr i j k).2.2⟩
  have y : ∀ i j, of A *ᵥ koszulRelation η i j = u i j - u j i - r i j • ξ := fun i j => funext fun l => by simpa [koszulRelation, mulVec_sub, mul_comm] using (hA l i j).symm
  have y1 : ∀ i j, of A *ᵥ koszulRelation η i j ∈ W := fun i j => y i j ▸ sub_mem (w1 i j) (W.smul_mem _ s.2.1)
  obtain ⟨a, c⟩ := k1 (η ᵥ* of A) fun i j => by simpa [dotProduct_mulVec, koszulRelation, sub_eq_zero, mul_comm] using s.1 _ (y1 i j)
  refine (em (e a = 0)).symm.imp (mem_of_dotProduct_eq_zero_of_koszulRelation_mem e h z s _ y1 c) fun o => mem_of_dotProduct_eq_zero_of_koszulRelation_mem e h z s' ((2 * d) • 1 - of A) (a := 2 * d - a) (fun i j => ?_) (by rw [vecMul_sub, vecMul_smul, vecMul_one, c, sub_smul]) (by simpa [o, map_ofNat] using d0)
  rw [sub_mulVec, smul_mulVec, one_mulVec, y, ← sub_add]
  exact add_mem (w2 i j) (W'.smul_mem _ s'.2.1)
end ProPGrothendieck.VirtuallySolubleAction
