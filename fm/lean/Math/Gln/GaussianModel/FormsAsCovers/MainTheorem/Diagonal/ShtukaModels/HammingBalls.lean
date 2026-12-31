import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.NearlyVanishing
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open FormsAsCovers.Blur.Dense (Thin thin_single)
open scoped Pointwise Classical

section
variable {R R' ι : Type} [Ring R] [Ring R'] {X Y E E' : ι → R} {l : List ι} {r : ℕ} {P : Subring R} {A B : Set R} {a b : R}

def ball (X Y : ι → R) : List ι → ℕ → Set R
  | [], _ => 1
  | i :: l, 0 => {Y i} * ball X Y l 0
  | i :: l, r + 1 => {Y i} * ball X Y l (r + 1) ∪ {X i} * ball X Y l r

def deep (E : ι → R) : List ι → ℕ → Finset R
  | _, 0 => {1}
  | [], _ + 1 => ∅
  | i :: l, r + 1 => (deep E l r).image (E i * ·) ∪ deep E l (r + 1)

theorem ball_mono : ∀ l r, ball X Y l r ⊆ ball X Y l (r + 1)
  | [], _ => le_rfl
  | _ :: l, 0 => (mul_subset_mul_left (ball_mono l 0)).trans subset_union_left
  | _ :: l, _ + 1 => union_subset_union (mul_subset_mul_left (ball_mono l _)) (mul_subset_mul_left (ball_mono l _))

theorem mul_mem_ball (i) (m : a ∈ ball X Y l r) : Y i * a ∈ ball X Y (i :: l) r := by cases r; exacts [mul_mem_mul rfl m, .inl (mul_mem_mul rfl m)]

theorem ball_induction {p : List ι → ℕ → R → Prop} (one : ∀ r, p [] r 1) (y : ∀ i l r a, p l r a → p (i :: l) r (Y i * a))
    (x : ∀ i l r a, p l r a → p (i :: l) (r + 1) (X i * a)) : ∀ l r, ∀ a ∈ ball X Y l r, p l r a
  | [], r, _, e => e ▸ one r
  | _ :: l, 0, _, ⟨_, rfl, a, m, rfl⟩ | _ :: l, _ + 1, _, .inl ⟨_, rfl, a, m, rfl⟩ => y _ _ _ _ (ball_induction one y x l _ a m)
  | _ :: l, _ + 1, _, .inr ⟨_, rfl, a, m, rfl⟩ => x _ _ _ _ (ball_induction one y x l _ a m)

theorem deep_induction {p : List ι → ℕ → R → Prop} (one : ∀ l, p l 0 1) (mul : ∀ i l r, ∀ a ∈ deep E l r, p l r a → p (i :: l) (r + 1) (E i * a))
    (skip : ∀ i l r a, p l r a → p (i :: l) r a) : ∀ l r, ∀ a ∈ deep E l r, p l r a
  | _, 0 => by simpa [deep] using one _
  | [], _ + 1 => by simp [deep]
  | i :: l, r + 1 => Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun a m => mul i l r a m (deep_induction one mul skip l r a m),
      fun a m => skip i l _ a (deep_induction one mul skip l _ a m)⟩

theorem card_deep (E : ι → R) : ∀ l r, (deep E l r).card ≤ 2 ^ l.length
  | _, 0 => by simpa [deep] using Nat.one_le_two_pow
  | [], _ + 1 => by simp [deep]
  | i :: l, r + 1 => by grw [deep, Finset.card_union_le, Finset.card_image_le, card_deep E l, card_deep E l, List.length_cons]; omega

theorem deep_mem (S : Submonoid R) (m : a ∈ deep E l r) : (∀ i ∈ l, E i ∈ S) → a ∈ S :=
  deep_induction (p := fun l _ a => (∀ i ∈ l, E i ∈ S) → a ∈ S) (by simp) (fun i _ _ _ _ h k => mul_mem (k i (by simp)) (by grind)) (by grind) l r a m

theorem deep_map (φ : R →+* R') (E : ι → R) : ∀ l r, deep (φ <| E ·) l r = (deep E l r).image φ
  | _, 0 => by simp [deep]
  | [], _ + 1 => by simp [deep]
  | i :: l, r + 1 => by simp [deep, deep_map φ E l, Finset.image_union, Finset.image_image, Function.comp_def]

def multiples (P : Subring R) (A : Set R) : AddSubgroup R := .closure (A * P)

theorem mul_mem_multiples (m : a ∈ A) (k : b ∈ P) : a * b ∈ multiples P A := AddSubgroup.subset_closure (mul_mem_mul m k)

theorem multiples_mono (l : A ⊆ B) : multiples P A ≤ multiples P B := AddSubgroup.closure_mono (mul_subset_mul_right l)

theorem left_multiples (h : ∀ x ∈ A, ∃ y ∈ B, ∃ z ∈ P, a * x = y * z) (m : b ∈ multiples P A) : a * b ∈ multiples P B :=
  (AddSubgroup.closure_le ((multiples P B).comap (.mulLeft a))).2 (mul_subset_iff.2 fun x i w j => let ⟨y, k, z, n, e⟩ := h x i
    show a * (x * w) ∈ multiples P B by rw [← mul_assoc, e, mul_assoc]; exact mul_mem_multiples k (mul_mem n j)) m

theorem right_multiples (b) (m : a ∈ multiples ⊤ A) : a * b ∈ multiples ⊤ A := (AddSubgroup.closure_le ((multiples ⊤ A).comap (.mulRight b))).2
  (mul_subset_iff.2 fun x i y _ => show x * y * b ∈ multiples ⊤ A from mul_assoc x y b ▸ mul_mem_multiples i (Subring.mem_top _)) m

theorem deep_cons (i) : ∀ r, multiples P (deep E l r) ≤ multiples P (deep E (i :: l) r)
  | 0 => by simp [deep]
  | _ + 1 => multiples_mono Finset.subset_union_right

theorem deep_step (i) (m : b ∈ multiples P (deep E l r)) : E i * b ∈ multiples P (deep E (i :: l) (r + 1)) :=
  left_multiples (fun _ k => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ k), 1, one_mem _, (mul_one _).symm⟩) m

theorem deep_comm (k : a ∈ P) (c : ∀ j ∈ l, Commute a (E j)) (m : b ∈ multiples P (deep E l r)) : a * b ∈ multiples P (deep E l r) :=
  left_multiples (fun x i => ⟨x, i, a, k, deep_mem (.centralizer {a}) i (fun j n _ (e : _ = _) => e ▸ c j n) a rfl⟩) m

theorem prod_mem_ball (x : ∀ i, X i ∈ P) (y : ∀ i, Y i ∈ P) (c : l.Pairwise fun i j => Commute (Y i) (X j - Y j)) (r) :
    ∃ b ∈ AddSubgroup.closure (ball X Y l r), (l.map X).prod - b ∈ multiples P (deep (X - Y) l (r + 1)) := by
  have left {a b : R} {A B} (h : ∀ x ∈ A, a * x ∈ B) (m : b ∈ AddSubgroup.closure A) : a * b ∈ AddSubgroup.closure B :=
    (AddSubgroup.closure_le ((AddSubgroup.closure B).comap (.mulLeft a))).2 (fun x i => AddSubgroup.subset_closure (h x i)) m
  induction c generalizing r with
  | nil => exact ⟨1, AddSubgroup.subset_closure rfl, by simp⟩
  | @cons i l c _ ih =>
    obtain ⟨b, m, h⟩ := ih r
    obtain ⟨a, n, k⟩ : ∃ a, (X i - Y i) * a ∈ AddSubgroup.closure (ball X Y (i :: l) r) ∧ (l.map X).prod - a ∈ multiples P (deep (X - Y) l r) := by
      obtain _ | r := r
      · exact ⟨0, by simp, by simpa [deep] using mul_mem_multiples (mem_singleton 1) (list_prod_mem (l := l.map X) (S := P) (by simp [x]))⟩
      obtain ⟨a, m, h⟩ := ih r
      exact ⟨a, sub_mul (X i) .. ▸ sub_mem (left (fun _ k => .inr (mul_mem_mul rfl k)) m) (left (fun _ k => ball_mono _ _ (mul_mem_ball i k)) m), h⟩
    refine ⟨_, add_mem n (left (fun _ => mul_mem_ball i) m), ?_⟩
    convert add_mem (deep_step i k) (deep_cons i _ (deep_comm (E := X - Y) (y i) c h)) using 1
    rw [List.map_cons, List.prod_cons, Pi.sub_apply]; noncomm_ring

theorem deep_add (c : l.Pairwise fun i j => Commute (E i) (E' j) ∧ Commute (E' i) (E j)) (r s) :
    multiples ⊤ (deep (E + E') l (r + s)) ≤ multiples ⊤ (deep E l r) ⊔ multiples ⊤ (deep E' l s : Set R) := by
  have top (E : ι → R) (l) : multiples ⊤ (deep E l 0 : Set R) = ⊤ := top_unique fun a _ => one_mul a ▸ mul_mem_multiples (by simp [deep]) trivial
  induction c generalizing r s with (obtain _ | r := r; simp [top]; obtain _ | s := s; simp [top])
  | nil => simp [← add_assoc, deep, multiples]
  | @cons i l c _ ih =>
    refine (AddSubgroup.closure_le _).2 (mul_subset_iff.2 fun a m b _ => (Finset.mem_union.1 m).elim (fun m => ?_)
      fun m => sup_le_sup (deep_cons i _) (deep_cons i _) (ih (r + 1) (s + 1) (mul_mem_multiples m trivial)))
    obtain ⟨a, o, rfl⟩ := Finset.mem_image.1 m
    have m : a ∈ deep _ l (r + 1 + s) := o
    obtain ⟨x, k, y, n, e⟩ := AddSubgroup.mem_sup.1 (ih (r + 1) s (mul_mem_multiples (b := b) m trivial))
    obtain ⟨x', k', y', n', e'⟩ := AddSubgroup.mem_sup.1 (ih r (s + 1) (mul_mem_multiples (b := b) (a := a) (by rwa [add_comm s, ← add_assoc]) trivial))
    rw [SetLike.mem_coe, mul_assoc, Pi.add_apply, add_mul]; nth_rw 1 [← e']; rw [← e, mul_add, mul_add]
    exact add_mem (AddSubgroup.add_mem_sup (deep_step i k') (deep_cons i _ (deep_comm trivial (c · · |>.1) n')))
      (AddSubgroup.add_mem_sup (deep_cons i _ (deep_comm trivial (c · · |>.2) k)) (deep_step i n))

end

variable {F E ι : Type} [OpField F] [VField E] {l : List ι} {θ ε : ℝ}

theorem apart_deep {f : ι → F} {x a : F} {r} (m : a ∈ deep f l r) (h : ∀ j ∈ l, x ⫫ f j) : x ⫫ a :=
  Apart.symm (deep_mem ⟨⟨{a | a ⫫ x}, Apart.mul⟩, Apart.one⟩ m (h · · |>.symm))

theorem exists_dvd_deep {f : ι → F} (c : l.Pairwise (f · ⫫ f ·)) (z : 0 ≤ ε) (h : ∀ i, ‖f i‖ ≤ ε) (r) : ∃ w, (∀ a ∈ deep f l r, w ∣ a) ∧ ‖w‖ ≤ 2 ^ l.length * ε ^ r := by
  have := deep_induction (E := f) (p := fun l r a => l.Pairwise (f · ⫫ f ·) → ‖a‖ ≤ ε ^ r) (by simp)
    (fun i l r a m k c => by grw [(apart_deep m (List.pairwise_cons.1 c).1).rank_mul, h, k c.of_cons, pow_succ']) (fun _ _ _ _ k c => k c.of_cons) l r
  refine (exists_dvd_all (deep f l r) id).imp fun w => .imp_right fun k => k.trans ((Finset.sum_le_card_nsmul _ _ _ (this · · c)).trans ?_)
  grw [nsmul_eq_mul, card_deep]; simp

theorem rks_tensor_le {a b : E} (ap : a ⫫ b) (int : 0 ≤ v a) (θ r : ℝ) : rks r (a * b) ≤ rks θ a * rks r b + rks (r - θ) b := by
  obtain ⟨k, split, off⟩ := exists_splits_apart θ ap
  grw [show a * b = a * k * b * a + (a - a * k * a) * b by rw [mul_assoc _ b, ← ap.commute.eq]; noncomm_ring, rks_add_le, rks_mul_int_le int,
    rks_mul_le_of_left split.rest, rks_idem_mul (ap.mul off) split.idem_left split.left, split.rank_left]

theorem thin_deep {f : ι → E} (c : l.Pairwise (f · ⫫ f ·)) (p : 0 < θ) (z : 0 ≤ ε) (int : ∀ i, 0 ≤ v (f i)) (h : ∀ i, rks θ (f i) ≤ ε) (r : ℕ) :
    Thin ((r - 2) * θ) (2 ^ l.length * (4 * ε) ^ r) (deep f l (r + r) : Set E) := by
  have := deep_induction (E := f) (p := fun l r a => l.Pairwise (f · ⫫ f ·) → ∀ i j : ℕ, i + j = r → rks ((j - 1) * θ) a ≤ 2 ^ r * ε ^ i) (by simp)
    (fun x l r a m k c i j e => by
      have a0 : 0 ≤ v a := deep_mem ⟨⟨{a | 0 ≤ v a}, v_mul_nonneg⟩, by simp⟩ m fun i _ => int i
      obtain _ | i := i
      · grw [rks_le_one, pow_zero, mul_one, ← one_le_pow₀ one_le_two]
      obtain _ | j := j
      · rw [rks_eq_zero_of_le (r := 0) (v_mul_nonneg (int x) a0) (by simpa)]; positivity
      have one := k c.of_cons i (j + 1) (by omega)
      have two := k c.of_cons (i + 1) j (by omega)
      refine (rks_tensor_le (apart_deep m (List.pairwise_cons.1 c).1) (int x) θ _).trans ?_
      have := rks_nonneg θ (f x)
      grw [one, h, show ((j + 1 : ℕ) - 1) * θ - θ = (j - 1) * θ by push_cast; ring, two]; exact le_of_eq (by ring)) (fun _ _ _ _ k c => k c.of_cons) l (r + r)
  suffices ∀ s ⊆ deep f l (r + r), Thin ((r - 2) * θ) (s.card * (4 * ε) ^ r) (s : Set E) from (this _ le_rfl).mono le_rfl (by grw [card_deep]; simp) le_rfl
  refine Finset.induction (fun _ => ⟨0, by simp⟩) fun a s new ih sub => ?_
  rw [Finset.insert_subset_iff] at sub
  refine ((thin_single (θ := (r - 1) * θ) (by linarith) a).union (ih sub.2)).mono le_rfl ?_ (by simp)
  grw [this a sub.1 c r r rfl, Finset.card_insert_of_notMem new, ← two_mul, pow_mul, ← mul_pow]; norm_num; linarith

end FormsAsCovers.Summit.Diagonal.True
