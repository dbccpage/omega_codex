import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.BorelWeilCombinatorics
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.BorelWeilDecomposable
namespace ArtinSoluble.L.Crys.BorelWeil₂
open Function Matrix
set_option linter.unusedSectionVars false
variable {K H β A : Type} [DecidableEq K] [Fintype K] [DecidableEq H] [Fintype H] [CommRing A] {bK : K → β} {bH : H → β}

def fr (s : K → H) : K → H → ℤ := fun k => Pi.single (s k) 1
def pl (w : K → H → ℤ) (x : K → H) : ℤ := (of fun l k => w k (x l)).det

structure Good (bK : K → β) (bH : H → β) (𝔪 : Ideal A) (Y : (K → H → ℤ) → (K → H) → A) : Prop where
  lin : ∀ w k v v' (α : ℤ) x, Y (update w k (v + α • v')) x = Y (update w k v) x + α * Y (update w k v') x
  perm : ∀ w k l, k ≠ l → bK k = bK l → ∀ x, Y (w ∘ Equiv.swap k l) x = -Y w x
  res : ∀ w, (∀ k h, bH h ≠ bK k → w k h = 0) → ∀ x, Y w x - pl w x ∈ 𝔪
  dec : ∀ w, (∀ k h, bH h ≠ bK k → w k h = 0) → ∀ x, pl w x = 1 → Dec (Y w)

def lin (u : A) (m : Matrix H H A) (w : K → H → ℤ) (x : K → H) : A := u * (of fun l k => ∑ h, m (x l) h * w k h).det

theorem lin_fr (u : A) (m : Matrix H H A) (s x : K → H) : lin u m (fr s) x = u * (m.submatrix x s).det := by
  unfold lin; congr 2; ext l k; simp [fr, Pi.single_apply]

variable {𝔪 I : Ideal A} {Y Z : (K → H → ℤ) → (K → H) → A}

theorem good_lin {u : A} {m : Matrix H H A} (hu : u - 1 ∈ 𝔪) (hm : ∀ i j, m i j - (1 : Matrix H H A) i j ∈ 𝔪) :
    Good bK bH 𝔪 (lin u m) where
  lin w k v v' α x := by
    have : ∀ v, lin u m (update w k v) x =
        u * cramer (of fun l k => ∑ h, m (x l) h * w k h) (∑ h, (v h : A) • fun l => m (x l) h) k := fun v => by
      rw [cramer_apply, lin]; congr 2; ext a b
      by_cases h : b = k <;> simp [h, mul_comm]
    simp only [this, map_sum, map_smul, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp; ring
  perm w k l kl _ x := by
    have := det_permute' (Equiv.swap k l) (of fun l k => ∑ h, m (x l) h * w k h)
    exact (congrArg (u * ·) this).trans (by simp [lin, kl])
  res w _ x := by
    simp only [← Ideal.Quotient.eq] at hu hm ⊢
    rw [lin, _root_.map_mul, hu, _root_.map_one, one_mul, RingHom.map_det, map_intCast, pl, Int.cast_det]
    congr 1; ext l k; simp [hm, one_apply]
  dec w _ _ _ := ⟨u, of fun i k => ∑ h, m i h * w k h, fun _ => rfl⟩

theorem Good.map {B : Type} [CommRing B] (h : Good bK bH 𝔪 Y) (f : A →+* B) : Good bK bH (𝔪.map f) fun w x => f (Y w x) where
  lin w k v v' α x := by rw [h.lin]; simp
  perm w k l a b x := by simp [h.perm w k l a b]
  res w hw x := by simpa using Ideal.mem_map_of_mem f (h.res w hw x)
  dec w hw x e := by
    obtain ⟨u, N, h⟩ := h.dec w hw x e
    exact ⟨f u, N.map f, fun x => by simp only [h, _root_.map_mul, RingHom.map_det]; rfl⟩

theorem Good.base (h : Good bK bH 𝔪 Y) {s : K → H} (hs : Adm bK bH s) : Dec (Y (fr s)) ∧ Y (fr s) s - 1 ∈ 𝔪 := by
  have a : ∀ k h, bH h ≠ bK k → fr s k h = 0 := fun k h e => Pi.single_eq_of_ne (by rintro rfl; exact e (hs.2 k)) _
  have b : pl (fr s) s = 1 := by
    rw [pl, ← det_one (n := K) (R := ℤ)]; congr 1; ext l k; simp [fr, Pi.single_apply, one_apply, hs.1.eq_iff]
  exact ⟨h.dec _ a s b, by simpa [b] using h.res _ a s⟩

theorem Adm.move₂ {s : K → H} (hs : Adm bK bH s) {k l : K} {j q : H} (jq : j ≠ q) (hj : ∀ t, s t ≠ j) (hq : ∀ t, s t ≠ q)
    (ej : bH j = bK k) (eq : bH q = bK l) : Adm bK bH (update (update s l q) k j) :=
  (hs.move hq eq).move (fun t => by rw [update_apply]; split_ifs; exacts [jq.symm, hj t]) ej

def mix (s : K → H) (k l : K) (j q : H) (a b : ℤ) : K → H → ℤ :=
  update (update (fr s) l (Pi.single (s l) 1 + b • Pi.single q 1)) k (Pi.single (s k) 1 + a • Pi.single j 1)

theorem mix_apply (s : K → H) {k l : K} (kl : k ≠ l) (j q : H) (a b : ℤ) (t : K) (h : H) : mix s k l j q a b t h =
    (if h = s t then 1 else 0) + (if t = k ∧ h = j then a else 0) + (if t = l ∧ h = q then b else 0) := by
  by_cases h1 : t = k
  · simp [mix, h1, kl, Pi.single_apply]
  by_cases h2 : t = l <;> simp [mix, fr, h1, h2, kl.symm, Pi.single_apply]

theorem Good.mix_eq (h : Good bK bH 𝔪 Y) (s : K → H) {k l : K} (kl : k ≠ l) (j q : H) (a b : ℤ) (x : K → H) :
    Y (mix s k l j q a b) x = Y (fr s) x + b * Y (fr (update s l q)) x +
      a * (Y (fr (update s k j)) x + b * Y (fr (update (update s l q) k j)) x) := by
  have e : ∀ (s : K → H) k j, update (fr s) k (Pi.single j 1) = fr (update s k j) := fun s k j => by
    ext1 t; by_cases h : t = k <;> simp [fr, h]
  rw [mix, h.lin, update_comm kl.symm, update_comm kl.symm, h.lin, h.lin]
  simp only [e, update_eq_self]
  rw [update_comm kl, update_comm kl, update_eq_self]

theorem pl_mix_eq_ite_mul_ite {s : K → H} (hs : Injective s) {k l : K} (kl : k ≠ l) {j q : H} (jq : j ≠ q) (hj : ∀ t, s t ≠ j) (hq : ∀ t, s t ≠ q)
    (a b : ℤ) (x : K → H) (hx : ∀ t, x t = s t ∨ t = k ∧ x t = j ∨ t = l ∧ x t = q) :
    pl (mix s k l j q a b) x = (if x k = j then a else 1) * (if x l = q then b else 1) := by
  have : (of fun r t => mix s k l j q a b t (x r)) = diagonal fun t =>
      (if t = k then (if x k = j then a else 1) else 1) * (if t = l then (if x l = q then b else 1) else 1) := by
    ext r t
    have hj' := fun t => (hj t).symm
    have hq' := fun t => (hq t).symm
    rcases hx r with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have h1 : r = k → x k ≠ j := by rintro rfl; exact h ▸ hj r
      have h2 : r = l → x l ≠ q := by rintro rfl; exact h ▸ hq r
      simp only [of_apply, mix_apply s kl, diagonal_apply, h, hs.eq_iff, hj, hq, and_false, if_false]
      clear * - h1 h2; grind
    · simp [mix_apply s kl, diagonal_apply, h, hj', jq, kl, @eq_comm _ t]
    · simp [mix_apply s kl, diagonal_apply, h, hq', jq.symm, kl.symm, @eq_comm _ t]
  rw [pl, this, det_diagonal, Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']

theorem tangent (le : I ≤ 𝔪) (hI : ∀ a ∈ 𝔪, ∀ e ∈ I, a * e = 0) (hY : Good bK bH 𝔪 Y) (hZ : Good bK bH 𝔪 Z)
    (near : ∀ s, Adm bK bH s → ∀ x, Y (fr s) x - Z (fr s) x ∈ I)
    {s : K → H} (hs : Adm bK bH s) {k l : K} (kl : k ≠ l) {j q : H} (jq : j ≠ q) (hj : ∀ t, s t ≠ j) (hq : ∀ t, s t ≠ q)
    (eq : bH q = bK l) (a b : ℤ) (ej : a = 0 ∨ bH j = bK k) :
    (Y - Z) (mix s k l j q a b) (update (update s l q) k j) + a * b * (Y - Z) (mix s k l j q a b) s =
      a * (Y - Z) (mix s k l j q a b) (update s l q) + b * (Y - Z) (mix s k l j q a b) (update s k j) := by
  have hw : ∀ t h, bH h ≠ bK t → mix s k l j q a b t h = 0 := fun t h e => by
    have := hs.2 t
    rw [mix_apply s kl]; clear * - this e ej eq; grind
  have n : ∀ x, Y (mix s k l j q a b) x - Z (mix s k l j q a b) x ∈ I := fun x => by
    simp only [← Ideal.Quotient.eq] at near ⊢
    rw [hY.mix_eq s kl, hZ.mix_eq s kl]
    rcases ej with rfl | ej
    · simp [near _ hs, near _ (hs.move hq eq)]
    · simp [near _ hs, near _ (hs.move hq eq), near _ (hs.move hj ej), near _ (hs.move₂ jq hj hq ej eq)]
  have P := pl_mix_eq_ite_mul_ite hs.1 kl jq hj hq a b
  have p1 : pl (mix s k l j q a b) s = 1 := by rw [P _ (by simp)]; simp [hj, hq]
  have p2 : pl (mix s k l j q a b) (update s k j) = a := by
    rw [P _ (by clear * -; simp only [update_apply]; grind)]; simp [hq, kl.symm]
  have p3 : pl (mix s k l j q a b) (update s l q) = b := by
    rw [P _ (by clear * -; simp only [update_apply]; grind)]; simp [hj, kl]
  have p4 : pl (mix s k l j q a b) (update (update s l q) k j) = a * b := by
    rw [P _ (by clear * -; simp only [update_apply]; grind)]; simp [kl.symm]
  have p5 : pl (mix s k l j q a b) (update s l j) = 0 := det_eq_zero_of_column_eq_zero l fun t => by
    by_cases h : t = l <;> simp [mix_apply s kl, h, kl.symm, jq, (hj l).symm, hq, hs.1.eq_iff]
  have p6 : pl (mix s k l j q a b) (update (update s l q) k (s l)) = 0 := det_eq_zero_of_column_eq_zero k fun t => by
    by_cases h' : t = k
    · simp [mix_apply s kl, h', kl.symm, kl, hj, hs.1.eq_iff]
    by_cases h : t = l <;> simp [mix_apply s kl, h, h', kl.symm, kl, jq.symm, (hq k).symm, hj, hs.1.eq_iff]
  have k1 := (hY.dec _ hw s p1).klein s kl j q
  have k2 := (hZ.dec _ hw s p1).klein s kl j q
  have J := fun x x' => mul_jet le hI (hZ.res _ hw x) (hZ.res _ hw x') (n x) (n x')
  rw [J, J, J, p1, p2, p3, p4, p5, p6] at k1
  push_cast at k1
  simp only [Pi.sub_apply]
  linear_combination k1 - k2

theorem first_order (two : IsUnit (2 : A)) (le : I ≤ 𝔪) (hI : ∀ a ∈ 𝔪, ∀ e ∈ I, a * e = 0) (hY : Good bK bH 𝔪 Y)
    (hZ : Good bK bH 𝔪 Z) (near : ∀ s, Adm bK bH s → ∀ x, Y (fr s) x - Z (fr s) x ∈ I) :
    ∃ (c : I) (X : H → H → I), ∀ s, Adm bK bH s → Y (fr s) s - Z (fr s) s = c + ∑ k, (X (s k) (s k) : A) ∧
      ∀ k j, (∀ t, s t ≠ j) → Y (fr s) (update s k j) - Z (fr s) (update s k j) = X j (s k) := by
  have : ∀ s, Adm bK bH s → ∀ x, ∃ d : I, (d : A) = Y (fr s) x - Z (fr s) x := fun s hs x => ⟨⟨_, near s hs x⟩, rfl⟩
  choose! δ hδ using this
  refine (comb (bK := bK) (bH := bH) δ ?_ ?_ ?_).imp fun c => Exists.imp fun X h s hs =>
    ⟨by rw [← hδ s hs, (h s hs).1]; simp, fun k j hj => by rw [← hδ s hs, (h s hs).2 k j hj]⟩
  · intro s x k l hs kl e
    ext
    rw [hδ _ hs, hδ _ (hs.perm e), show fr (s ∘ Equiv.swap k l) = fr s ∘ Equiv.swap k l from rfl, hY.perm _ _ _ kl e,
      hZ.perm _ _ _ kl e, (hY.base hs).1.perm _ kl, (hZ.base hs).1.perm _ kl, neg_neg, neg_neg]
  · intro s k l j q hs kl jq hj hq eq
    ext
    have T := fun b => tangent le hI hY hZ near hs kl jq hj hq eq 0 b (.inl rfl)
    simp only [Pi.sub_apply, hY.mix_eq s kl, hZ.mix_eq s kl] at T
    rw [hδ _ hs, hδ _ (hs.move hq eq)]
    apply two.mul_left_cancel
    linear_combination (norm := (push_cast; ring)) T 1 - T (-1)
  · intro s k l j q hs kl jq hj hq eq ej
    ext
    have T := fun a b => tangent le hI hY hZ near hs kl jq hj hq eq a b (.inr ej)
    simp only [Pi.sub_apply, hY.mix_eq s kl, hZ.mix_eq s kl] at T
    rw [Submodule.coe_sub, Submodule.coe_sub, hδ _ hs, hδ _ (hs.move hq eq), hδ _ (hs.move hj ej), hδ _ (hs.move₂ jq hj hq ej eq)]
    apply (two.mul two).mul_left_cancel
    linear_combination (norm := (push_cast; ring)) T 1 1 - T 1 (-1) - T (-1) 1 + T (-1) (-1)

def Sol (bK : K → β) (bH : H → β) (𝔪 I : Ideal A) (Y : (K → H → ℤ) → (K → H) → A) : Prop :=
  ∃ (u : A) (m : Matrix H H A), u - 1 ∈ 𝔪 ∧ (∀ i j, m i j - (1 : Matrix H H A) i j ∈ 𝔪) ∧
    ∀ s, Adm bK bH s → ∀ x, Y (fr s) x - lin u m (fr s) x ∈ I

theorem step (two : IsUnit (2 : A)) (un : ∀ a, a - 1 ∈ 𝔪 → IsUnit a) (le : I ≤ 𝔪) (hI : ∀ a ∈ 𝔪, ∀ e ∈ I, a * e = 0)
    (hY : Good bK bH 𝔪 Y) (h : Sol bK bH 𝔪 I Y) : Sol bK bH 𝔪 ⊥ Y := by
  obtain ⟨u, m, hu, hm, near⟩ := h
  obtain ⟨c, X, h⟩ := first_order two le hI hY (good_lin hu hm) near
  let E : Matrix H H A := of fun i j => X i j
  have hu' : u + c - 1 ∈ 𝔪 := by rw [add_sub_right_comm]; exact add_mem hu (le c.2)
  have hm' : ∀ i j, (m + E) i j - (1 : Matrix H H A) i j ∈ 𝔪 := fun i j => by
    rw [Matrix.add_apply, add_sub_right_comm]; exact add_mem (hm i j) (le (X i j).2)
  refine ⟨_, _, hu', hm', fun s hs x => ?_⟩
  have J : ∀ (x : K → H) (d : K → A), (∀ k l, (1 : Matrix H H A) (x k) (s l) = diagonal d k l) → lin (u + c) (m + E) (fr s) x =
      lin u m (fr s) x + c * ∏ k, d k + ∑ k, X (x k) (s k) * ∏ l ∈ Finset.univ.erase k, d l := fun x d e => by
    rw [lin_fr, lin_fr]
    exact mul_det_jet le hI hu c.2 (m.submatrix x s) (E.submatrix x s) d (fun k l => e k l ▸ hm _ _) (fun _ _ => (X _ _).2)
  rw [Ideal.mem_bot, sub_eq_zero]
  refine (hY.base hs).1.ext ((good_lin hu' hm').base hs).1 s (un _ (hY.base hs).2) ?_ (fun k j hj => ?_) x
  · rw [J s (fun _ => 1) (by simp [one_apply, hs.1.eq_iff])]
    simp only [Finset.prod_const_one, mul_one]
    linear_combination (h s hs).1
  · rw [J _ (fun t => if t = k then 0 else 1) (fun a b => by
      by_cases h : a = k <;> simp [one_apply, diagonal_apply, h, hs.1.eq_iff, (hj b).symm])]
    simp [Finset.prod_ite_eq', ← (h s hs).2 k j hj]

theorem solve (n : ℕ) (two : IsUnit (2 : A)) (nil : 𝔪 ^ (n + 1) = ⊥) (hY : Good bK bH 𝔪 Y) : Sol bK bH 𝔪 ⊥ Y := by
  induction n generalizing A with
  | zero =>
    refine ⟨1, 1, by simp, by simp, fun s hs x => ?_⟩
    have a : ∀ k h, bH h ≠ bK k → fr s k h = 0 := fun k h e => Pi.single_eq_of_ne (by rintro rfl; exact e (hs.2 k)) _
    rw [← nil]
    simpa using sub_mem (hY.res _ a x) ((good_lin (bK := bK) (bH := bH) (𝔪 := 𝔪) (u := 1) (m := 1) (by simp) (by simp)).res _ a x)
  | succ n ih =>
    refine step (I := 𝔪 ^ (n + 1)) two (fun a ha => ?_) (Ideal.pow_le_self (by simp)) (fun a ha e he => ?_) hY ?_
    · have : IsNilpotent (a - 1) := ⟨n + 1 + 1, by rw [← Ideal.mem_bot, ← nil]; exact Ideal.pow_mem_pow ha _⟩
      simpa using this.isUnit_add_one
    · rw [← Ideal.mem_bot, ← nil, pow_succ']; exact Ideal.mul_mem_mul ha he
    let f := Ideal.Quotient.mk (𝔪 ^ (n + 1))
    obtain ⟨u, m, hu, hm, h⟩ := ih (by simpa only [map_ofNat] using two.map f)
      (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) (hY.map f)
    have lift : ∀ z a, z - f a ∈ 𝔪.map f → ∃ b, b - a ∈ 𝔪 ∧ f b = z := fun z a h => by
      obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).1 h
      exact ⟨b + a, by simpa, by simp [e]⟩
    obtain ⟨u', hu', rfl⟩ := lift u 1 hu
    choose m' hm' e using fun i j => lift (m i j) ((1 : Matrix H H A) i j) (by simpa [one_apply] using hm i j)
    refine ⟨u', of m', hu', hm', fun s hs x => Ideal.Quotient.eq.1 ((sub_eq_zero.1 (Ideal.mem_bot.1 (h s hs x))).trans ?_)⟩
    rw [lin_fr, lin_fr, _root_.map_mul, RingHom.map_det]
    congr 2; ext i j; exact (e _ _).symm

end ArtinSoluble.L.Crys.BorelWeil₂
