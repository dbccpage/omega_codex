import Gln.ArtinConjecture.SolubleLayers.Lagrangians.ExteriorAlgebra
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T.Cup
open Finset
section Ring
variable {ι A A' : Type} [CommRing A] [CommRing A'] (n : ℕ)
def nm (s : A) : A := ∑ i ∈ range n, s ^ i
def two (s t : A) : A := ∑ j ∈ range n, nm j s * t ^ j
def el (t : ι → A) : List ι → A
  | a :: b :: l => two n (t a) (t b) * el t l
  | _ => 1
lemma nm_succ_eq_add_pow (s : A) : nm (n + 1) s = nm n s + s ^ n := sum_range_succ _ _
lemma two_succ (s t : A) : two (n + 1) s t = two n s t + nm n s * t ^ n := sum_range_succ _ _
lemma normElement_mul_sub_one (s : A) : nm n s * (s - 1) = s ^ n - 1 := geom_sum_mul _ _
lemma two_left (s t : A) : (s - 1) * two n s t = nm n (s * t) - nm n t := by
  induction n with
  | zero => simp [two, nm]
  | succ n ih => simp only [two_succ, nm_succ_eq_add_pow]; linear_combination ih + t ^ n * normElement_mul_sub_one n s
lemma two_right (s t : A) : (t - 1) * two n s t = t ^ n * nm n s - t * nm n (s * t) := by
  induction n with
  | zero => simp [two, nm]
  | succ n ih => simp only [two_succ, nm_succ_eq_add_pow]; linear_combination ih
lemma two_swap (s t : A) : two n s t + two n t s + nm n (s * t) = nm n s * nm n t := by
  induction n with
  | zero => simp [two, nm]
  | succ n ih => simp only [two_succ, nm_succ_eq_add_pow]; linear_combination ih
lemma two_assoc (a b c : A) : ∃ x, (a * b * c - 1) * x = c ^ n * (two n a b - nm n b + 1) - (two n b c - nm n c + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [two, nm]⟩
  | succ n ih =>
    obtain ⟨x, ih⟩ := ih
    refine ⟨x + c ^ n * two n a b, ?_⟩
    simp only [two_succ, nm_succ_eq_add_pow]; linear_combination ih + c ^ (n + 1) * (b * two_left n a b + two_right n a b - normElement_mul_sub_one n b)
lemma pow_mul_normElement_inverse {s s' : A} (h : s * s' = 1) : s ^ n * nm n s' = s * nm n s := by
  induction n with
  | zero => simp [nm]
  | succ n ih => simp only [nm_succ_eq_add_pow]; linear_combination s * ih + s * pow_mul_pow_eq_one n h + s * normElement_mul_sub_one n s
lemma two_inv {s s' t t' : A} (h : s * s' = 1) (k : t * t' = 1) : s ^ n * t ^ n * two n s' t' = t * s * two n t s := by
  induction n with
  | zero => simp [two]
  | succ n ih =>
    simp only [two_succ]
    linear_combination s * t * (ih + s ^ n * nm n s' * pow_mul_pow_eq_one n k + pow_mul_normElement_inverse n h + s * two_left n t s + two_right n t s)
lemma map_cupElement (f : A →+* A') (t : ι → A) : ∀ l, f (el n t l) = el n (fun q => f (t q)) l
  | [] | [_] => by simp [el]
  | a :: b :: l => by simp [el, map_cupElement f t l, two, nm]
variable {n} {t : ι → A}
lemma pow_eq_one {s : A} (h : nm n s = 0) : s ^ n = 1 := by linear_combination (s - 1) * h - normElement_mul_sub_one n s
lemma mul_two {s t : A} (h : nm n s = 0) (k : nm n t = 0) : s * t * two n s t = two n s t := by
  linear_combination t * two_left n s t + two_right n s t + t ^ n * h - t * k
lemma prod_mul_cupElement : ∀ l : List ι, Even l.length → (∀ q ∈ l, nm n (t q) = 0) → (l.map t).prod * el n t l = el n t l
  | [], _, _ => by simp
  | [_], h, _ => by simp at h
  | a :: b :: l, h, k => by
    simp only [List.map_cons, List.prod_cons, el]
    linear_combination t a * t b * two n (t a) (t b) * prod_mul_cupElement l (by grind) (by grind) + el n t l * mul_two (k a (by simp)) (k b (by simp))
lemma strip {a b : ι} {l : List ι} {y : A} (ha : nm n (t a) = 0) (hb : nm n (t b) = 0) (hy : ((a :: b :: l).map t).prod * y = y) :
    (l.map t).prod * (two n (t a) (t b) * y) = two n (t a) (t b) * y := by
  simp only [List.map_cons, List.prod_cons] at hy
  linear_combination two n (t a) (t b) * hy - (l.map t).prod * y * mul_two ha hb
lemma two_mul_left {x z : A} (h : x * z = z) (s t : A) : two n (x * s) t * z = two n s t * z := by
  have k (i : ℕ) : x ^ i * z = z := by linear_combination nm i x * h - z * normElement_mul_sub_one i x
  simp only [two, nm, sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by linear_combination s ^ i * t ^ j * k i
variable (hn : (n : A) = 0)
include hn
lemma nm_mul_eq_zero_of_mul_eq {x z : A} (h : x * z = z) : nm n x * z = 0 := by
  have e := two_left n x 1
  rw [mul_one, show nm n (1 : A) = 0 by simp [nm, hn]] at e
  linear_combination two n x 1 * h - z * e
lemma two_rotate {a b c d z : A} (ha : nm n a = 0) (hb : nm n b = 0) (hc : nm n c = 0) (hd : nm n d = 0) (h : c * a * b * d * z = z) :
    two n c a * two n b d * z = two n a b * two n c d * z := by
  obtain ⟨x, e⟩ := two_assoc n c a b
  rw [ha, hb, pow_eq_one hb] at e
  have e1 := two_mul_left (n := n) (mul_two hc ha) b d
  have e2 := two_mul_left (n := n) (mul_two ha hb) c d
  rw [show a * b * c = c * a * b by ring] at e2
  linear_combination z * (e2 - e1 - two n (c * a * b) d * e) + x * (z * (two_left n (c * a * b) d - hd) + nm_mul_eq_zero_of_mul_eq hn h)
lemma norm_mul_cupElement_eq_zero {a b : ι} {l : List ι} {y : A} (h : Even l.length) (k : ∀ q ∈ l, nm n (t q) = 0)
    (hy : ((a :: b :: l).map t).prod * y = y) : nm n (t a * t b) * (el n t l * y) = 0 := by
  simp only [List.map_cons, List.prod_cons] at hy
  exact nm_mul_eq_zero_of_mul_eq hn (by linear_combination el n t l * hy - t a * t b * y * prod_mul_cupElement l h k)

lemma el_coboundary (q : ι) : ∀ (l : List ι) (y : A), Even l.length → l.Nodup → q ∈ l → (∀ i ∈ l, i ≠ q → nm n (t i) = 0) →
    (l.map t).prod * y = y → (t q - 1) * (el n t l * y) = 0
  | [], _, _, _, h, _, _ => by simp at h
  | [_], _, h, _, _, _, _ => by simp at h
  | a :: b :: l, y, h, d, m, k, hy => by
    simp only [List.mem_cons] at m; rw [el]
    rcases m with rfl | rfl | m
    · linear_combination el n t l * y * (two_left n (t q) (t b) - k b (by simp) (by grind)) + norm_mul_cupElement_eq_zero hn (by grind) (by grind) hy
    · linear_combination el n t l * y * (two_right n (t a) (t q) + t q ^ n * k a (by simp) (by grind)) - t q * norm_mul_cupElement_eq_zero hn (by grind) (by grind) hy
    · linear_combination el_coboundary q l _ (by grind) (by grind) m (by grind) (strip (k a (by simp) (by grind)) (k b (by simp) (by grind)) hy)

lemma cupElement_swap (a b : ι) : ∀ (u v : List ι) (y : A), Even (u ++ a :: b :: v).length → (∀ q ∈ u ++ a :: b :: v, nm n (t q) = 0) →
    ((u ++ a :: b :: v).map t).prod * y = y → el n t (u ++ b :: a :: v) * y = -(el n t (u ++ a :: b :: v) * y)
  | [], v, y, h, k, hy => by
    simp only [List.nil_append, el] at *
    linear_combination el n t v * y * (two_swap n (t a) (t b) + nm n (t b) * k a (by simp)) - norm_mul_cupElement_eq_zero hn (by grind) (by grind) hy
  | [_], [], _, h, _, _ => by simp at h; grind
  | [c], d :: v, y, h, k, hy => by
    simp only [List.cons_append, List.nil_append, el] at *
    have e := norm_mul_cupElement_eq_zero hn (t := t) (a := a) (b := b) (l := c :: d :: v) (y := y) (by grind) (by grind)
    simp only [List.map_cons, List.prod_cons, el] at hy e
    have z : t c * t a * t b * t d * (el n t v * y) = el n t v * y := by
      linear_combination el n t v * hy - t c * t a * t b * t d * y * prod_mul_cupElement (n := n) (t := t) v (by grind) (by grind)
    linear_combination two_rotate hn (k a (by simp)) (k b (by simp)) (k c (by simp)) (k d (by simp)) z +
      two_rotate hn (z := el n t v * y) (k b (by simp)) (k a (by simp)) (k c (by simp)) (k d (by simp)) (by linear_combination z) +
      two n (t c) (t d) * (el n t v * y) * (two_swap n (t a) (t b) + nm n (t b) * k a (by simp)) - e (by linear_combination hy)
  | c :: d :: u, v, y, h, k, hy => by
    simp only [List.cons_append, el] at *
    linear_combination cupElement_swap a b u v _ (by grind) (by grind) (strip (k c (by simp)) (k d (by simp)) hy)

lemma cupElement_inv {t' : ι → A} (ht : ∀ q, t q * t' q = 1) : ∀ (l : List ι) (y : A), Even l.length → (∀ q ∈ l, nm n (t q) = 0) →
    (l.map t).prod * y = y → el n t' l * y = (-1) ^ (l.length / 2) * (el n t l * y)
  | [], _, _, _, _ => by simp [el]
  | [_], _, h, _, _ => by simp at h
  | a :: b :: l, y, h, k, hy => by
    have ha := k a (by simp); have hb := k b (by simp)
    have e := two_inv n (ht a) (ht b)
    rw [pow_eq_one ha, pow_eq_one hb, mul_two hb ha, one_mul, one_mul] at e
    rw [el, el, e, show (a :: b :: l).length / 2 = l.length / 2 + 1 by simp; omega]
    linear_combination cupElement_inv ht l _ (by grind) (by grind) (strip (l := l) (y := y) hb ha (by simp at hy ⊢; linear_combination hy)) +
      (-1) ^ (l.length / 2) * (el n t l * y * (two_swap n (t a) (t b) + nm n (t b) * ha) - norm_mul_cupElement_eq_zero hn (by grind) (by grind) hy)
end Ring

variable {ι G M : Type} [CommGroup G] [AddCommGroup M] (n : ℕ) (t : ι → G)
def cup : List ι → (G → M) → M
  | a :: b :: l, f => ∑ j ∈ range n, ∑ i ∈ range j, cup l fun g => f (t a ^ i * t b ^ j * g)
  | _, f => f 1
lemma map_cup {N : Type} [AddCommGroup N] (π : M →+ N) : ∀ l (f : G → M), π (cup n t l f) = cup n t l fun g => π (f g)
  | [], _ | [_], _ => rfl
  | a :: b :: l, f => by simp only [cup, map_sum, map_cup π l]
lemma cup_sub : ∀ l (f f' : G → M), cup n t l f - cup n t l f' = cup n t l fun g => f g - f' g
  | [], _, _ | [_], _, _ => rfl
  | a :: b :: l, f, f' => by simp only [cup, ← sum_sub_distrib, cup_sub l]
lemma cup_comp_inv : ∀ l (f : G → M), cup n t l (fun g => f g⁻¹) = cup n (fun q => (t q)⁻¹) l f
  | [], _ | [_], _ => by simp [cup]
  | a :: b :: l, f => by simp only [cup, ← cup_comp_inv l, mul_inv, inv_pow]

noncomputable def ap (f : G → M) : MonoidAlgebra ℤ G →ₗ[ℤ] M := (MonoidAlgebra.basis G ℤ).constr ℤ f
lemma ap_of (f : G → M) (g : G) : ap f (MonoidAlgebra.of ℤ G g) = f g := (MonoidAlgebra.basis G ℤ).constr_basis ℤ f g
lemma apply_cupElement (f : G → M) : ∀ l h, ap f (MonoidAlgebra.of ℤ G h * el n (fun q => MonoidAlgebra.of ℤ G (t q)) l) = cup n t l fun g => f (h * g)
  | [], _ | [_], _ => by simp only [cup, el, mul_one, ap_of]
  | a :: b :: l, h => by simp only [cup, el, two, nm, sum_mul, mul_sum, map_sum, ← mul_assoc, ← map_pow, ← map_mul, apply_cupElement f l]

lemma exists_ring (hn : ∀ x : M, n • x = 0) (f : G → M) : ∃ (A : Type) (_ : CommRing A) (j : G →* A) (e : A →+ M), (n : A) = 0 ∧
    (∀ (t : ι → G) l, cup n t l f = e (el n (fun q => j (t q)) l)) ∧
    (∀ (t : ι → G) l h, cup n t l (fun g => f (h * g)) = e (j h * el n (fun q => j (t q)) l)) ∧
    (∀ h, (∀ g, f (g * h) = f g) → j h = 1) ∧ ∀ h, (∀ g, ∑ i ∈ range n, f (g * h ^ i) = 0) → nm n (j h) = 0 := by
  let I : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {x | ∀ y, ap f (y * x) = 0}
      zero_mem' := by simp
      add_mem' a b y := by simp [mul_add, a y, b y]
      smul_mem' c x a y := by simpa [mul_assoc] using a (y * c) }
  have hI (x) (h : ∀ g, ap f (MonoidAlgebra.of ℤ G g * x) = 0) : Ideal.Quotient.mk I x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 fun y => LinearMap.congr_fun
      ((MonoidAlgebra.basis G ℤ).ext (f₁ := ap f ∘ₗ LinearMap.mulRight ℤ x) (f₂ := 0) h) y
  obtain ⟨e, he⟩ : ∃ e : MonoidAlgebra ℤ G ⧸ I →+ M, ∀ x, e (Ideal.Quotient.mk I x) = ap f x :=
    ⟨QuotientAddGroup.lift I.toAddSubgroup (ap f).toAddMonoidHom fun x hx => by simpa using hx 1, fun _ => rfl⟩
  have key (t : ι → G) (l h) := ((he _).trans (apply_cupElement n t f l h)).symm
  simp only [map_mul, map_cupElement] at key
  refine ⟨_, inferInstance, (Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of ℤ G), e,
    hI n fun g => by rw [mul_comm, ← nsmul_eq_mul, map_nsmul, hn], fun t l => ?_, key, fun h k => ?_, fun h k => ?_⟩
  · have k := key t l 1
    simp only [map_one, one_mul] at k; exact k
  · exact sub_eq_zero.1 (hI (MonoidAlgebra.of ℤ G h - 1) fun g => by rw [mul_sub, mul_one, ← map_mul, map_sub, ap_of, ap_of, k, sub_self])
  · have z := hI (nm n (MonoidAlgebra.of ℤ G h)) fun g => by simp only [nm, mul_sum, map_sum, ← map_pow, ← map_mul, ap_of, k]
    simp only [nm, map_sum, map_pow] at z; exact z

variable [LinearOrder ι]
structure IsCycle (Q : Finset ι) (f : G → M) : Prop where
  norm : ∀ q ∈ Q, ∀ g, ∑ i ∈ range n, f (g * t q ^ i) = 0
  inv : ∀ g, f (g * ∏ q ∈ Q, t q) = f g

lemma prod_sort {A : Type} [CommRing A] (j : G →* A) {Q : Finset ι} (h : j (∏ q ∈ Q, t q) = 1) : (Q.sort.map fun q => j (t q)).prod * 1 = 1 := by
  rw [mul_one, ← List.prod_toFinset _ (sort_nodup _ _), sort_toFinset, ← map_prod, h]

variable {n t} {Q J K : Finset ι} {f : G → M}
theorem cup_cobound (hn : ∀ x : M, n • x = 0) (hQ : Even Q.card) {q : ι} (hq : q ∈ Q)
    (h1 : ∀ a ∈ Q, a ≠ q → ∀ g, ∑ i ∈ range n, f (g * t a ^ i) = 0) (h2 : ∀ g, f (g * ∏ q ∈ Q, t q) = f g) :
    cup n t Q.sort (fun g => f (g * t q) - f g) = 0 := by
  obtain ⟨A, _, j, e, hn, e1, e2, k1, k2⟩ := exists_ring (ι := ι) n hn f
  have z := el_coboundary hn (t := fun q => j (t q)) q Q.sort 1 (by simpa) (sort_nodup _ _) (by simpa)
    (fun a ha h => k2 _ (h1 a (by simpa using ha) h)) (prod_sort t j (k1 _ h2))
  simp only [mul_comm _ (t q)]
  rw [← cup_sub, e2, e1, sub_eq_zero]; exact congrArg e (by linear_combination z)

theorem cup_inv (hn : ∀ x : M, n • x = 0) (hQ : Even Q.card) (h : IsCycle n t Q f) :
    cup n t Q.sort (fun g => f g⁻¹) = (-1 : ℤ) ^ (Q.card / 2) • cup n t Q.sort f := by
  obtain ⟨A, _, j, e, hn, e1, -, k1, k2⟩ := exists_ring (ι := ι) n hn f
  have z := cupElement_inv hn (t := fun q => j (t q)) (t' := fun q => j (t q)⁻¹) (fun q => by simp [← map_mul]) Q.sort 1 (by simpa)
    (fun a ha => k2 _ (h.norm a (by simpa using ha))) (prod_sort t j (k1 _ h.inv))
  rw [cup_comp_inv, e1, e1, ← map_zsmul]; exact congrArg e (by simpa using z)

lemma alternating_sort (s : ι → Prop) [DecidablePred s] (Q : Finset ι) (φ : List ι → M)
    (h : ∀ u a b v, φ (u ++ b :: a :: v) = -φ (u ++ a :: b :: v)) :
    φ Q.sort = sh (Q.filter s) (Q.filter (¬ s ·)) • φ ((Q.filter s).sort ++ (Q.filter (¬ s ·)).sort) := by
  induction Q using Finset.induction_on_min generalizing φ with
  | empty => simp
  | insert a Q ha ih =>
    have nmem {S} (hS : S ⊆ Q) : a ∉ S := fun k => (ha a (hS k)).false
    have ins {S} (hS : S ⊆ Q) : (insert a S).sort = a :: S.sort := sort_insert _ (fun b hb => (ha b (hS hb)).le) (nmem hS)
    rw [ins subset_rfl, ih (fun l => φ (a :: l)) fun u => h (a :: u), filter_insert, filter_insert]
    by_cases k : s a
    · rw [if_pos k, if_neg (not_not.2 k), ins (filter_subset _ _), sh, sh, prod_insert (nmem (filter_subset _ _)),
        eps_of_le fun b hb => (ha b (filter_subset _ _ hb)).le, one_mul]; rfl
    · have mv (u v w : List ι) : φ (u ++ a :: (v ++ w)) = (-1 : ℤ) ^ v.length • φ (u ++ (v ++ a :: w)) := by
        induction v generalizing u with
        | nil => simp
        | cons b v ih => rw [List.cons_append, h]; simpa [pow_succ] using ih (u ++ [b])
      rw [if_neg k, if_pos k, ins (filter_subset _ _), show φ (a :: _) = _ from mv [] _ _, smul_smul]
      congr 1
      rw [length_sort, ← prod_const, sh, ← prod_mul_distrib]
      exact prod_congr rfl fun b hb => by rw [eps_insert _ (nmem (filter_subset _ _)), if_pos (ha b (filter_subset _ _ hb)), mul_comm]

theorem cup_sort (hn : ∀ x : M, n • x = 0) (hQ : Even Q.card) (h : IsCycle n t Q f) (hJ : J ⊆ Q) :
    cup n t Q.sort f = sh J (Q \ J) • cup n t (J.sort ++ (Q \ J).sort) f := by
  obtain ⟨A, _, j, e, hn, e1, -, k1, k2⟩ := exists_ring (ι := ι) n hn f
  have z := alternating_sort (· ∈ J) Q (fun l => if l.Perm Q.sort then cup n t l f else 0) fun u a b v => by
    have p : (u ++ b :: a :: v).Perm (u ++ a :: b :: v) := .append_left _ (.swap ..)
    by_cases k : (u ++ a :: b :: v).Perm Q.sort
    · have z := cupElement_swap hn (t := fun q => j (t q)) a b u v 1 (by rwa [k.length_eq, length_sort])
        (fun a ha => k2 _ (h.norm a (by simpa using k.subset ha))) (by rw [(k.map _).prod_eq, prod_sort t j (k1 _ h.inv)])
      rw [if_pos k, if_pos (p.trans k), e1, e1, ← map_neg]; exact congrArg e (by simpa using z)
    · rw [if_neg k, if_neg (mt p.symm.trans k), neg_zero]
  rwa [filter_mem_eq_inter, inter_eq_right.2 hJ, ← sdiff_eq_filter, if_pos (.refl _), if_pos] at z
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, sort_eq, sort_eq, sort_eq, sdiff_val, add_tsub_cancel_of_le (val_le_iff.2 hJ)]

variable {R : Type} [CommRing R]
def stab {X : Type} (f : G → X) : Subgroup G where
  carrier := {h | ∀ g, f (g * h) = f g}
  one_mem' := by simp
  mul_mem' a b g := by rw [← mul_assoc, b, a]
  inv_mem' a g := by rw [← a]; simp
lemma stab_two {f : G → R} {a b : G} (ha : a ∈ stab f) (hb : b ∈ stab f) (i j : ℕ) (g : G) : f (a ^ i * b ^ j * g) = f g := by
  rw [mul_comm]; exact mul_mem (pow_mem ha i) (pow_mem hb j) g
lemma cup_const_mul {f : G → R} : ∀ (l : List ι) (f' : G → R), (∀ q ∈ l, t q ∈ stab f) → cup n t l (fun g => f g * f' g) = f 1 * cup n t l f'
  | [], _, _ | [_], _, _ => rfl
  | a :: b :: l, f', h => by
    simp only [cup, mul_sum, stab_two (h a (by simp)) (h b (by simp)), cup_const_mul (f := f) l _ fun q hq => h q (by simp [hq])]
lemma cup_append {f' : G → R} (v : List ι) : ∀ (u : List ι) (f : G → R), Even u.length → (∀ q ∈ u, t q ∈ stab f') → (∀ q ∈ v, t q ∈ stab f) →
    cup n t (u ++ v) (fun g => f g * f' g) = cup n t u f * cup n t v f'
  | [], f, _, _, k => cup_const_mul v f' k
  | [_], _, h, _, _ => by simp at h
  | a :: b :: u, f, e, h, k => by
    simp only [List.cons_append, cup, sum_mul, stab_two (h a (by simp)) (h b (by simp))]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => cup_append v u _ (by grind) (by grind) fun q hq g => by
      simp only [← mul_assoc]; exact k q hq _

theorem cup_split (hn : (n : R) = 0) (hQ : Even Q.card) (hJ : J ⊆ Q) (he : Even J.card) {f f' : G → R}
    (h : IsCycle n t J f) (h' : IsCycle n t (Q \ J) fun g => f' g⁻¹) (s : ∀ q ∈ Q \ J, t q ∈ stab f) (s' : ∀ q ∈ J, t q ∈ stab f') :
    cup n t Q.sort (fun g => f g * f' g⁻¹) = sg Q J * (cup n t J.sort f * ((-1) ^ (Q.card / 2) * cup n t (Q \ J).sort f')) := by
  have hn' (x : R) : n • x = 0 := by simp [hn]
  have c := card_sdiff_add_card_eq_card hJ
  have s'' : ∀ q ∈ J, t q ∈ stab fun g => f' g⁻¹ := fun q hq g => by simp only [mul_inv]; exact inv_mem (s' q hq) _
  have e := cup_inv hn' (by grind) h'
  simp only [inv_inv] at e
  rw [cup_sort hn' hQ ⟨fun q hq g => ?_, fun g => ?_⟩ hJ, cup_append _ _ _ (by simpa) (by simpa only [mem_sort]) (by simpa only [mem_sort]), e,
    show Q.card / 2 = J.card / 2 + (Q \ J).card / 2 by grind, sg, pow_add]
  · rcases Nat.even_or_odd (J.card / 2) with a | a <;> rcases Nat.even_or_odd ((Q \ J).card / 2) with b | b <;>
      simp [a.neg_one_pow, b.neg_one_pow]
  · by_cases k : q ∈ J
    · have z (i : ℕ) : f' (g * t q ^ i)⁻¹ = f' g⁻¹ := pow_mem (s'' q k) i g
      simp only [z, ← sum_mul, h.norm q k, zero_mul]
    · have k := mem_sdiff.2 ⟨hq, k⟩
      simp only [pow_mem (s q k) _ g, ← mul_sum, h'.norm q k, mul_zero]
  · rw [← prod_sdiff hJ]
    exact congrArg₂ (· * ·) ((stab f).mul_mem (prod_mem s) h.inv g) ((stab fun g => f' g⁻¹).mul_mem h'.inv (prod_mem s'') g)
end ArtinSoluble.T.Cup
