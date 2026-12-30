import Mathlib
namespace ArtinSoluble.AltRigid
variable {ι R k : Type*} [CommRing R] [Field k]

def pfaffianFour (A : ι → ι → R) (a b c d : ι) : R := A a b * A c d - A a c * A b d + A a d * A b c

def minor [DecidableEq ι] (A : ι → ι → R) (J : Finset ι) : R := (Matrix.of fun a b : J => A a b).det

lemma minor_eq_det [DecidableEq ι] (A : ι → ι → R) {n : ℕ} (v : Fin n → ι) (hv : Function.Injective v)
    (J : Finset ι) (hJ : ∀ x, x ∈ J ↔ ∃ i, v i = x) :
    minor A J = (Matrix.of fun a b => A (v a) (v b)).det := by
  let e : Fin n ≃ J := Equiv.ofBijective (fun i => ⟨v i, (hJ _).2 ⟨i, rfl⟩⟩)
    ⟨fun a b h => hv (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (hJ _).1 x.2; exact ⟨i, Subtype.ext hi⟩⟩
  rw [minor, ← Matrix.det_submatrix_equiv_self e]; rfl

lemma det_two (M : Matrix (Fin 2) (Fin 2) R) (h : ∀ a b, M b a = -M a b) (h0 : ∀ a, M a a = 0) :
    M.det = M 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, h0, h 0 1]; ring

lemma det_four (M : Matrix (Fin 4) (Fin 4) R) (h : ∀ a b, M b a = -M a b) (h0 : ∀ a, M a a = 0) :
    M.det = pfaffianFour M 0 1 2 3 ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, h0, pfaffianFour, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

lemma eq_of_sq_eq (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x) (h2 : (2 : k) ≠ 0) {x y : R}
    (h : x ^ 2 = y ^ 2) (hr : π x = π y) (hy : π y ≠ 0) : x = y := by
  have hu : IsUnit (x + y) := hπ _ (by rw [map_add, hr, ← two_mul]; exact mul_ne_zero h2 hy)
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 (by linear_combination h))

def HasNonvanishingRows [DecidableEq ι] (ok : Finset ι → Prop) (A : ι → ι → k) : Prop :=
  ∀ Q, ok Q → ∀ (n : ℕ) (a : Fin n → ι → k), (∀ i, ∃ r ∈ Q, a i r ≠ 0) →
    ∃ q ∉ Q, ok (insert q Q) ∧ ∀ i, ∑ r ∈ Q, A q r * a i r ≠ 0

theorem HasNonvanishingRows.exists_four [DecidableEq ι] {ok : Finset ι → Prop} {A : ι → ι → k} (hA : HasNonvanishingRows ok A)
    (alt : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, A b a = -A a b) {Q : Finset ι} (hQ : ok Q) {a b : ι}
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    ∃ c d, c ∉ Q ∧ d ∉ insert c Q ∧ ok (insert d (insert c Q)) ∧ A a c ≠ 0 ∧ A b c ≠ 0 ∧ A a d ≠ 0 ∧
      A b d ≠ 0 ∧ A c d ≠ 0 ∧ pfaffianFour A a b c d ≠ 0 := by
  obtain ⟨c, hc, hQc, h1⟩ := hA Q hQ 2 ![Pi.single a 1, Pi.single b 1] (by
    intro i; fin_cases i
    · exact ⟨a, ha, by simp⟩
    · exact ⟨b, hb, by simp⟩)
  have hca : A c a ≠ 0 := by simpa [Pi.single_apply, ha] using h1 0
  have hcb : A c b ≠ 0 := by simpa [Pi.single_apply, hb] using h1 1
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have ha1 : a ∈ insert c Q := Finset.mem_insert_of_mem ha
  have hb1 : b ∈ insert c Q := Finset.mem_insert_of_mem hb
  have hc1 : c ∈ insert c Q := Finset.mem_insert_self _ _
  obtain ⟨d, hd, hQd, h2⟩ := hA _ hQc 4 ![Pi.single a 1, Pi.single b 1, Pi.single c 1,
      Pi.single c (A a b) + Pi.single b (A c a) - Pi.single a (A c b)] (by
    intro i; fin_cases i
    · exact ⟨a, ha1, by simp⟩
    · exact ⟨b, hb1, by simp⟩
    · exact ⟨c, hc1, by simp⟩
    · exact ⟨a, ha1, by simp [hab, hac, hcb]⟩)
  have key : ∀ x ∈ insert c Q, ∀ t : k, ∑ r ∈ insert c Q, A d r * (Pi.single x t : ι → k) r = A d x * t := by
    intro x hx t
    rw [Finset.sum_eq_single_of_mem x hx] <;> simp +contextual
  have al := fun x (hx : x ∈ insert c Q) => alt _ hQd d (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
  have e0 := h2 0; have e1 := h2 1; have e2 := h2 2; have e3 := h2 3
  simp only [Matrix.cons_val, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, key a ha1, key b hb1, key c hc1, mul_one] at e0 e1 e2 e3
  refine ⟨c, d, hc, hd, hQd, ?_⟩
  simp only [pfaffianFour, al a ha1, al b hb1, al c hc1, alt _ hQc c hc1 a ha1, alt _ hQc c hc1 b hb1, neg_ne_zero]
  exact ⟨hca, hcb, e0, e1, e2, fun h => e3 (by linear_combination -h)⟩

theorem rigid [DecidableEq ι] (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x) (h2 : (2 : k) ≠ 0)
    {ok : Finset ι → Prop} {A B : ι → ι → R} (rich : HasNonvanishingRows ok fun a b => π (B a b))
    (weylNumeratorGL : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, A b a = -A a b)
    (altB : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, B b a = -B a b)
    (red : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, π (A a b) = π (B a b))
    (min : ∀ Q, ok Q → ∀ J ⊆ Q, Even J.card → minor A J = minor B J) :
    ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, A a b = B a b := by
  have zero : ∀ x : R, x = -x → x = 0 := fun x hx =>
    (hπ 2 (by rwa [map_ofNat])).mul_right_eq_zero.1 (by linear_combination hx)
  intro Q hQ a ha b hb
  by_cases hab : a = b
  · subst hab; rw [zero _ (weylNumeratorGL Q hQ a ha a ha), zero _ (altB Q hQ a ha a ha)]
  obtain ⟨c, d, hc, hd, hQ', nac, nbc, nad, nbd, ncd, npf⟩ :=
    rich.exists_four (fun Q hQ a ha b hb => by simp only [altB Q hQ a ha b hb, map_neg]) hQ ha hb hab
  have ha' : a ∈ insert d (insert c Q) := by simp [ha]
  have hb' : b ∈ insert d (insert c Q) := by simp [hb]
  have hc' : c ∈ insert d (insert c Q) := by simp
  have hd' : d ∈ insert d (insert c Q) := by simp
  obtain ⟨hac, hbc, had, hbd, hcd⟩ : a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d := by
    clear * - ha hb hc hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  generalize insert d (insert c Q) = Z at *
  have dets : ∀ {n} (v : Fin n → ι), Even n → Function.Injective v → (∀ i, v i ∈ Z) →
      (Matrix.of fun a b => A (v a) (v b)).det = (Matrix.of fun a b => B (v a) (v b)).det := by
    intro n v hn hv hZ
    rw [← minor_eq_det A v hv (Finset.univ.image v) (by simp), ← minor_eq_det B v hv (Finset.univ.image v) (by simp)]
    exact min Z hQ' _ (by simpa [Finset.image_subset_iff] using hZ)
      (by simpa [Finset.card_image_of_injective _ hv] using hn)
  have two : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → π (B x y) ≠ 0 → A x y = B x y := by
    intro x hx y hy hxy hne
    have hZ : ∀ i, ![x, y] i ∈ Z := by intro i; fin_cases i <;> assumption
    have := dets ![x, y] (by decide) (by intro i j; fin_cases i <;> fin_cases j <;> simp [hxy, hxy.symm]) hZ
    rw [det_two (Matrix.of fun i j => A (![x, y] i) (![x, y] j)) (fun i j => weylNumeratorGL Z hQ' _ (hZ i) _ (hZ j)) (fun i => zero _ (weylNumeratorGL Z hQ' _ (hZ i) _ (hZ i))),
      det_two (Matrix.of fun i j => B (![x, y] i) (![x, y] j)) (fun i j => altB Z hQ' _ (hZ i) _ (hZ j)) (fun i => zero _ (altB Z hQ' _ (hZ i) _ (hZ i)))] at this
    exact eq_of_sq_eq π hπ h2 this (red Z hQ' x hx y hy) hne
  have hZ : ∀ i, ![a, b, c, d] i ∈ Z := by intro i; fin_cases i <;> assumption
  have := dets ![a, b, c, d] (by decide) (by
    rw [← List.nodup_ofFn]; simp [hab, hac, hbc, had, hbd, hcd]) hZ
  rw [det_four (Matrix.of fun i j => A (![a, b, c, d] i) (![a, b, c, d] j)) (fun i j => weylNumeratorGL Z hQ' _ (hZ i) _ (hZ j)) (fun i => zero _ (weylNumeratorGL Z hQ' _ (hZ i) _ (hZ i))),
    det_four (Matrix.of fun i j => B (![a, b, c, d] i) (![a, b, c, d] j)) (fun i j => altB Z hQ' _ (hZ i) _ (hZ j)) (fun i => zero _ (altB Z hQ' _ (hZ i) _ (hZ i)))] at this
  have hpf : pfaffianFour A a b c d = pfaffianFour B a b c d := eq_of_sq_eq π hπ h2 this
    (by simp [pfaffianFour, red Z hQ', ha', hb', hc', hd']) (by simpa [pfaffianFour] using npf)
  simp only [pfaffianFour, two a ha' c hc' hac nac, two b hb' c hc' hbc nbc, two a ha' d hd' had nad,
    two b hb' d hd' hbd nbd, two c hc' d hd' hcd ncd] at hpf
  exact (hπ _ ncd).mul_right_cancel (by linear_combination hpf)

lemma minor_scale [DecidableEq ι] (A : ι → ι → R) (x y : ι → R) (J : Finset ι) :
    minor (fun a b => x a * y b * A a b) J = (∏ a ∈ J, x a * y a) * minor A J := by
  have : (Matrix.of fun a b : J => x a * y b * A a b) =
      Matrix.diagonal (fun a : J => x a) * (Matrix.of fun a b : J => A a b) * Matrix.diagonal (fun a : J => y a) := by
    ext a b; simp; ring
  rw [minor, this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_coe_sort J x, Finset.prod_coe_sort J y, Finset.prod_mul_distrib, minor]; ring

lemma HasNonvanishingRows.scale [DecidableEq ι] {ok : Finset ι → Prop} {A : ι → ι → k} (hA : HasNonvanishingRows ok A) (x y : ι → k)
    (hx : ∀ a, x a ≠ 0) (hy : ∀ a, y a ≠ 0) : HasNonvanishingRows ok fun a b => x a * y b * A a b := by
  intro Q hQ n a ha
  obtain ⟨q, h1, h2, h3⟩ := hA Q hQ n (fun i r => y r * a i r) fun i => by
    obtain ⟨r, hr, h⟩ := ha i; exact ⟨r, hr, mul_ne_zero (hy r) h⟩
  refine ⟨q, h1, h2, fun i => ?_⟩
  have := mul_ne_zero (hx q) (h3 i)
  rw [Finset.mul_sum] at this
  intro h; apply this; rw [← h]; exact Finset.sum_congr rfl fun r _ => by ring

lemma sign_mul_self (e : ℤˣ) : ((e : ℤ) : R) * ((e : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

theorem rigid_signs [DecidableEq ι] (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x) (h2 : (2 : k) ≠ 0)
    {ok : Finset ι → Prop} {A B : ι → ι → R} (e : ℤˣ) (d : ι → ℤˣ) (rich : HasNonvanishingRows ok fun a b => π (B a b))
    (weylNumeratorGL : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, A b a = -A a b)
    (altB : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, B b a = -B a b)
    (red : ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, π (A a b) = (e : ℤ) * (d a : ℤ) * (d b : ℤ) * π (B a b))
    (min : ∀ Q, ok Q → ∀ J ⊆ Q, minor A J = minor B J) :
    ∀ Q, ok Q → ∀ a ∈ Q, ∀ b ∈ Q, A a b = (e : ℤ) * (d a : ℤ) * (d b : ℤ) * B a b := by
  have ne : ∀ e : ℤˣ, ((e : ℤ) : k) ≠ 0 := fun e => left_ne_zero_of_mul_eq_one (sign_mul_self e)
  refine rigid π hπ h2 (B := fun a b => (e : ℤ) * (d a : ℤ) * (d b : ℤ) * B a b) ?_ weylNumeratorGL ?_ ?_ ?_
  · simpa using rich.scale (fun a => (e : ℤ) * (d a : ℤ)) (fun a => (d a : ℤ))
      (fun a => mul_ne_zero (ne _) (ne _)) fun a => ne _
  · intro Q hQ a ha b hb; rw [altB Q hQ a ha b hb]; ring
  · simpa using red
  · rintro Q hQ J hJ ⟨n, hn⟩
    rw [minor_scale, min Q hQ J hJ]
    simp only [mul_assoc, sign_mul_self, mul_one, Finset.prod_const, hn]
    rw [pow_add, ← mul_pow, sign_mul_self, one_pow, one_mul]

end ArtinSoluble.AltRigid
