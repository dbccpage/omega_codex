import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Defs
namespace ArtinSoluble.L.Purity₂.GluingLines.MergingDegree
open Matrix Lin
variable {k K E A B σ m n q : Type} [Field k] [Field K] [Field E] [CommRing A] [CommRing B]
  [Fintype m] [Fintype n] [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq q] (r : m → σ) (c : n → σ)

def gs (κ : k →+* A) (G : Matrix n m A) (w : Matrix m n k) : A := (1 + w.map κ * G).det

@[simp] theorem detForm_zero (κ : k →+* A) (G : Matrix n m A) : gs κ G 0 = 1 := by simp [gs]

theorem map_detForm (φ : A →+* B) (κ : k →+* A) (G : Matrix n m A) (w) : φ (gs κ G w) = gs (φ.comp κ) (G.map φ) w := by
  rw [gs, φ.map_det, map_add, map_one, φ.mapMatrix_apply, Matrix.map_mul]; rfl

def be (κ : k →+* A) (G : Matrix n m A) (e : n → k) (φ : m → k) : A := ∑ b, (∑ a, κ (e a) * G a b) * κ (φ b)

theorem detForm_sum_vecMulVec (κ : k →+* A) (G : Matrix n m A) (φ : q → m → k) (e : q → n → k) :
    gs κ G (∑ i, vecMulVec (φ i) (e i)) = (1 + of fun i j => be κ G (e i) (φ j)).det := by
  rw [gs, show (∑ i, vecMulVec (φ i) (e i)).map κ = (of fun b j => κ (φ j b)) * of fun i a => κ (e i a) by
    ext; simp [Matrix.sum_apply, mul_apply, vecMulVec_apply], Matrix.mul_assoc, det_one_add_mul_comm]; rfl

def cp (f : Matrix m n k → A) (u v : Matrix m n k) : A := f 0 * f (u + v) - f u * f v

def dbl (φ φ' : Bool → m → k) (e e' : Bool → n → k) (f : Matrix m n k → A) : A :=
  let x i l := cp f (vecMulVec (φ i) (e l)) (vecMulVec (φ' l) (e' l))
  x true true * x false false - x true false * x false true

def Supp (s s' : σ) (φ φ' : Bool → m → k) (e e' : Bool → n → k) : Prop :=
  (∀ l i, (r i ≠ s → φ l i = 0) ∧ (r i ≠ s' → φ' l i = 0)) ∧ ∀ l j, (c j ≠ s → e l j = 0) ∧ (c j ≠ s' → e' l j = 0)

def Gen (f : Matrix m n k → A) : Prop := ∀ s s', s ≠ s' → ∃ φ φ' e e', dbl φ φ' e e' f ≠ 0 ∧ Supp r c s s' φ φ' e e'

def Two (G : Matrix n m A) : Prop := ∀ s s', s ≠ s' → ∃ a a' b b', c a = s' ∧ c a' = s' ∧ r b = s ∧ r b' = s ∧ G a b * G a' b' ≠ G a b' * G a' b

variable {r c}

theorem Supp.map {s s' φ φ' e e'} (h : Supp (k := k) r c s s' φ φ' e e') (j : A →+* B) {f : Matrix m n k → A} {g : Matrix m n k → B}
    (eq : ∀ w, Blk r c w → j (f w) = g w) : j (dbl φ φ' e e' f) = dbl φ φ' e e' g := by
  have bl {s} {φ : m → k} {e : n → k} (a : ∀ i, r i ≠ s → φ i = 0) (b : ∀ i, c i ≠ s → e i = 0) : Blk r c (vecMulVec φ e) :=
    fun i j ne => mul_eq_zero.2 ((ne.ne_or_ne s).imp (a i) (b j))
  have a (i l) := bl (fun x => (h.1 i x).1) fun x => (h.2 l x).1
  have b (i l) := bl (fun x => (h.1 i x).2) fun x => (h.2 l x).2
  simp only [dbl, cp, map_sub, map_mul, eq _ (a _ _), eq _ (b _ _), eq _ ((a _ _).add (b _ _)), eq 0 fun _ _ _ => rfl]

theorem gen_iff {j : A →+* B} (inj : Function.Injective j) {f : Matrix m n k → A} {g : Matrix m n k → B} (eq : ∀ w, Blk r c w → j (f w) = g w) :
    Gen r c f ↔ Gen r c g := forall₃_congr fun _ _ _ => exists₄_congr fun _ _ _ _ => and_congr_left fun h => by rw [← h.map j eq, map_ne_zero_iff j inj]

theorem two_of_gen {κ : k →+* A} {G : Matrix n m A} {x : A} (h : Gen r c fun w => x * gs κ G w) : Two r c G := fun s s' ne => by
  obtain ⟨φ, φ', e, e', h, z, z'⟩ := h s s' ne
  replace z (l i) := (z l i).1
  replace z' (l i) := (z' l i).2
  contrapose! h
  have key (φ φ' e e') : cp (fun w => x * gs κ G w) (vecMulVec φ e) (vecMulVec φ' e') = -x ^ 2 * be κ G e φ' * be κ G e' φ := by
    have one (φ e) : gs κ G (vecMulVec φ e) = 1 + be κ G e φ := by simpa using detForm_sum_vecMulVec κ G ![φ] ![e]
    have := detForm_sum_vecMulVec κ G ![φ, φ'] ![e, e']
    simp [det_fin_two] at this
    simp [cp, this, one]; ring
  have : be κ G (e' true) (φ true) * be κ G (e' false) (φ false) = be κ G (e' false) (φ true) * be κ G (e' true) (φ false) := by
    simp only [be, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    simp only [Finset.sum_mul _ _ (κ _), Finset.sum_mul_sum]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_).trans Finset.sum_comm
    by_cases h1 : c a = s'; swap; simp [z' _ _ h1]
    by_cases h2 : c a' = s'; swap; simp [z' _ _ h2]
    by_cases h3 : r b = s; swap; simp [z _ _ h3]
    by_cases h4 : r b' = s; swap; simp [z _ _ h4]
    linear_combination κ (e' true a) * κ (e' false a') * κ (φ true b) * κ (φ false b') * h a a' b b' h1 h2 h3 h4
  simp only [dbl, key]
  linear_combination x ^ 4 * be κ G (e true) (φ' true) * be κ G (e false) (φ' false) * this

theorem Two.one {G : Matrix n m A} (h : Two r c G) {s s'} (ne : s ≠ s') : ∃ a b, c a = s' ∧ r b = s ∧ G a b ≠ 0 := by
  obtain ⟨a, a', b, b', h1, -, h3, h4, h⟩ := h s s' ne
  contrapose! h; simp [h a b h1 h3, h a b' h1 h4]

theorem Two.scale {G H : Matrix n m K} (h : Two r c G) (d : σ → σ → K) (d0 : ∀ s s', d s s' ≠ 0) (e : ∀ a b, H a b = d (c a) (r b) * G a b) : Two r c H :=
  fun s s' ne => let ⟨a, a', b, b', h1, h2, h3, h4, h⟩ := h s s' ne
  ⟨a, a', b, b', h1, h2, h3, h4, by simpa [e, h1, h2, h3, h4, mul_mul_mul_comm _ (G _ _), d0] using h⟩

theorem rigid (i : K →+* A) (π : A →+* E) (κ : k →+* A) {G : Matrix n m A} (two : Two r c (G.map π)) (h : ∀ w, Blk r c w → gs κ G w ∈ i.range) :
    ∃ d e : σ → A, (∀ s, d s * e s = 1) ∧ ∀ a b, d (c a) * e (r b) * G a b ∈ i.range := by
  obtain em | ⟨⟨o⟩⟩ := isEmpty_or_nonempty σ
  · exact ⟨1, 1, by simp, fun a => em.elim (c a)⟩
  have inv {x} (m : x ∈ i.range) (ne : π x ≠ 0) : ∃ y ∈ i.range, x * y = 1 := by
    obtain ⟨x, rfl⟩ := m
    exact ⟨_, ⟨x⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at ne), map_one]⟩
  have inj {x} (m : x ∈ i.range) (z : π x = 0) : x = 0 := by obtain ⟨x, rfl⟩ := m; simp [(map_eq_zero (π.comp i)).1 z]
  generalize i.range = S at *
  have eq {x y} (m : x ∈ S) (e : y = x) : y ∈ S := e ▸ m
  have div {x y} (m : x ∈ S) (ne : π x ≠ 0) (h : y * x ∈ S) : y ∈ S := let ⟨z, m, e⟩ := inv m ne; eq (mul_mem h m) (by rw [mul_assoc, e, mul_one])
  have min {N} (a : Fin N → n) (b : Fin N → m) (e : ∀ i, c (a i) = r (b i)) : (1 + of fun i j => G (a i) (b j)).det ∈ S := by
    refine eq (h (∑ i, vecMulVec (Pi.single (b i) 1) (Pi.single (a i) 1)) fun x y ne => ?_) (by simp [detForm_sum_vecMulVec, be, Pi.single_apply, submatrix])
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [vecMulVec_apply, Pi.single_apply]; rintro rfl rfl; exact ne (e i).symm
  have m1 {a b} (e : c a = r b) : G a b ∈ S := by simpa using sub_mem (min ![a] ![b] (by simpa)) S.one_mem
  have p1 {a b} (e : c a = r b) := add_mem S.one_mem (m1 e)
  have m2 {a b a' b'} (e : c a = r b) (e' : c a' = r b') : G a b' * G a' b ∈ S :=
    eq (sub_mem (mul_mem (p1 e) (p1 e')) (min ![a, a'] ![b, b'] (by simp [e, e']))) (by simp [det_fin_two])
  have m3 {a b a' b' x y} (e : c a = r b) (e' : c a' = r b') (f : c x = r y) : G a b' * G a' y * G x b + G a y * G x b' * G a' b ∈ S :=
    eq (add_mem (sub_mem (min ![a, a', x] ![b, b', y] (by simp [Fin.forall_fin_succ, e, e', f])) (mul_mem (mul_mem (p1 e) (p1 e')) (p1 f)))
      (add_mem (add_mem (mul_mem (p1 e) (m2 e' f)) (mul_mem (p1 e') (m2 e f))) (mul_mem (p1 f) (m2 e e')))) (by simp [det_fin_three]; ring)
  have (s : σ) : ∃ d e : A, d * e = 1 ∧ (s = o → d = 1 ∧ e = 1) ∧ (∀ a b, c a = o → r b = s → e * G a b ∈ S) ∧ ∀ a b, c a = s → r b = o → d * G a b ∈ S := by
    by_cases ne : s = o
    · exact ⟨1, 1, by simpa [ne] using fun a b x y => m1 (x.trans y.symm)⟩
    obtain ⟨a, b, h1, h2, h3⟩ := two.one ne
    obtain ⟨a', b', k1, k2, k3⟩ := two.one (Ne.symm ne)
    obtain ⟨y, m, e⟩ := inv (m2 (h1.trans k2.symm) (k1.trans h2.symm)) ((map_mul ..).trans_ne (mul_ne_zero h3 k3))
    exact ⟨G a b, G a' b' * y, by rw [← e, mul_assoc], (ne · |>.elim), fun _ _ u v => eq (mul_mem (m2 (u.trans k2.symm) (k1.trans v.symm)) m) (by ring),
      fun _ _ u v => m2 (h1.trans v.symm) (u.trans h2.symm)⟩
  choose d e de one row col using this
  refine ⟨d, e, de, fun a b => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix n m A, ∀ a b, H a b = d (c a) * e (r b) * G a b := ⟨_, fun _ _ => rfl⟩
  replace row {a} (h : c a = o) (b) : H a b ∈ S := by simpa [hH, h, one o rfl] using row _ a b h rfl
  replace col {b} (h : r b = o) (a) : H a b ∈ S := by simpa [hH, h, one o rfl] using col _ a b rfl h
  replace two : Two r c (H.map π) := two.scale (fun s s' => π (d s * e s')) (fun s s' =>
    (((isUnit_iff_exists_inv.2 ⟨_, de s⟩).mul (isUnit_iff_exists_inv'.2 ⟨_, de s'⟩)).map π).ne_zero) (by simp [hH])
  replace m3 {a b a' b' x y} (u : c a = r b) (v : c a' = r b') (w : c x = r y) : H a b' * H a' y * H x b + H a y * H x b' * H a' b ∈ S :=
    have un (b) := eq S.one_mem (de (r b))
    eq (mul_mem (mul_mem (un b) (un b')) (mul_mem (un y) (m3 u v w))) (by simp only [hH, u, v, w]; ring)
  rw [← hH]
  by_cases ha : c a = o; exact row ha b
  by_cases hb : r b = o; exact col hb a
  obtain ⟨x, y, hx, hy, ne⟩ := two.one (Ne.symm hb)
  refine div (col hy x) ne ?_
  have cub {u v} (hu : c u = o) (hv : r v = c a) := m3 (hu.trans hy.symm) hv.symm hx
  by_contra out
  obtain ⟨u, u', v, v', hu, hu', hv, hv', ne⟩ := two _ _ ha
  have z {v} (hv : r v = c a) : π (H u v * H u' b - H u' v * H u b) = 0 := by_contra fun ne => out <|
    div (sub_mem (mul_mem (row hu v) (row hu' b)) (mul_mem (row hu' v) (row hu b))) ne
      (eq (sub_mem (mul_mem (cub hu hv) (row hu' b)) (mul_mem (cub hu' hv) (row hu b))) (by ring))
  simp only [map_sub, map_mul, map_apply] at z ne
  have z1 : π (H u b) = 0 := mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination π (H u v') * z hv - π (H u v) * z hv')
  replace z1 : H u b = 0 := inj (row hu b) z1
  have z {v} (hv : r v = c a) : π (H u v) = 0 := by_contra fun ne => out (div (row hu v) ne (eq (cub hu hv) (by rw [z1]; ring)))
  simp [z hv, z hv'] at ne

open Filter in
theorem exists_gen [Infinite k] [Fintype σ] (κ : k →+* E) (G : Matrix n m E) (x : E) (h : ∀ s s', s ≠ s' → ∃ w φ φ' e e', Blk r c w ∧
    dbl φ φ' e e' (fun u => x * gs κ G (w + u)) ≠ 0 ∧ Supp r c s s' φ φ' e e') :
    ∃ w, Blk r c w ∧ gs κ G w ≠ 0 ∧ Gen r c fun u => x * gs κ G (w + u) := by
  classical
  choose w φ φ' e e' bl ne z using fun s : {s : σ × σ // s.1 ≠ s.2} => h _ _ s.2
  have ev (f : k → E) (t) (ne : f t ≠ 0) (P : Polynomial E) (e : ∀ t, P.eval (κ t) = f t) : ∀ᶠ t in cofinite, f t ≠ 0 := by
    simp only [← e] at ne ⊢
    exact κ.injective.tendsto_cofinite (P.finite_setOf_isRoot (by rintro rfl; simp at ne)).compl_mem_cofinite
  suffices ∀ S : Finset _, ∃ w, Blk r c w ∧ gs κ G w ≠ 0 ∧ ∀ s ∈ S, dbl (φ s) (φ' s) (e s) (e' s) (fun u => x * gs κ G (w + u)) ≠ 0 from
    (this .univ).imp fun w h => ⟨h.1, h.2.1, fun s s' ne => ⟨_, _, _, _, h.2.2 ⟨(s, s'), ne⟩ (Finset.mem_univ _), z ⟨(s, s'), ne⟩⟩⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp [Blk]⟩
  | insert s S _ ih =>
    obtain ⟨v, b, n1, n2⟩ := ih
    have (u : Matrix m n k) : ∃ P : Polynomial E, ∀ t, P.eval (κ t) = gs κ G (v + t • (w s - v) + u) :=
      have : Infinite E := .of_injective _ κ.injective
      ((IsForm.det 1 G).line ((v + u).map κ) ((w s - v).map κ)).imp fun P h t => by rw [h, one_mul, gs]; congr 3; ext; simp; ring
    choose P hP using this
    have a (i t ne) := ev (fun t => dbl (φ i) (φ' i) (e i) (e' i) fun u => x * gs κ G (v + t • (w s - v) + u)) t ne
      (dbl (φ i) (φ' i) (e i) (e' i) fun u => .C x * P u) (by simp [dbl, cp, hP])
    obtain ⟨t, h1, h2⟩ := ((ev _ 0 (by simpa) _ (hP 0)).and ((a s 1 (by simpa using ne s)).and
      ((eventually_all_finset S).2 fun i m => a i 0 (by simpa using n2 i m)))).exists
    exact ⟨_, b.add (((bl s).sub b).smul t), by simpa using h1, (Finset.forall_mem_insert ..).2 h2⟩

end ArtinSoluble.L.Purity₂.GluingLines.MergingDegree
