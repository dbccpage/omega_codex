import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangCurveFunctions
import Mathlib.RingTheory.AdjoinRoot

namespace Grand.Twisted
open Polynomial Finset Mirror
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] {p D N n m d : ℕ} [q : Fact p.Prime]

variable (D) in
def teich (a : ZMod p) : ℤ := Mirror.lift p (D + 1) 0 a.val

theorem teich_eq (a : ZMod p) : (teich D a : A) = component p (D + 1) a.val 0 0 := by
  rw [teich, ← eq_intCast (Int.castRingHom A), map_lift]; simp [component, -ZMod.natCast_val]

variable (A D) in
def scalar (S : ZMod p → ℕ) : A[X] := ∏ c, (X - C (teich D c : A)) ^ S c

theorem monic_scalar (S : ZMod p → ℕ) : (scalar A D S).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem scalar_add (S T : ZMod p → ℕ) : scalar A D (S + T) = scalar A D S * scalar A D T := by simp [scalar, pow_add, prod_mul_distrib]

theorem natDegree_scalar [Nontrivial A] (S : ZMod p → ℕ) : (scalar A D S).natDegree = ∑ c, S c := by
  rw [scalar, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]

theorem tame_of_zero {c δ x : A} (h : x ∈ tame p c 0 n) : x ∈ tame p c δ n := by
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨m, _ | i, n, l, rfl⟩
  exacts [by simpa using monomial_mem_tame (c := c) (δ := δ) m 0 n l, by simp]

theorem exists_tame_div {c δ x : A} {a : ℤ} (φ : A →+* A) (e : φ c = a) (f : φ δ = δ) (h : x ∈ tame p c δ 1) : ∃ g ∈ tame p c δ 0, x - φ x = (c - a) * g := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m, i, n, l, rfl⟩ := h
    refine ⟨∑ j ∈ range n, (a ^ (n - 1 - j) : ℤ) * (p ^ m * c ^ j * δ ^ i), sum_mem fun j h => intCast_mul_mem_tame _ (monomial_mem_tame _ _ _ (by grind)), ?_⟩
    simp only [map_mul, map_pow, map_natCast, e, f, ← sub_mul, ← mul_sub]
    simp only [← geom_sum₂_mul c a, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ h k => obtain ⟨g, m, h⟩ := h; obtain ⟨g', m', k⟩ := k; exact ⟨_, add_mem m m', by rw [map_add]; linear_combination h + k⟩
  | smul n x _ h => obtain ⟨g, m, h⟩ := h; exact ⟨_, Submodule.smul_mem _ n m, by rw [map_zsmul, ← smul_sub, h, mul_smul_comm]⟩

variable (p) in
def IsSlopes (f : A[X]) : Prop := ∀ (B : Type) [CommRing B] (φ : A[X] →+* B), IsUnit (φ (X ^ p - X)) → IsUnit (φ f)

variable (A n) in
def ordinate (b : ZMod p × ZMod p) : A[X] := branch p n b.1.val b.2.val X 0

variable (A n) in
def series (b : ZMod p × ZMod p) : A[X][X] := branch p n b.1.val b.2.val (C X) X

theorem coeff_series (b : ZMod p × ZMod p) : (series A n b).coeff 0 = ordinate A n b := by
  rw [← constantCoeff_apply, series, map_branch]; simp [ordinate, -ZMod.natCast_val]

theorem isNilpotent_intCast (h : (p : A) ^ D = 0) {a : ℤ} (z : (a : ZMod p) = 0) : IsNilpotent (a : A) := by
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 z
  exact ⟨D, by simp [mul_pow, h]⟩

variable (h : (p : A) ^ D = 0)
include h

omit q in
theorem killed_map (φ : A →+* B) : (p : B) ^ D = 0 := by simpa using congr(φ $h)

theorem teich_pow (a : ZMod p) : (teich D a : A) ^ p = teich D a := by
  simpa only [← teich_eq, mul_zero, sub_eq_zero] using component_root (m := 1) (k := a.val) (c := (0 : A)) (x := 0) q.1 h (by simp [q.1.ne_zero]) le_rfl

theorem teich_sub (a : ZMod p) : IsNilpotent ((teich D a : A) - (a.val : ℤ)) :=
  teich_eq (A := A) a ▸ isNilpotent_component_sub q.1 ⟨D, h⟩ (by simp [q.1.ne_zero])

theorem coprime_teich : Pairwise fun a b : ZMod p => IsCoprime (X - C (teich D a : A)) (X - C (teich D b : A)) := fun a b n => isCoprime_X_sub_C_of_isUnit_sub <| by
  convert ((Commute.all ..).isNilpotent_sub (teich_sub h a) (teich_sub h b)).isUnit_add_left_of_commute
    (isUnit_intCast ⟨D, h⟩ (a := a.val - b.val) (by simpa [sub_eq_zero])) (.all ..) using 1
  rw [Int.cast_sub]; ring

theorem scalar_const (m : ℕ) : scalar A D (fun _ : ZMod p => m) = (X ^ p - X) ^ m := by
  nontriviality A
  suffices scalar A D (fun _ : ZMod p => 1) = X ^ p - X by rw [← this]; simp [scalar, prod_pow]
  have := q.1.one_lt
  refine (eq_of_monic_of_dvd_of_natDegree_le (monic_scalar _) (monic_X_pow_sub (by simpa)) (Fintype.prod_dvd_of_coprime (fun _ _ n => (coprime_teich h n).pow)
    fun c => ?_) ?_).symm
  · rw [pow_one, dvd_iff_isRoot]; simp [teich_pow h]
  · grw [natDegree_sub_le, natDegree_scalar]; simpa using this.le

theorem branch_teich (l : D < n) (j k c : ZMod p) (δ : A) : branch p n j.val k.val (teich D c : A) δ = teich D (k - c * j) := by
  refine root_unique q.1 ⟨D, h⟩ ?_ (by rw [branch_root (m := 1) q.1 h _ l] <;> simp [teich_pow h])
  have a := isNilpotent_branch_sub (n := n) (a := j.val) (k := k.val) (c := (teich D c : A)) (δ := δ) q.1 ⟨D, h⟩ (by simp [teich_pow h])
  have b := isNilpotent_intCast h (a := k.val - c.val * j.val - (k - c * j).val) (by simp)
  have t := teich_sub h
  simp only [← mem_nilradical] at a b t ⊢
  convert sub_mem (sub_mem (add_mem a b) (t (k - c * j))) (Ideal.mul_mem_right ((j.val : ℤ) : A) _ (t c)) using 1
  simp only [Int.cast_sub, Int.cast_mul]; ring

theorem isSlopes_scalar (S : ZMod p → ℕ) : IsSlopes p (scalar A D S) := fun _ _ φ u => isUnit_of_dvd_unit
  (map_dvd φ (show _ ∣ scalar A D fun _ : ZMod p => univ.sup S from prod_dvd_prod_of_dvd _ _ fun c m => pow_dvd_pow _ (le_sup m)))
  (by rw [scalar_const h, map_pow]; exact u.pow _)

theorem exists_series (l : D < n) (e : ZMod p × ZMod p → ℕ) (b : ZMod p × ZMod p) (z : ∀ k, e (b.1, k) = 0) :
    ∃ g ∈ tame p (C X : A[X][X]) X 0, IsSlopes p (g.coeff 0) ∧
    ∏ a, (series A n b - C (ordinate A n a)) ^ e a = C (scalar A D fun c => ∑ j, e (j, b.2 + c * (j - b.1))) * g := by
  have (j c : ZMod p) : ∃ g ∈ tame p (C X : A[X][X]) X 0, series A n b - C (ordinate A n (j, b.2 + c * (j - b.1))) = C (X - C (teich D c : A)) * g := by
    have := exists_tame_div (mapRingHom (compRingHom (teich D c : A[X]))) (a := teich D c) (by simp) (by simp) (sub_mem
      (branch_mem_tame (n := n) (a := b.1.val) (k := b.2.val) (c := C X) (δ := X) q.1) (tame_of_zero (branch_mem_tame (n := n) (a := j.val) (k := (b.2 + c * (j - b.1)).val) q.1)))
    rw [map_sub, map_branch, map_branch, show mapRingHom (compRingHom (teich D c : A[X])) (C X) = teich D c by simp, branch_teich (killed_map h (C.comp C)) l,
      branch_teich (killed_map h (C.comp C)) l, show b.2 + c * (j - b.1) - c * j = b.2 - c * b.1 by ring] at this
    simpa [series, ordinate, -ZMod.natCast_val] using this
  choose g t f using this
  refine ⟨∏ j, ∏ c, g j c ^ e (j, b.2 + c * (j - b.1)), ?_, fun B _ φ u => ?_, ?_⟩
  · have (g : ZMod p → A[X][X]) := prod_induction (s := univ) g (· ∈ tame p (C X : A[X][X]) X 0) (fun _ _ a b => tame_mono (tame_mul a b) le_rfl)
      (by simpa using intCast_mem_tame (A := A[X][X]) 1)
    exact this _ fun j _ => this _ fun c _ => tame_mono (tame_pow (t j c) _) (mul_zero _).le
  · simp only [← constantCoeff_apply, map_prod, map_pow, IsUnit.prod_univ_iff]
    intro j c
    obtain rfl | ne := eq_or_ne j b.1
    · simp [z]
    have k := killed_map h (φ.comp C)
    have a (b : ZMod p × ZMod p) := isNilpotent_branch_sub (n := n) (a := b.1.val) (k := b.2.val) (c := φ X) (δ := 0) q.1 ⟨D, k⟩ (by simp)
    have i := isNilpotent_intCast k (a := b.2.val + c.val * (j.val - b.1.val) - (b.2 + c * (j - b.1)).val) (by simp)
    have t := teich_sub k c
    simp only [← mem_nilradical] at a i t
    refine (isUnit_of_mul_isUnit_right (x := φ (constantCoeff (C (X - C (teich D c : A))))) ?_).pow _
    rw [← map_mul, ← map_mul, ← f]
    convert (mem_nilradical.1 (add_mem (add_mem (sub_mem (a b) (a (j, b.2 + c * (j - b.1)))) i) (Ideal.mul_mem_left _ ((j.val - b.1.val : ℤ) : B) t))).isUnit_add_left_of_commute
      ((isUnit_intCast ⟨D, k⟩ (a := j.val - b.1.val) (by simpa [sub_eq_zero])).mul (isSlopes_scalar h (Pi.single c 1) B φ u)) (.all ..) using 1
    simp [coeff_series, ordinate, scalar, Pi.single_apply, -ZMod.natCast_val, -map_branch]; simp only [map_branch, map_zero]; ring
  rw [show scalar A D _ = ∏ j, ∏ c, (X - C (teich D c : A)) ^ e (j, b.2 + c * (j - b.1)) by rw [prod_comm]; simp [scalar, prod_pow_eq_pow_sum]]
  simp only [map_prod, map_pow, ← prod_mul_distrib, ← mul_pow, ← f, Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  obtain rfl | ne := eq_or_ne j b.1
  exacts [by simp [z], (((Equiv.mulRight₀ _ (sub_ne_zero.2 ne)).trans (.addLeft b.2)).prod_comp _).symm]

section
variable (φ : A[X] →+* B) {x z : B} (r : z ^ p - z = φ (X - X ^ p) * x) (e : ZMod p × ZMod p → ℕ)
include r

theorem pow_dvd_equation (l : D < n) {c : ZMod p} (le : ∀ k, m ≤ ∑ j, e (j, k + c * j)) :
    φ (X - C (teich D c : A)) ^ m ∣ ∏ a, (z - φ (ordinate A n a)) ^ e a := by
  let I := Ideal.span {φ (X - C (teich D c : A))}
  have root {f : A[X]} (h : f.eval (teich D c : A) = 0) : φ f ∈ I := Ideal.mem_span_singleton.2 (map_dvd φ (dvd_iff_isRoot.2 h))
  have (s : Finset (ZMod p)) : ∏ k ∈ s, (Ideal.span {z - teich D k} ⊔ I) ≤ Ideal.span {∏ k ∈ s, (z - teich D k)} ⊔ I := by
    induction s using cons_induction with
    | empty => simp
    | cons k s _ i =>
      grw [prod_cons, prod_cons, i, Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
      exact sup_le (sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _) (Ideal.mul_le_inf.trans (inf_le_left.trans le_sup_right))
  have w : ∏ k : ZMod p, (z - teich D k) = z ^ p - z := by simpa [scalar, eval_prod] using congr(eval z $(scalar_const (killed_map h (φ.comp C)) 1))
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, Fintype.prod_prod_type]
  refine Ideal.pow_right_mono ((this univ).trans (sup_le ((Ideal.span_singleton_le_iff_mem _).2 (w ▸ r ▸ I.mul_mem_right x (root (by simp [teich_pow h])))) le_rfl)) m ?_
  rw [prod_congr rfl fun j _ => (Equiv.prod_comp (.addRight (c * j)) _).symm, prod_comm, ← prod_pow]
  refine Ideal.prod_mem_prod fun k _ => Ideal.pow_le_pow_right (le k) ?_
  rw [← prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow ?_ _
  simpa using Submodule.add_mem_sup (Ideal.mem_span_singleton_self (z - teich D k)) (root (f := teich D k - ordinate A n (j, k + c * j)) (by
    rw [← coe_evalRingHom, map_sub, ordinate, map_branch, coe_evalRingHom, eval_X, branch_teich h l]; simp))

theorem exists_coeffs {i l : ℕ} (lt : ∑ a, e a + i + p * l < p * N) : ∃ f : ZMod p × Fin N → A[X], (∀ v, (f v).natDegree ≤ ∑ a, e a + i + p * D) ∧
    ∑ v, φ (f v) * (z ^ v.1.val * x ^ v.2.1) = (∏ a, (z - φ (ordinate A n a)) ^ e a) * (z ^ i * x ^ l) := by
  generalize eE : ∑ a, e a + i = E
  let Good (F : B) := ∃ f : ZMod p × Fin N → A[X], (∀ v, (f v).natDegree ≤ E + p * D) ∧ ∑ v, φ (f v) * (z ^ v.1.val * x ^ v.2.1) = F
  have add {F G H} : Good F → Good G → F + G = H → Good H := fun ⟨f, a, b⟩ ⟨g, c, d⟩ e =>
    ⟨f + g, fun v => natDegree_add_le_of_degree_le (a v) (c v), by simp [add_mul, sum_add_distrib, b, d, e]⟩
  have two := q.1.two_le
  suffices ∀ (s : Finset (Σ a, Fin (e a))) j l t k, C t ∈ tame p (C X : A[X][X]) X k → #s + j + k ≤ E → #s + j + p * l < p * N →
      Good ((∏ a ∈ s, (z - φ (ordinate A n a.1))) * (φ t * (z ^ j * x ^ l))) by
    simpa [Good, Fintype.prod_sigma] using this univ i l 1 0 (pow_mem_tame (n := 0) le_rfl) (by simp [eE]) (by simpa)
  intro s j
  induction s using cons_induction generalizing j with
  | cons a s _ ih =>
    rw [card_cons, prod_cons]
    refine fun l t k m u w => add (ih (j + 1) l t k m (by omega) (by omega)) (ih j l (t * -ordinate A n a.1) (k + 1) ?_ (by omega) (by omega)) (by simp; ring)
    rw [map_mul, map_neg, ordinate, map_branch, map_zero]
    exact tame_mul m (neg_mem (tame_of_zero (branch_mem_tame q.1)))
  | empty =>
  simp only [card_empty, prod_empty, one_mul, zero_add]
  induction j using Nat.strong_induction_on with | _ j ih =>
  intro l t k m u w
  obtain c | c := lt_or_ge j p
  · refine ⟨Pi.single (j, ⟨l, by nlinarith⟩) t, fun v => ?_, by simp [Pi.single_apply, apply_ite φ, Nat.mod_eq_of_lt c]⟩
    have := natDegree_coeff_of_tame h m 0
    rw [Pi.single_apply]; split <;> simp at this ⊢; omega
  obtain ⟨j, rfl⟩ := exists_add_of_le c
  refine add (ih (j + 1) (by omega) l t k m (by omega) (by omega)) (ih j (by omega) (l + 1) (t * (X - X ^ p)) (k + p) ?_ (by omega) (by linarith))
    (by rw [map_mul]; linear_combination -(φ t * z ^ j * x ^ l) * r)
  simpa using tame_mul m (sub_mem (pow_mem_tame (n := 1) (e := p) (by omega)) (pow_mem_tame le_rfl))

end

theorem exists_equation (l : D < n) (e : ZMod p × ZMod p → ℕ) {S : ZMod p → ℕ} (le : ∀ c k, m ≤ S c + ∑ j, e (j, k + c * j)) {i j : ℕ}
    (lt : ∑ a, e a + i + p * j < p * N) : ∃ f : ZMod p × Fin N → A[X], (∀ v, (f v).natDegree ≤ ∑ c, S c + (∑ a, e a + i + p * D) - p * m) ∧
      ∀ (B : Type) [CommRing B] (φ : A[X] →+* B) x z, z ^ p - z = φ (X - X ^ p) * x → φ ((X ^ p - X) ^ m) * ∑ v, φ (f v) * (z ^ v.1.val * x ^ v.2.1) =
        φ (scalar A D S) * ((∏ a, (z - φ (ordinate A n a)) ^ e a) * (z ^ i * x ^ j)) := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, by simp, fun B _ φ _ _ _ => φ.codomain_trivial.elim ..⟩
  have two := q.1.one_lt
  let L : A[X][X][X] := X ^ p - (X + C (C (X - X ^ p) * X))
  have low : (X + C (C (X - X ^ p) * X) : A[X][X][X]).degree < p := by rw [degree_X_add_C]; simpa
  have mL : L.Monic := monic_X_pow_sub low
  let ψ := (AdjoinRoot.of L).comp C
  have r : AdjoinRoot.root L ^ p - .root L = ψ (X - X ^ p) * AdjoinRoot.of L X := by
    simpa only [L, map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← sub_sub, sub_eq_zero, ψ, RingHom.comp_apply] using AdjoinRoot.mk_self (f := L)
  obtain ⟨f, deg, eq⟩ := exists_coeffs (n := n) h ψ r e lt
  have dvd v : scalar A D (fun _ : ZMod p => m) ∣ scalar A D S * f v := Fintype.prod_dvd_of_coprime (fun _ _ n => (coprime_teich h n).pow) fun c => by
    refine (pow_dvd_pow _ (le_add_tsub (b := S c))).trans ((pow_add ..).dvd.trans (mul_dvd_mul (dvd_prod_of_mem (fun c => (X - C (teich D c : A)) ^ S c) (mem_univ c)) ?_))
    obtain ⟨g, k⟩ := eq ▸ (pow_dvd_equation h ψ r e l (m := m - S c) fun k => tsub_le_iff_left.2 (le c k)).mul_right _
    have a t (g : AdjoinRoot L) : AdjoinRoot.modByMonicHom mL (AdjoinRoot.of L t * g) = C t * AdjoinRoot.modByMonicHom mL g := by
      rw [← smul_eq_C_mul, ← map_smul]; exact congrArg _ (Algebra.smul_def t g).symm
    have b (w : ZMod p) : AdjoinRoot.modByMonicHom mL (.root L ^ w.val) = X ^ w.val := by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff mL, degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow])]
      simpa [-ZMod.natCast_val] using w.val_lt
    replace k := congr(((AdjoinRoot.modByMonicHom mL $k).coeff v.1.val).coeff v.2)
    simp only [← map_pow, ψ, RingHom.comp_apply, mul_comm (AdjoinRoot.root L ^ _), map_sum, a, b, finsetSum_coeff, coeff_C_mul] at k
    rw [Fintype.sum_eq_single v fun w n => by simp [coeff_X_pow, apply_ite fun f : A[X][X] => f.coeff v.2, (ZMod.val_injective p).eq_iff, Fin.val_inj]; clear * - n; grind] at k
    exact ⟨_, Eq.trans (by simp) k⟩
  refine ⟨fun v => scalar A D S * f v /ₘ scalar A D fun _ : ZMod p => m, fun v => ?_, fun B _ φ x z r => ?_⟩
  · grw [natDegree_divByMonic _ (monic_scalar _), natDegree_mul_le, natDegree_scalar, natDegree_scalar, deg]; simp
  have := congr(AdjoinRoot.lift (eval₂RingHom φ x) z (by simpa [L, -map_sub, ← sub_sub, sub_eq_zero] using r) $eq)
  simp only [map_sum, map_mul, map_pow, map_prod, map_sub, ψ, RingHom.comp_apply, AdjoinRoot.lift_of, AdjoinRoot.lift_root, coe_eval₂RingHom, eval₂_C, eval₂_X] at this
  rw [← this, mul_sum, mul_sum, ← scalar_const h]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨g, k⟩ := dvd v
  simp only [← mul_assoc, ← map_mul, k, mul_divByMonic_cancel_left _ (monic_scalar _)]

end
end Grand.Twisted
