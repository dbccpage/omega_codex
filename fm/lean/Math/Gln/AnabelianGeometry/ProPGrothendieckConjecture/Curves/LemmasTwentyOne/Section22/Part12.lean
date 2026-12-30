import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Polynomial Finset
variable {K F : Type} [Field K] [CommRing F] [Algebra K F] {r : ℕ} (O : Subring K) (x y : F) (γ : Fin r → F)
def shR (q : ℕ) (n : Fin r → ℕ) : Submodule O F := .span O {a | (∃ l i, i ≤ n l ∧ i ≤ q ∧ a = γ l ^ i) ∨ (∃ i, 2 * i ≤ q ∧ a = x ^ i) ∨ ∃ i, 2 * i + 3 ≤ q ∧ a = x ^ i * y}
def shL : Prop := (∀ i j, i ≠ j → ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * γ j = x + a 0 • γ i + a 1 • γ j + a 2 • 1) ∧ (∀ i, ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * x = y + a 0 • x + a 1 • γ i + a 2 • 1) ∧
  (∀ i, ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * y = x ^ 2 + a 0 • y + a 1 • x + a 2 • γ i + a 3 • 1) ∧ ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ y * y = x ^ 3 + a 0 • x ^ 2 + a 1 • x + a 2 • 1
variable {O x y γ} {q q' : ℕ} {n n' : Fin r → ℕ}
theorem smul_mem_of_mem_subring {T : Submodule O F} {a : K} (h : a ∈ O) {v : F} (m : v ∈ T) : a • v ∈ T := T.smul_mem ⟨a, h⟩ m
theorem sh_g {l i} (a : i ≤ n l) (b : i ≤ q) : γ l ^ i ∈ shR O x y γ q n := Submodule.subset_span (.inl ⟨l, i, a, b, rfl⟩)
theorem sh_x {i} (b : 2 * i ≤ q) : x ^ i ∈ shR O x y γ q n := Submodule.subset_span (.inr (.inl ⟨i, b, rfl⟩))
theorem sh_y {i} (b : 2 * i + 3 ≤ q) : x ^ i * y ∈ shR O x y γ q n := Submodule.subset_span (.inr (.inr ⟨i, b, rfl⟩))
theorem sh_ind {P : F → Prop} (g1 : ∀ l i, i ≤ n l → i ≤ q → P (γ l ^ i)) (g2 : ∀ i, 2 * i ≤ q → P (x ^ i)) (g3 : ∀ i, 2 * i + 3 ≤ q → P (x ^ i * y)) (ad : ∀ a b, P a → P b → P (a + b)) (sm : ∀ c ∈ O, ∀ a, P a → P (c • a))
    {a} (h : a ∈ shR O x y γ q n) : P a := by
  induction h using Submodule.span_induction with
  | mem a h => obtain ⟨l, i, a, b, rfl⟩ | ⟨i, a, rfl⟩ | ⟨i, a, rfl⟩ := h; exacts [g1 l i a b, g2 i a, g3 i a]
  | zero => simpa using sm 0 O.zero_mem _ (g2 0 (by omega))
  | add a b _ _ c d => exact ad a b c d
  | smul c a _ d => exact sm c c.2 a d
theorem mul_mem_of_mem_poleFiltration {T : Submodule O F} {g : F} (g1 : ∀ l i, i ≤ n l → i ≤ q → g * γ l ^ i ∈ T) (g2 : ∀ i, 2 * i ≤ q → g * x ^ i ∈ T) (g3 : ∀ i, 2 * i + 3 ≤ q → g * (x ^ i * y) ∈ T) {a} (h : a ∈ shR O x y γ q n) : g * a ∈ T :=
  sh_ind (P := fun a => g * a ∈ T) g1 g2 g3 (fun a b c d => mul_add g a b ▸ add_mem c d) (fun c m a d => (mul_smul_comm c g a).symm ▸ smul_mem_of_mem_subring m d) h
theorem poleFiltration_mono {a} (h : a ∈ shR O x y γ q n) (b : q ≤ q') (c : ∀ l, n l ≤ n' l) : a ∈ shR O x y γ q' n' :=
  sh_ind (P := fun a => a ∈ shR O x y γ q' n') (fun l _ d e => sh_g (d.trans (c l)) (e.trans b)) (fun _ d => sh_x (d.trans b)) (fun _ d => sh_y (d.trans b)) (fun _ _ => add_mem) (fun _ m _ => smul_mem_of_mem_subring m) h
section
variable (L : shL O x y γ)
include L
theorem x_mul_y_mul_mem_poleFiltration (N : ℕ) : ∀ q (n : Fin r → ℕ), (∀ l, n l ≤ N) → ∀ a ∈ shR O x y γ q n, x * a ∈ shR O x y γ (q + 2) n ∧ y * a ∈ shR O x y γ (q + 3) n := by
  have k : ∀ q (n : Fin r → ℕ), (∀ l i, i + 1 ≤ n l → i + 1 ≤ q → x * γ l ^ (i + 1) ∈ shR O x y γ (q + 2) n ∧ y * γ l ^ (i + 1) ∈ shR O x y γ (q + 3) n) →
      ∀ a ∈ shR O x y γ q n, x * a ∈ shR O x y γ (q + 2) n ∧ y * a ∈ shR O x y γ (q + 3) n := fun q n h a m => by
    refine ⟨mul_mem_of_mem_poleFiltration ?_ (fun i b => pow_succ' x i ▸ sh_x (by omega)) (fun i b => by rw [← mul_assoc, ← pow_succ']; exact sh_y (by omega)) m,
      mul_mem_of_mem_poleFiltration ?_ (fun i b => mul_comm y _ ▸ sh_y (by omega)) (fun i b => ?_) m⟩
    · rintro l (_ | i) b c
      exacts [by simpa using sh_x (i := 1) (by omega), (h l i b c).1]
    · rintro l (_ | i) b c
      exacts [by simpa using sh_y (i := 0) (by omega), (h l i b c).2]
    obtain ⟨c, d, e⟩ := L.2.2.2
    rw [mul_left_comm, e]
    simp only [mul_add, mul_smul_comm, ← pow_add, ← pow_succ, mul_one]
    exact add_mem (add_mem (add_mem (sh_x (by omega)) (smul_mem_of_mem_subring (d _) (sh_x (by omega)))) (smul_mem_of_mem_subring (d _) (sh_x (by omega)))) (smul_mem_of_mem_subring (d _) (sh_x (by omega)))
  induction N with
  | zero => exact fun q n h => k q n fun l i a _ => by have := h l; omega
  | succ N ih =>
    refine fun q n h => k q n fun l i a b => ?_
    have u := fun q => ih q (fun l => min (n l) N) fun _ => min_le_right _ _
    obtain ⟨x1, y1⟩ := u i _ (sh_g (l := l) (by have := h l; omega) le_rfl)
    have x2 := (u _ _ x1).1
    have v : ∀ l, min (n l) N ≤ n l := fun _ => min_le_left _ _
    obtain ⟨c, d, e⟩ := L.2.1 l
    obtain ⟨c', d', e'⟩ := L.2.2.1 l
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_comm x, mul_comm y, e, e']
    simp only [add_mul, smul_mul_assoc, ← pow_succ' (γ l), one_mul, sq, mul_assoc]
    exact ⟨add_mem (add_mem (add_mem (poleFiltration_mono y1 (by omega) v) (smul_mem_of_mem_subring (d _) (poleFiltration_mono x1 (by omega) v))) (smul_mem_of_mem_subring (d _) (sh_g a (by omega)))) (smul_mem_of_mem_subring (d _) (sh_g (by omega) (by omega))),
      add_mem (add_mem (add_mem (add_mem (poleFiltration_mono x2 (by omega) v) (smul_mem_of_mem_subring (d' _) (poleFiltration_mono y1 (by omega) v))) (smul_mem_of_mem_subring (d' _) (poleFiltration_mono x1 (by omega) v))) (smul_mem_of_mem_subring (d' _) (sh_g a (by omega)))) (smul_mem_of_mem_subring (d' _) (sh_g (by omega) (by omega)))⟩
theorem sh_xy {a} (h : a ∈ shR O x y γ q n) : x * a ∈ shR O x y γ (q + 2) n ∧ y * a ∈ shR O x y γ (q + 3) n := x_mul_y_mul_mem_poleFiltration L (univ.sup n) q n (fun l => le_sup (mem_univ l)) a h
theorem x_pow_mul_mem_poleFiltration {a} (h : a ∈ shR O x y γ q n) (i : ℕ) : x ^ i * a ∈ shR O x y γ (q + 2 * i) n := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ', mul_assoc]; exact (sh_xy L ih).1
theorem sh_g1 (j : Fin r) (c : ∀ l, n l ≤ n' l) (d : n j < n' j) {a} (h : a ∈ shR O x y γ q n) : γ j * a ∈ shR O x y γ (q + 1) n' := by
  have g : γ j ∈ shR O x y γ 1 n' := by simpa using sh_g (l := j) (i := 1) (by omega) le_rfl
  refine mul_mem_of_mem_poleFiltration (fun l i a b => ?_) (fun i b => mul_comm _ (γ j) ▸ poleFiltration_mono (x_pow_mul_mem_poleFiltration L g i) (by omega) fun _ => le_rfl) (fun i b => ?_) h
  · obtain rfl | o := eq_or_ne j l
    · exact pow_succ' (γ j) i ▸ sh_g (by omega) (by omega)
    have := c l
    induction i with
    | zero => simpa using poleFiltration_mono g (by omega) fun _ => le_rfl
    | succ i ih =>
      obtain ⟨c, d, e⟩ := L.1 j l o
      rw [pow_succ', ← mul_assoc, e]
      simp only [add_mul, smul_mul_assoc, ← pow_succ' (γ l), one_mul]
      exact add_mem (add_mem (add_mem (poleFiltration_mono (sh_xy L (sh_g (l := l) (by omega) le_rfl)).1 (by omega) fun _ => le_rfl) (smul_mem_of_mem_subring (d _) (ih (by omega) (by omega)))) (smul_mem_of_mem_subring (d _) (sh_g (by omega) (by omega)))) (smul_mem_of_mem_subring (d _) (sh_g (by omega) (by omega)))
  · rw [mul_comm, mul_assoc]
    exact poleFiltration_mono (x_pow_mul_mem_poleFiltration L (sh_xy L g).2 i) (by omega) fun _ => le_rfl
theorem generator_pow_mul_mem_poleFiltration (j : Fin r) {a} (h : a ∈ shR O x y γ q n) (i : ℕ) : γ j ^ i * a ∈ shR O x y γ (q + i) (n + Pi.single j i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact sh_g1 L j (fun l => by by_cases o : l = j <;> simp [o]) (by simp) ih
theorem sh_mul {a b} (h : a ∈ shR O x y γ q n) (h' : b ∈ shR O x y γ q' n') : a * b ∈ shR O x y γ (q + q') (n + n') :=
  mul_mem_of_mem_poleFiltration (fun l i c d => mul_comm _ a ▸ poleFiltration_mono (generator_pow_mul_mem_poleFiltration L l h i) (by omega) fun k => by by_cases o : k = l <;> simp [o, c])
    (fun i c => mul_comm _ a ▸ poleFiltration_mono (x_pow_mul_mem_poleFiltration L h i) (by omega) fun k => by simp) (fun i c => by
      rw [mul_comm, mul_assoc]; exact poleFiltration_mono (x_pow_mul_mem_poleFiltration L (sh_xy L h).2 i) (by omega) fun k => by simp) h'
theorem mul_sub_leading_mem_poleFiltration {a b} {κ κ' : Fin r → K} (k : ∀ l, κ l ∈ O) (k' : ∀ l, κ' l ∈ O) (h : a - ∑ l, κ l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q) (h' : b - ∑ l, κ' l • γ l ^ (q' + 1) ∈ shR O x y γ (q' + 1) fun _ => q') :
    a * b - ∑ l, (κ l * κ' l) • γ l ^ (q + q' + 1 + 1) ∈ shR O x y γ (q + q' + 1 + 1) fun _ => q + q' + 1 := by
  have s : ∀ {q} {κ : Fin r → K}, (∀ l, κ l ∈ O) → ∑ l, κ l • γ l ^ q ∈ shR O x y γ q fun _ => q := fun k => sum_mem fun l _ => smul_mem_of_mem_subring (k l) (sh_g le_rfl le_rfl)
  have c : (∑ l, κ l • γ l ^ (q + 1)) * (∑ l, κ' l • γ l ^ (q' + 1)) - ∑ l, (κ l * κ' l) • γ l ^ (q + q' + 1 + 1) ∈ shR O x y γ (q + q' + 1 + 1) fun _ => q + q' + 1 := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_mem fun l _ => ?_
    rw [← add_sum_erase _ _ (mem_univ l), mul_add, smul_mul_smul_comm, ← pow_add, show q + 1 + (q' + 1) = q + q' + 1 + 1 by ring, add_sub_cancel_left, mul_sum]
    refine sum_mem fun j o => poleFiltration_mono (sh_mul L (smul_mem_of_mem_subring (k l) (sh_g (n := Pi.single l (q + 1)) (by simp) le_rfl)) (smul_mem_of_mem_subring (k' j) (sh_g (n := Pi.single j (q' + 1)) (by simp) le_rfl))) (by omega) fun i => ?_
    have := ne_of_mem_erase o
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  convert add_mem (add_mem (add_mem (poleFiltration_mono (sh_mul L h h') (by omega) fun _ => by simp) (poleFiltration_mono (sh_mul L h (s (q := q' + 1) k')) (by omega) fun _ => show q + (q' + 1) ≤ q + q' + 1 by omega)) (poleFiltration_mono (sh_mul L (s (q := q + 1) k) h') (by omega) fun _ => show q + 1 + q' ≤ q + q' + 1 by omega)) c using 1
  ring
theorem sh_lp {a b} {κ κ' : Fin r → K} (k : ∀ l, κ l ∈ O) (k' : ∀ l, κ' l ∈ O) (h : a - ∑ l, κ l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q) (h' : b - ∑ l, κ' l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q) (j : ℕ) :
    ∀ D, D + 1 = (q + 1) * (j + 1) → a ^ j * b - ∑ l, (κ l ^ j * κ' l) • γ l ^ (D + 1) ∈ shR O x y γ (D + 1) fun _ => D := by
  induction j with
  | zero => intro D e; obtain rfl : D = q := by omega
            simpa using h'
  | succ j ih =>
    intro D e
    obtain rfl : D = q + ((q + 1) * j + q) + 1 := by linear_combination e
    simpa only [pow_succ', mul_assoc] using mul_sub_leading_mem_poleFiltration L k (fun l => mul_mem (pow_mem (k l) j) (k' l)) h (ih _ (by ring))
theorem sh_mv {E : Subfield K} (e : E.toSubring ≤ O) (P : MvPolynomial (Fin 2) E) : ∃ q, MvPolynomial.eval₂Hom ((algebraMap K F).comp E.subtype) ![x, y] P ∈ shR O x y γ q 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa [Algebra.algebraMap_eq_smul_one] using smul_mem_of_mem_subring (e a.2) (sh_x (x := x) (y := y) (γ := γ) (i := 0) le_rfl)⟩
  | add P Q a b => obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b; exact ⟨i + j, by rw [map_add]; exact add_mem (poleFiltration_mono a (by omega) fun _ => le_rfl) (poleFiltration_mono b (by omega) fun _ => le_rfl)⟩
  | mul_X P i a =>
    obtain ⟨j, a⟩ := a
    rw [map_mul, mul_comm, MvPolynomial.eval₂Hom_X']
    fin_cases i
    exacts [⟨_, (sh_xy L a).1⟩, ⟨_, (sh_xy L a).2⟩]
end
theorem sh_top {a} (h : a ∈ shR O x y γ (q + 1) fun _ => q + 1) : ∃ κ : Fin r → K, (∀ l, κ l ∈ O) ∧ a - ∑ l, κ l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q := by
  have z : ∀ a ∈ shR O x y γ (q + 1) fun _ => q, ∃ κ : Fin r → K, (∀ l, κ l ∈ O) ∧ a - ∑ l, κ l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q := fun a m => ⟨0, fun _ => O.zero_mem, by simpa using m⟩
  refine sh_ind (P := fun a => ∃ κ : Fin r → K, (∀ l, κ l ∈ O) ∧ a - ∑ l, κ l • γ l ^ (q + 1) ∈ shR O x y γ (q + 1) fun _ => q) (fun l i b _ => ?_) (fun i b => z _ (sh_x b)) (fun i b => z _ (sh_y b)) ?_ ?_ h
  · obtain rfl | c := b.eq_or_lt
    · exact ⟨Pi.single l 1, fun k => by by_cases o : k = l <;> simp [o], by simp [Pi.single_apply]⟩
    · exact z _ (sh_g (by omega) b)
  · rintro a b ⟨κ, c, d⟩ ⟨κ', c', d'⟩
    refine ⟨κ + κ', fun l => add_mem (c l) (c' l), ?_⟩
    convert add_mem d d' using 1
    simp only [Pi.add_apply, add_smul, sum_add_distrib]; ring
  · rintro s m a ⟨κ, c, d⟩
    exact ⟨s • κ, fun l => mul_mem m (c l), by simpa [smul_sub, smul_sum, mul_smul] using smul_mem_of_mem_subring m d⟩
theorem sh_ae {T : Submodule O F} {P : K[X]} (c : ∀ j, P.coeff j ∈ O) (v w : F) (h : ∀ i ≤ P.natDegree, v ^ i * w ∈ T) : aeval v P * w ∈ T := by
  rw [aeval_eq_sum_range, sum_mul]
  exact sum_mem fun i m => by rw [smul_mul_assoc]; exact smul_mem_of_mem_subring (c i) (h i (Nat.lt_succ_iff.1 (mem_range.1 m)))
theorem aeval_add_aeval_mul_mem_poleFiltration {B B' : K[X]} (c : ∀ j, B.coeff j ∈ O) (c' : ∀ j, B'.coeff j ∈ O) (d : 2 * B.natDegree ≤ q) (d' : 2 * B'.natDegree + 3 ≤ q) : aeval x B + aeval x B' * y ∈ shR O x y γ q n :=
  add_mem (by simpa using sh_ae c x 1 fun i m => by simpa using sh_x (by omega)) (sh_ae c' x y fun i m => sh_y (by omega))
theorem exists_normalForm_of_mem_poleFiltration {ω : K} (o : ω ∈ O) (q3 : 3 ≤ q) {a} (h : a ∈ shR O (ω ^ 2 • x) (ω ^ 3 • y) (fun l => ω • γ l) q n) : ∃ (A : Fin r → K[X]) (B B' : K[X]), 2 * B.natDegree ≤ q ∧ 2 * B'.natDegree + 3 ≤ q ∧ (∀ l, (A l).natDegree ≤ n l) ∧
    (∀ j, (∀ l, (A l).coeff j ∈ O) ∧ B.coeff j ∈ O ∧ B'.coeff j ∈ O) ∧ a = ∑ l, aeval (γ l) (A l) + (aeval x B + aeval x B' * y) := by
  have m : ∀ i k j, (monomial i (ω ^ k)).coeff j ∈ O := fun i k j => by rw [coeff_monomial]; split_ifs; exacts [pow_mem o _, O.zero_mem]
  refine sh_ind (P := fun a => ∃ (A : Fin r → K[X]) (B B' : K[X]), 2 * B.natDegree ≤ q ∧ 2 * B'.natDegree + 3 ≤ q ∧ (∀ l, (A l).natDegree ≤ n l) ∧
    (∀ j, (∀ l, (A l).coeff j ∈ O) ∧ B.coeff j ∈ O ∧ B'.coeff j ∈ O) ∧ a = ∑ l, aeval (γ l) (A l) + (aeval x B + aeval x B' * y)) (fun l i b _ => ?_) (fun i b => ?_) (fun i b => ?_) ?_ ?_ h
  · refine ⟨Pi.single l (monomial i (ω ^ i)), 0, 0, by simp, by simpa, fun k => ?_, fun j => ⟨fun k => ?_, by simp⟩, ?_⟩
    · by_cases c : k = l
      · subst c; simpa using (natDegree_monomial_le _).trans b
      · simp [c]
    · by_cases c : k = l <;> simp [c, m]
    · rw [sum_eq_single l (fun k _ c => by simp [c]) (by simp)]; simp [aeval_monomial, Algebra.smul_def, mul_pow]
  · exact ⟨0, monomial i (ω ^ (2 * i)), 0, by have := natDegree_monomial_le (m := i) (ω ^ (2 * i)); omega, by simpa, by simp, fun j => by simp [m], by simp [aeval_monomial, Algebra.smul_def, mul_pow, pow_mul]⟩
  · exact ⟨0, 0, monomial i (ω ^ (2 * i + 3)), by simp, by have := natDegree_monomial_le (m := i) (ω ^ (2 * i + 3)); omega, by simp, fun j => by simp [m], by simp [aeval_monomial, Algebra.smul_def]; ring⟩
  · rintro _ _ ⟨A, B, B', b1, b2, b3, b4, rfl⟩ ⟨C, D, D', c1, c2, c3, c4, rfl⟩
    refine ⟨A + C, B + D, B' + D', by have := natDegree_add_le B D; omega, by have := natDegree_add_le B' D'; omega, fun l => natDegree_add_le_of_degree_le (b3 l) (c3 l), fun j => ?_, by simp [sum_add_distrib]; ring⟩
    simp only [Pi.add_apply, coeff_add]
    exact ⟨fun l => add_mem ((b4 j).1 l) ((c4 j).1 l), add_mem (b4 j).2.1 (c4 j).2.1, add_mem (b4 j).2.2 (c4 j).2.2⟩
  · rintro s t _ ⟨A, B, B', b1, b2, b3, b4, rfl⟩
    refine ⟨s • A, s • B, s • B', by have := natDegree_smul_le s B; omega, by have := natDegree_smul_le s B'; omega, fun l => (natDegree_smul_le s _).trans (b3 l), fun j => ?_, by simp [smul_sum]⟩
    simp only [Pi.smul_apply, coeff_smul]
    exact ⟨fun l => mul_mem t ((b4 j).1 l), mul_mem t (b4 j).2.1, mul_mem t (b4 j).2.2⟩
theorem sh_par {k : Type} [CommRing k] [IsDomain k] {A B g : k[X]} {m : ℕ} (o : Odd g.natDegree) (h : (A ^ 2 - B ^ 2 * g).natDegree ≤ m) : 2 * A.natDegree ≤ m ∧ (B = 0 ∨ 2 * B.natDegree + g.natDegree ≤ m) := by
  by_cases b : B = 0
  · exact ⟨by simpa [b] using h, .inl b⟩
  have a1 := natDegree_pow A 2
  have a2 := natDegree_mul (pow_ne_zero 2 b) (show g ≠ 0 by rintro rfl; simp at o)
  rw [natDegree_pow] at a2
  obtain ⟨t, o⟩ := o
  by_cases c : (A ^ 2).natDegree < (B ^ 2 * g).natDegree
  · rw [natDegree_sub_eq_right_of_natDegree_lt c] at h; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)] at h; omega
theorem sh_one {k : Type} [CommRing k] [IsDomain k] (c : k) (n : ℕ) : ∀ A B : k[X], A ^ 2 - B ^ 2 * X = C c * X ^ (2 * n) → B = 0 ∧ ∃ a, A = C a * X ^ n := by
  induction n with
  | zero =>
    intro A B h
    obtain ⟨a, b⟩ := sh_par (A := A) (B := B) (g := X) (m := 0) (by simp) (by simp [h])
    exact ⟨b.resolve_right (by simp), _, by simpa using eq_C_of_natDegree_eq_zero (p := A) (by omega)⟩
  | succ n ih =>
    intro A B h
    obtain ⟨A, rfl⟩ : X ∣ A := prime_X.dvd_of_dvd_pow (n := 2) ⟨B ^ 2 + C c * X ^ (2 * n + 1), by linear_combination h⟩
    obtain ⟨B, rfl⟩ : X ∣ B := prime_X.dvd_of_dvd_pow (n := 2) ⟨A ^ 2 - C c * X ^ (2 * n), mul_left_cancel₀ X_ne_zero (by linear_combination -h)⟩
    obtain ⟨rfl, a, rfl⟩ := ih A B (mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by linear_combination h))
    exact ⟨mul_zero _, a, by ring⟩
end ProPGrothendieck.CurveTowers.U.V
