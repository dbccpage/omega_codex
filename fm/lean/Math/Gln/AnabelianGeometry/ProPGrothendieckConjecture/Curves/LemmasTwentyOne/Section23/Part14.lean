import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
def regularOutsidePlace (A : Place k F) : Subalgebra k F where
  carrier := {f | ∀ C ≠ A, f ∈ C.1}
  mul_mem' a b C h := mul_mem (a C h) (b C h)
  add_mem' a b C h := add_mem (a C h) (b C h)
  algebraMap_mem' c C _ := C.2.1 c
variable [CharZero k] [IsAlgClosed k]
omit [CharZero k] in
theorem exists_roots_vieta_cubic (b c d : k) : ∃ e : Fin 3 → k, b = -(e 0 + e 1 + e 2) ∧ c = e 0 * e 1 + e 0 * e 2 + e 1 * e 2 ∧ d = -(e 0 * e 1 * e 2) := by
  have a : (⟨1, b, c, d⟩ : Cubic k).a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, h⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id k) a).1 (IsAlgClosed.splits _)
  exact ⟨![x, y, z], by simpa using Cubic.b_eq_three_roots a h, by simpa using Cubic.c_eq_three_roots a h, by simpa using Cubic.d_eq_three_roots a h⟩
variable [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {A P : Place k F} {f g x y : F} {δ : Derivation k F F} {n : ℤ}
theorem w1_ne (h : ord A f ≠ 0) : f ≠ 0 := fun e => h (e ▸ ord_zero A)
theorem w1_v1 : A.1.valuation f = 1 ↔ f ≠ 0 ∧ ord A f = 0 := by
  rw [le_antisymm_iff, ValuationSubring.valuation_le_one_iff, ← not_lt, mem_iff_ord, val_lt_one_iff]
  by_cases h : f = 0 <;> simp [h]; omega
theorem w1_peel (hn : ord A g = n) (l : n < 0) (hf : n ≤ ord A f) : ∃ c : k, n + 1 ≤ ord A (f - c • g) :=
  (ord_value A (w1_ne (A := A) (by omega)) hn (.inr hf)).imp fun c h => h.elim (fun e => by rw [e, ord_zero]; omega) id
theorem mem_riemannRochSpace_single_iff (l : 0 ≤ n) : f ∈ RiemannRochSubspace₄ (Finsupp.single A n) ↔ f ∈ regularOutsidePlace A ∧ -n ≤ ord A f := by
  rw [mem_riemannRochSpace_iff₆]
  refine ⟨fun h => h.elim (fun e => by rw [e, ord_zero]; exact ⟨zero_mem _, by omega⟩) fun h => ⟨fun C c => (mem_iff_ord _ _).2 (by simpa [c] using h C), by simpa using h A⟩, fun h => .inr fun C => ?_⟩
  by_cases c : C = A
  · simpa [c] using h.2
  · simpa [c] using (mem_iff_ord _ _).1 (h.1 C c)
theorem w1_zero (l : ord A f < 0) : ∃ P : Place k F, 0 < ord P f := by
  by_contra! h
  obtain ⟨c, e⟩ := const_of_regular (k := k) (f := f⁻¹) fun V => by rw [ord_inv]; have := h V; omega
  have := ord_const A c
  rw [← e, ord_inv] at this
  omega
theorem w1_deg (m : f ∈ regularOutsidePlace A) {n : ℕ} (l : n ≠ 0) (e : ord A f = -n) : Module.finrank k⟮f⟯ F = n := by
  have := (poleDivisorDegree_holds₂ (k := k) f fun h => by
    obtain ⟨c, rfl⟩ := const_of_algebraic h
    rw [ord_const] at e; omega).2
  rw [finsum_eq_single _ A fun C c => by have := (mem_iff_ord _ _).1 (m C c); omega, e] at this
  omega
theorem w1_sh (h : ord A x < 0) (c : k) : ord A (x - algebraMap k F c) = ord A x := by
  rw [sub_eq_add_neg]
  exact (ord_add_of_lt A (w1_ne h.ne) (.inr (by rwa [ord_neg, ord_const]))).2
theorem ord_sub_eq_zero_of_ord_pos_of_ne {u v : k} (h : 0 < ord P (x - algebraMap k F u)) (e : u ≠ v) : x - algebraMap k F v ≠ 0 ∧ ord P (x - algebraMap k F v) = 0 := by
  have := ord_add_of_lt P (f := algebraMap k F (u - v)) (g := x - algebraMap k F u) ((_root_.map_ne_zero _).2 (sub_ne_zero.2 e)) (.inr ((ord_const P _).trans_lt h))
  rwa [ord_const, map_sub, add_comm, sub_add_sub_cancel] at this
variable (δ) in
structure w1G : Prop where
  g : gen k F = 1
  r : ∀ (V : Place k F), ∀ f ∈ V.1, δ f ∈ V.1
  s : ∀ (V : Place k F) f, ord V f ≠ 0 → δ f ≠ 0 ∧ ord V (δ f) = ord V f - 1
theorem w1_mk (G : gen k F = 1) {ω : F} (o : ω ≠ 0) (m : ω ∈ WW (0 : Dv k F)) (h : ∀ f, dx k F f = δ f * ω) : w1G δ := by
  have z (V : Place k F) : formOrder₂ V ω = 0 := (DFunLike.congr_fun (eq_of_le_of_deg (D := 0) (E := dw k ω) (m.resolve_left o) (by rw [deg_form_divisor_eq_two_genus_sub_two o, G, deg_zero]; simp)) V).symm
  have e (V : Place k F) (f) (n : δ f ≠ 0) : formOrder₂ V (dx k F f) = ord V (δ f) := by rw [h, ordw_mul_eq_ord_add_ordw V n o, z, add_zero]
  refine ⟨G, fun V f a => ?_, fun V f a => ?_⟩
  · by_cases n : δ f = 0
    · rw [n]; exact zero_mem _
    · rw [mem_iff_ord, ← e V f n]; exact ordw_dx_nonneg_of_mem V a
  · have := ordw_dx_eq_ord_sub_one V a
    have n : δ f ≠ 0 := fun n => this.1 (by rw [h, n, zero_mul])
    exact ⟨n, (e V f n).symm.trans this.2⟩
namespace w1G
variable (G : w1G δ)
include G
theorem rk (A : Place k F) {n : ℕ} (l : n ≠ 0) : Module.finrank k (RiemannRochSubspace₄ (Finsupp.single A (n : ℤ))) = n := by
  have := (riemann_roch_of_large_deg (D := Finsupp.single A (n : ℤ)) (by rw [G.g, deg_single]; omega)).2
  rw [G.g, deg_single, dim_eq_finrank_riemannRochSpace] at this
  omega
theorem one (m : f ∈ regularOutsidePlace A) (l : -1 ≤ ord A f) : ∃ c, f = algebraMap k F c := by
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, (mem_riemannRochSpace_single_iff zero_le_one).2 ⟨one_mem _, by rw [ord_one]; omega⟩⟩ : RiemannRochSubspace₄ (Finsupp.single A 1))
    fun o => one_ne_zero (congrArg Subtype.val o)).1 (G.rk A one_ne_zero) ⟨f, (mem_riemannRochSpace_single_iff zero_le_one).2 ⟨m, l⟩⟩
  exact ⟨c, (congrArg Subtype.val e).symm.trans (Algebra.algebraMap_eq_smul_one c).symm⟩
theorem two (m : g ∈ regularOutsidePlace A) (e : ord A g = -2) (m' : f ∈ regularOutsidePlace A) (l : -2 ≤ ord A f) : ∃ a b : k, f = algebraMap k F a + b • g := by
  obtain ⟨b, h⟩ := w1_peel e (by omega) l
  obtain ⟨a, h⟩ := G.one (sub_mem m' (Subalgebra.smul_mem _ m b)) h
  exact ⟨a, b, eq_add_of_sub_eq h⟩
theorem dp : f ∉ A.1 ∧ A.1.valuation (δ f ^ 2 / f ^ 3) = 1 ↔ ord A f = -2 := by
  rw [mem_iff_ord, w1_v1]
  by_cases h : ord A f = 0
  · omega
  · obtain ⟨a, b⟩ := G.s A f h
    have c := w1_ne h
    rw [ord_div A (pow_ne_zero _ a) (pow_ne_zero _ c), ord_pow, ord_pow, b, and_iff_right (div_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ c))]
    omega
omit G in
theorem hf (_ : w1G δ) (V : Place k F) (f : F) : ord V (f / 2) = ord V f := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  rw [← ord_smul V (two_ne_zero (α := k)), two_smul, add_halves]
theorem nx (A : Place k F) : ∃ x ∈ regularOutsidePlace A, ord A x = -2 ∧ -5 ≤ ord A ((δ x / 2) ^ 2 - x ^ 3) := by
  obtain ⟨x, m, e⟩ : ∃ x ∈ regularOutsidePlace A, ord A x = -2 := by
    by_contra! h
    have := riemannRochSpace_finiteDimensional (Finsupp.single A (1 : ℤ))
    have := Submodule.finrank_mono (s := RiemannRochSubspace₄ (Finsupp.single A (2 : ℕ))) (t := RiemannRochSubspace₄ (Finsupp.single A 1)) fun f m => by
      rw [mem_riemannRochSpace_single_iff (by omega)] at m ⊢
      have := h f m.1
      exact ⟨m.1, by omega⟩
    rw [G.rk A two_ne_zero] at this
    exact absurd (this.trans_eq (G.rk A one_ne_zero)) (by norm_num)
  have y : ord A ((δ x / 2) ^ 2) = -6 := by rw [ord_pow, G.hf, (G.s A x (by omega)).2]; omega
  obtain ⟨c, h⟩ := w1_peel (A := A) (g := x ^ 3) (n := -6) (by rw [ord_pow]; omega) (by omega) y.ge
  have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul, sub_zero] at h; omega
  refine ⟨c • x, Subalgebra.smul_mem _ m c, (ord_smul A c0 x).trans e, ?_⟩
  rw [← ord_smul A (pow_ne_zero 2 c0)] at h
  refine h.trans_eq (congrArg _ ?_)
  rw [Derivation.map_smul]
  simp only [Algebra.smul_def, map_pow]; ring
theorem sq (m' : g ∈ regularOutsidePlace A) (a : ord A f = -2) (b : ord A g = -2) (e : y ^ 2 = f * f * g) : False := by
  have f0 := w1_ne (A := A) (f := f) (by omega)
  have e : ∀ C : Place k F, 2 * ord C (y / f) = ord C g := fun C => (ord_pow C _ 2).symm.trans (congrArg _ (by rw [div_pow, e]; field_simp))
  have := e A
  obtain ⟨c, h⟩ := G.one (A := A) (f := y / f) (fun C c => (mem_iff_ord _ _).2 (by have := (mem_iff_ord _ _).1 (m' C c); have := e C; omega)) (by omega)
  rw [h, ord_const] at this
  omega
omit G in
theorem pt {e : Fin 3 → k} (ie : Function.Injective e) (h : y ^ 2 = ∏ i, (x - algebraMap k F (e i))) {i} (o : 0 < ord P (x - algebraMap k F (e i))) : 2 * ord P y = ord P (x - algebraMap k F (e i)) := by
  refine (ord_pow P _ 2).symm.trans ?_
  have a := ord_sub_eq_zero_of_ord_pos_of_ne o (ie.ne (i.succAbove_ne 0).symm)
  have b := ord_sub_eq_zero_of_ord_pos_of_ne o (ie.ne (i.succAbove_ne 1).symm)
  rw [h, Fin.prod_univ_succAbove _ i, Fin.prod_univ_two, ord_mul P (w1_ne o.ne') (mul_ne_zero a.1 b.1), ord_mul P a.1 b.1, a.2, b.2]; simp
theorem eq (A : Place k F) : ∃ x ∈ regularOutsidePlace A, ∃ e : Fin 3 → k, ord A x = -2 ∧ Function.Injective e ∧ (δ x / 2) ^ 2 = ∏ i, (x - algebraMap k F (e i)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, m, a, h⟩ := G.nx A
  obtain ⟨y, hy⟩ : ∃ y, y = δ x / 2 := ⟨_, rfl⟩
  have b : ord A y = -3 := by rw [hy, G.hf, (G.s A x (by omega)).2]; omega
  have m' : y ∈ regularOutsidePlace A := fun C c => by rw [mem_iff_ord, hy, G.hf, ← mem_iff_ord]; exact G.r C x (m C c)
  rw [← hy] at h
  obtain ⟨a1, h⟩ := w1_peel (A := A) (g := x * y) (n := -5) (by rw [ord_mul A (w1_ne (A := A) (by omega)) (w1_ne (A := A) (by omega))]; omega) (by omega) h
  obtain ⟨a2, h⟩ := w1_peel (A := A) (g := x ^ 2) (n := -4) (by rw [ord_pow]; omega) (by omega) (le_trans (by omega) h)
  obtain ⟨a3, h⟩ := w1_peel b (by omega) (le_trans (by omega) h)
  obtain ⟨a6, a4, h⟩ := G.two m a (sub_mem (sub_mem (sub_mem (sub_mem (pow_mem m' 2) (pow_mem m 3)) (Subalgebra.smul_mem _ (mul_mem m m') _)) (Subalgebra.smul_mem _ (pow_mem m 2) _)) (Subalgebra.smul_mem _ m' _)) (le_trans (by omega) h)
  obtain ⟨e, e1, e2, e3⟩ := exists_roots_vieta_cubic (a2 + a1 ^ 2 / 4) (a4 + a1 * a3 / 2) (a6 + a3 ^ 2 / 4)
  have q : (y - (algebraMap k F a1 * x + algebraMap k F a3) / 2) ^ 2 = ∏ i, (x - algebraMap k F (e i)) := by
    replace e1 := congrArg (algebraMap k F) e1
    replace e2 := congrArg (algebraMap k F) e2
    replace e3 := congrArg (algebraMap k F) e3
    simp only [map_add, map_div₀, map_mul, map_pow, map_neg, map_ofNat, Algebra.smul_def] at e1 e2 e3 h
    rw [Fin.prod_univ_three]
    linear_combination h + x ^ 2 * e1 + x * e2 + e3
  have s (c) : x - algebraMap k F c ∈ regularOutsidePlace A ∧ ord A (x - algebraMap k F c) = -2 := ⟨sub_mem m (Subalgebra.algebraMap_mem _ c), (w1_sh (by omega) c).trans a⟩
  have q3 := q.trans (Fin.prod_univ_three _)
  have n1 : e 0 ≠ e 1 := fun o => G.sq (s (e 2)).1 (s (e 1)).2 (s _).2 (q3.trans (by rw [o]))
  have n2 : e 0 ≠ e 2 := fun o => G.sq (s (e 1)).1 (s (e 2)).2 (s _).2 (q3.trans (by rw [o]; ring))
  have n3 : e 1 ≠ e 2 := fun o => G.sq (s (e 0)).1 (s (e 2)).2 (s _).2 (q3.trans (by rw [o]; ring))
  have ie : Function.Injective e := fun i j o => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd o (by simpa) | exact absurd o.symm (by simpa)
  have l (i) : a1 * e i + a3 = 0 := by
    obtain ⟨P, o⟩ := w1_zero (A := A) (f := x - algebraMap k F (e i)) (by rw [(s _).2]; omega)
    have u := pt ie q o
    have v := (G.s P _ o.ne').2
    rw [map_sub, δ.map_algebraMap, sub_zero, ← G.hf, ← hy] at v
    have t1 := (val_lt_one_iff P _).2 (.inr (show 1 ≤ ord P y by omega))
    have t2 := (val_lt_one_iff P _).2 (.inr (show 1 ≤ ord P (y - (algebraMap k F a1 * x + algebraMap k F a3) / 2) by omega))
    have t3 : P.1.valuation (algebraMap k F (a1 / 2) * (x - algebraMap k F (e i))) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_left' ((P.1.valuation_le_one_iff _).2 (P.2.1 _))).trans_lt ((val_lt_one_iff P _).2 (.inr o))
    have := P.1.valuation.map_sub_lt (P.1.valuation.map_sub_lt t1 t2) t3
    rw [show _ - _ - _ = algebraMap k F ((a1 * e i + a3) / 2) by simp only [map_add, map_div₀, map_mul, map_ofNat]; ring, val_lt_one_iff, ord_const, _root_.map_eq_zero] at this
    simpa using this
  have z1 : a1 = 0 := (mul_eq_zero.1 (show a1 * (e 0 - e 1) = 0 by linear_combination l 0 - l 1)).resolve_right (sub_ne_zero.2 n1)
  have z3 : a3 = 0 := by simpa [z1] using l 0
  exact ⟨x, m, e, a, ie, by simpa [z1, z3, hy] using q⟩
theorem md (A : Place k F) : ∃ (e : Fin 3 → k) (P : Option (Fin 3) → Place k F) (z : Option (Fin 3) → F), Function.Injective e ∧ P none = A ∧ (δ (z none) / 2) ^ 2 = ∏ i, (z none - algebraMap k F (e i)) ∧
    adjoin k {z none, δ (z none) / 2} = ⊤ ∧ Function.Injective P ∧ (∀ i, (P (some i)).1.valuation (z none - algebraMap k F (e i)) < 1) ∧
    ∀ j, z j ∈ regularOutsidePlace (P j) ∧ ord (P j) (z j) = -2 ∧ ∀ C : Place k F, C.1.valuation (δ (z j)) ≠ 1 ↔ ∃ i, P i = C := by
  obtain ⟨x, m, e, a, ie, q⟩ := G.eq A
  obtain ⟨d0, b⟩ := G.s A x (by omega)
  have s (c) : x - algebraMap k F c ∈ regularOutsidePlace A ∧ ord A (x - algebraMap k F c) = -2 := ⟨sub_mem m (Subalgebra.algebraMap_mem _ c), (w1_sh (by omega) c).trans a⟩
  have s0 (c) : x - algebraMap k F c ≠ 0 := w1_ne (A := A) (by rw [(s c).2]; omega)
  choose P o using fun i => w1_zero (A := A) (f := x - algebraMap k F (e i)) (by rw [(s _).2]; omega)
  have nA (i) : P i ≠ A := fun h => by have := o i; rw [h, (s _).2] at this; omega
  have u (i) : ord (P i) (x - algebraMap k F (e i)) = 2 ∧ ord (P i) (δ x) = 1 := by
    have u := pt ie q (o i)
    have v := (G.s _ _ (o i).ne').2
    rw [map_sub, δ.map_algebraMap, sub_zero] at v
    rw [G.hf] at u
    omega
  have w (i) (C) (c : C ≠ A) (c' : C ≠ P i) : ord C (x - algebraMap k F (e i)) = 0 := by
    have := eq_of_le_of_deg (D := Finsupp.single (P i) 2 - Finsupp.single A 2) (E := dv k (x - algebraMap k F (e i))) (fun V => by
      rw [principal_divisor_apply_eq_ord]
      by_cases h : V = A
      · simp [h, (s _).2, nA i]
      · by_cases h' : V = P i
        · simp [h', (u i).1, nA i]
        · simpa [h, h'] using (mem_iff_ord _ _).1 ((s _).1 V h)) (by rw [deg_principal_divisor_eq_zero₂, deg_sub, deg_single, deg_single]; simp)
    rw [← principal_divisor_apply_eq_ord, ← this]; simp [c, c']
  have t (C : Place k F) : ord C (δ x) ≠ 0 ↔ ∃ i : Option (Fin 3), i.elim A P = C := by
    refine ⟨fun h => by_contra fun n => h ?_, ?_⟩
    · push Not at n
      have := ord_pow C (δ x / 2) 2
      rw [q, Fin.prod_univ_three, ord_mul C (mul_ne_zero (s0 _) (s0 _)) (s0 _), ord_mul C (s0 _) (s0 _), w _ C (n none).symm (n (some 0)).symm, w _ C (n none).symm (n (some 1)).symm,
        w _ C (n none).symm (n (some 2)).symm, G.hf] at this
      omega
    · rintro ⟨_ | i, rfl⟩
      · exact b.trans_ne (by omega)
      · exact (u i).2.trans_ne one_ne_zero
  refine ⟨e, (·.elim A P), (·.elim x fun i => (x - algebraMap k F (e i))⁻¹), ie, rfl, q, ?_, ?_, fun i => (val_lt_one_iff _ _).2 (.inr (o i)), ?_⟩
  · have h1 := finrank_dvd_of_le_left (adjoin.mono k {x} {x, δ x / 2} (by simp))
    have h2 := finrank_dvd_of_le_left (adjoin.mono k {δ x / 2} {x, δ x / 2} (by simp))
    rw [w1_deg m two_ne_zero a] at h1
    rw [w1_deg (A := A) (fun C c => by rw [mem_iff_ord, G.hf, ← mem_iff_ord]; exact G.r C x (m C c)) three_ne_zero (by rw [G.hf]; omega)] at h2
    exact finrank_eq_one_iff_eq_top.1 (Nat.eq_one_of_dvd_coprimes (by norm_num) h1 h2)
  · rintro (_ | i) (_ | j) h
    exacts [rfl, absurd h.symm (nA j), absurd h (nA i), congrArg some (ie (by_contra fun n => (o j).ne' ((show P i = P j from h) ▸ (ord_sub_eq_zero_of_ord_pos_of_ne (o i) n).2)))]
  · rintro (_ | i)
    · exact ⟨m, a, fun C => (not_congr (w1_v1.trans (and_iff_right d0))).trans (t C)⟩
    · have y (C : Place k F) : ord C (δ (x - algebraMap k F (e i))⁻¹) = ord C (δ x) - 2 * ord C (x - algebraMap k F (e i)) := by
        rw [δ.leibniz_inv, map_sub, δ.map_algebraMap, sub_zero, smul_eq_mul, neg_mul, ord_neg, ord_mul C (pow_ne_zero _ (inv_ne_zero (s0 _))) d0, ord_pow, ord_inv]; omega
      have z : ord (P i) (x - algebraMap k F (e i))⁻¹ = -2 := by rw [ord_inv, (u i).1]
      refine ⟨fun C c => (mem_iff_ord C (x - algebraMap k F (e i))⁻¹).2 ?_, z, fun C => (not_congr (w1_v1.trans (and_iff_right (G.s _ _ (z.trans_ne (by omega))).1))).trans (Iff.trans ?_ (t C))⟩
      · rw [ord_inv]
        by_cases h : C = A
        · rw [h, (s _).2]; omega
        · rw [w i C h c]; omega
      · rw [y]
        by_cases h : C = A
        · rw [h, (s _).2]; omega
        · by_cases h' : C = P i
          · rw [h', (u i).1, (u i).2]; omega
          · rw [w i C h h']; omega
end w1G
end ProPGrothendieck.CurveTowers.U
