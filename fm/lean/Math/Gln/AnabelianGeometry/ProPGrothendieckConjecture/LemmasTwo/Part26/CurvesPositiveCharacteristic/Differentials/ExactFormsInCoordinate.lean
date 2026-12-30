import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {q : ℕ} [Fact (q + 1).Prime] [CharP k (q + 1)] (d : Derivation k F F) {y : F}
omit [Fact (q + 1).Prime] in
theorem coeff_mem_of_sum_mul_pow_mem (S : Submodule k F) (y0 : d y ≠ 0) (a : ∀ b ∈ S, y * b ∈ S ∧ d b / d y ∈ S) (m : ℕ) (l : m ≤ q + 1) (c : Fin m → F) (z : ∀ r, d (c r) = 0) (h : ∑ r, c r * y ^ r.1 ∈ S) (r) : c r ∈ S := by
  induction m with
  | zero => exact r.elim0
  | succ m i =>
    have w : ∀ r : Fin m, c r.succ ∈ S := fun r => (S.smul_mem_iff (s := ((r.1 + 1 : ℕ) : k)) (mt (CharP.cast_eq_zero_iff k (q + 1) _).1 (Nat.not_dvd_of_pos_of_lt r.1.succ_pos (by omega)))).1
      (i (by omega) (fun r => ((r.1 + 1 : ℕ) : k) • c r.succ) (fun r => by rw [d.map_smul, z, smul_zero]) (by
        convert (a _ h).2 using 1
        rw [eq_div_iff y0, map_sum, Fin.sum_univ_succ, Finset.sum_mul]
        simp only [d.leibniz, d.leibniz_pow, z, mul_zero, add_zero, Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, smul_eq_mul, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring) r)
    have v : ∀ n, ∀ b ∈ S, b * y ^ n ∈ S := fun n b o => n.rec (by simpa) fun n t => by rw [pow_succ', mul_left_comm]; exact (a _ t).1
    refine r.cases ?_ w
    rw [Fin.sum_univ_succ] at h
    simpa using sub_mem h (sum_mem fun (r : Fin m) (_ : r ∈ Finset.univ) => v r.succ.1 _ (w r))
variable [CharP F (q + 1)]
omit [Fact (q + 1).Prime] [CharP k (q + 1)] in
theorem derivation_pow_char_eq_zero (a : F) : d (a ^ (q + 1)) = 0 := by rw [d.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
variable (q y) in
def exactFormsInCoordinate : (Fin q → F) →ₛₗ[frobenius F (q + 1)] F where
  toFun v := (∑ r, (((r.1 + 1 : ℕ) : k) • v r ^ (q + 1)) * y ^ r.1) * d y
  map_add' v w := by simp only [Pi.add_apply, add_pow_char, smul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, frobenius_def, ← mul_smul_comm, mul_assoc, ← Finset.mul_sum]
omit [CharP k (q + 1)] in
theorem derivation_sum_eq_exactFormsInCoordinate (b : Fin (q + 1) → F) : d (∑ r, b r ^ (q + 1) * y ^ r.1) = exactFormsInCoordinate q d y (b ·.succ) := by
  change _ = (∑ r : Fin q, (((r.1 + 1 : ℕ) : k) • b r.succ ^ (q + 1)) * y ^ r.1) * d y
  rw [map_sum, Fin.sum_univ_succ, Finset.sum_mul]
  simp only [d.leibniz, derivation_pow_char_eq_zero, d.leibniz_pow y, add_zero, Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, smul_eq_mul, nsmul_eq_mul, mul_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem pow_mem_of_exactFormsInCoordinate_div_mem (S : Submodule k F) (y0 : d y ≠ 0) (a : ∀ b ∈ S, y * b ∈ S ∧ d b / d y ∈ S) {v} (h : exactFormsInCoordinate q d y v / d y ∈ S) (r) : v r ^ (q + 1) ∈ S :=
  (S.smul_mem_iff (mt (CharP.cast_eq_zero_iff k (q + 1) _).1 (Nat.not_dvd_of_pos_of_lt r.1.succ_pos (by omega)))).1
    (coeff_mem_of_sum_mul_pow_mem (q := q) d S y0 a q q.le_succ (fun r => ((r.1 + 1 : ℕ) : k) • v r ^ (q + 1)) (fun r => by rw [d.map_smul, derivation_pow_char_eq_zero, smul_zero]) ((mul_div_cancel_right₀ _ y0).subst h) r)
theorem exactFormsInCoordinate_injective (y0 : d y ≠ 0) : Function.Injective (exactFormsInCoordinate q d y) := (injective_iff_map_eq_zero _).2 fun _ z => funext fun r =>
  eq_zero_of_pow_eq_zero (pow_mem_of_exactFormsInCoordinate_div_mem d ⊥ y0 (by simp) (by simp [z]) r)
end
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {V : Place k Y.F} {u : Y.F} (h : IsUnif V u)
include h
theorem ord_ge_neg_iff_pow_mul_mem (n : ℤ) (a) : OrderAtPlaceBound V (-n) a ↔ u ^ n * a ∈ V.1 := by
  by_cases z : a = 0
  · simp [OrderAtPlaceBound, z]
  rw [OrderAtPlaceBound, or_iff_right z, mem_iff_ord, ord_mul V (zpow_ne_zero _ h.1) z, ord_zpow, ord_unif V h]
  omega
theorem exists_linear_functional_at_place : ∃ r : Y.F →ₗ[k] k, CurveTowers.S.p2L V.1 u r := by
  have n : u⁻¹ ∉ V.1 := by simp [mem_iff_ord, ord_inv, ord_unif V h]
  obtain ⟨r, a, b, c⟩ := CurveTowers.S.p2_ex V.2.1 n
  refine ⟨r, V.2.1, n, fun a o => ?_, fun a o => (exists_value_thm V o).imp fun c e => ?_, a, b, c⟩
  · rw [mem_iff_ord, ord_inv, ord_mul V (fun z : a = 0 => o (z ▸ zero_mem _)) h.1, ord_unif V h]
    rw [mem_iff_ord] at o
    omega
  · simpa [mul_comm] using (ord_ge_neg_iff_pow_mul_mem h (-1) (a - algebraMap k _ c)).1 ((val_lt_one_iff V _).1 e)
theorem exists_eq_sum_pow_char_mul_pow {p : ℕ} [Fact p.Prime] [CharP k p] (a : Y.F) : ∃ b : Fin p → Y.F, a = ∑ i, b i ^ p * u ^ i.1 := by
  have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) := .of_isLocalization _ (nonZeroDivisors _)
  have : Algebra.EssFiniteType k (RatFunc k) := .comp k (Polynomial k) _
  have : Algebra.EssFiniteType k Y.F := .comp k (RatFunc k) _
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  obtain ⟨r, l⟩ := exists_linear_functional_at_place h
  exact ((CurveTowers.S.exists_pow_mul_mem_and_eq_sum_pow_prime (E := Y.F) Y.F (by
    rw [← trdeg_add_eq k (RatFunc k), ← trdeg_add_eq k (Polynomial k) (A := RatFunc k), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero])).2 _ u r l a).2
end
theorem exact_form_statement_of_previous (hs : HS) : BB := by
  intro p hp k _ _ _ Y d x₀ e g t K _ _ kn
  obtain ⟨-, -, f, -⟩ := hs p k Y d x₀ e
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
  have : CharP Y.F (q + 1) := charP_of_injective_algebraMap (algebraMap k _).injective _
  have := infinite_places (k := k) (F := Y.F)
  obtain ⟨V₀, c₀, u₀⟩ : ∃ (V : Place k Y.F) (c : k), IsUnif V (x₀ - algebraMap k _ c) := f.infinite_compl.nonempty.imp fun _ => not_not.1
  have d1 : ∀ c, d (x₀ - algebraMap k _ c) = 1 := by simp [e]
  set x := x₀ - algebraMap k _ c₀ with hx
  have x0 := (kn _ _ u₀).1
  have sp : ∀ {V : Place k Y.F} {u}, IsUnif V u → ∀ a, ∃ v, exactFormsInCoordinate q d u v = d a := fun h a => let ⟨b, o⟩ := exists_eq_sum_pow_char_mul_pow (p := q + 1) h a; ⟨_, (derivation_sum_eq_exactFormsInCoordinate d b).symm.trans (congrArg d o.symm)⟩
  have ex : ∀ v, ∃ a, d a = exactFormsInCoordinate q d x v := fun v => ⟨_, derivation_sum_eq_exactFormsInCoordinate d (Fin.cons 0 v)⟩
  choose u y h1 h2 h3 h4 h5 using fun V : Place k Y.F => show ∃ u y, IsUnif V u ∧ y ∈ V.1 ∧ d y = d u ∧ (∀ a, ∃ v, exactFormsInCoordinate q d y v = d a) ∧ ((∃ c, IsUnif V (x₀ - algebraMap k _ c)) → y = x) from by
    by_cases o : ∃ c, IsUnif V (x₀ - algebraMap k _ c)
    · obtain ⟨c, o⟩ := o
      refine ⟨_, x, o, ?_, (d1 _).trans (d1 _).symm, sp u₀, fun _ => rfl⟩
      simpa using add_mem (exists_linear_functional_at_place o).choose_spec.s1 (V.2.1 (c - c₀))
    · obtain ⟨u, h⟩ := exists_isUnif_thm V
      exact ⟨u, u, h, (exists_linear_functional_at_place h).choose_spec.s1, rfl, sp h, fun w => (o w).elim⟩
  have y0 : ∀ V, d (y V) ≠ 0 := fun V => h3 V ▸ (kn V _ (h1 V)).1
  choose w hw using fun V j => show ∃ w, exactFormsInCoordinate q d (y V) w = exactFormsInCoordinate q d x (Pi.single j 1) from let ⟨a, o⟩ := ex _; o ▸ h4 V a
  let M : Place k Y.F → Matrix (Fin q) (Fin q) Y.F := fun V => (of (w V))ᵀ
  have hM : ∀ V v, exactFormsInCoordinate q d (y V) (M V *ᵥ v) = exactFormsInCoordinate q d x v := fun V v => by
    rw [mulVec_transpose, vecMul_eq_sum, map_sum]
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smulₛₗ, map_smulₛₗ, ← hw V]; rfl
  have key : ∀ V (n : ℤ) v, (∀ i, OrderAtPlaceBound V (-n) (v i)) ↔ OrderAtPlaceBound V (-(K V + (q + 1 : ℕ) * n)) (exactFormsInCoordinate q d (y V) v) := fun V n v => by
    obtain ⟨r, L⟩ := exists_linear_functional_at_place (h1 V)
    refine .trans (b := exactFormsInCoordinate q d (y V) (u V ^ n • v) / d (y V) ∈ V.1) ⟨fun a => ?_, fun a i => (ord_ge_neg_iff_pow_mul_mem (h1 V) n _).2 ?_⟩ ?_
    · exact (mul_div_cancel_right₀ _ (y0 V)).symm.subst (motive := (· ∈ V.1)) (sum_mem fun i _ => mul_mem (L.sm _ (pow_mem ((ord_ge_neg_iff_pow_mul_mem (h1 V) n _).1 (a i)) _)) (pow_mem (h2 V) _))
    · have : _ ∈ V.1 := pow_mem_of_exactFormsInCoordinate_div_mem d ⟨V.1.toSubring.toAddSubmonoid, fun c _ o => L.sm c o⟩ (y0 V) (fun b o => ⟨V.1.mul_mem _ _ (h2 V) o, show _ ∈ V.1 from h3 V ▸ L.reg d o (exists_eq_sum_pow_char_mul_pow (p := q + 1) (h1 V) b)⟩) a i
      rw [mem_iff_ord, ord_pow] at this
      exact (mem_iff_ord _ _).2 (nonneg_of_mul_nonneg_right this (by positivity))
    · rw [map_smulₛₗ, frobenius_def, smul_eq_mul]
      generalize exactFormsInCoordinate q d (y V) v = a
      by_cases z : a = 0
      · simp [OrderAtPlaceBound, z]
      have s := pow_ne_zero (q + 1) (zpow_ne_zero n (h1 V).1)
      rw [OrderAtPlaceBound, or_iff_right z, mem_iff_ord, ord_div V (mul_ne_zero s z) (y0 V), ord_mul V s z, ord_pow, ord_zpow, ord_unif V (h1 V), mul_one, h3, (kn V _ (h1 V)).2]
      omega
  have i0 := fun v => map_ne_zero_iff (x := v) _ (exactFormsInCoordinate_injective (q := q) d x0)
  refine ⟨M, ⟨fun V z => ?_, f.subset fun V o c => o ?_⟩, fun E => ⟨fun ⟨v, v0, b⟩ => ?_, fun ⟨a, a0, b⟩ => ?_⟩⟩
  · obtain ⟨v, v0, b⟩ := (exists_mulVec_eq_zero_iff (M := M V)).2 z
    exact (i0 v).2 v0 (by rw [← hM V, b, map_zero])
  · exact mulVec_injective (a₁ := M V) (funext fun v => (exactFormsInCoordinate_injective d x0 (h5 V c ▸ hM V v)).trans (one_mulVec v).symm)
  · obtain ⟨a, o⟩ := ex v
    have z := (i0 v).2 v0
    refine ⟨a, o ▸ z, .inr fun V => ?_⟩
    have := (key V _ _).1 (b V)
    rw [hM] at this
    simpa [o] using this.resolve_left z
  · obtain ⟨v, o⟩ := sp u₀ a
    refine ⟨v, (i0 v).1 (o ▸ a0), fun V => (key V _ (M V *ᵥ v)).2 (.inr ?_)⟩
    rw [hM, o]
    simpa using b.resolve_left a0 V
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
