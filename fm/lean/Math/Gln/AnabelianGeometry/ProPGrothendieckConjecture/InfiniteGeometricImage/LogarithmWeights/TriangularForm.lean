import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.GradedMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
section
variable {k : Type} [Field k] {α β : k} {r : ℕ} {μ : Fin r → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
theorem cf_zero_mul_of_const {f g : PolynomialPowerSeries k⟦X⟧} (h : ∀ n, cf 0 (n + 1) 0 f = 0) (n) : cf 0 n 0 (f * g) = cf 0 0 0 f * cf 0 n 0 g := by cases n <;> simp [polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ, h]
variable (B) in
def tD : Module.End k (Fin r → PolynomialPowerSeries k⟦X⟧) := B.mulVecLin.restrictScalars k + aw.compLeft _
theorem tD_apply_eq_sum_add_X_mul (y a) : tD B y a = ∑ b, B a b * y b + X * dw (y a) := rfl
theorem tD_mem_hw (w : ∀ a b, B a b ∈ hw α α (μ b + (α - α) - μ a)) {c y} (m : y ∈ WeightVectorSubmodule α α μ c) (a) : tD B y a ∈ hw α α (c - μ a) :=
  tD_apply_eq_sum_add_X_mul y a ▸ add_mem (sum_mem fun b _ => mul_mem_weightSpace (c' := c - μ b) (d := c - μ a) (w a b) (mem_hw_iff_coeff_eq_zero.2 fun i n j o => (mem_Fw_iff_coeff_eq_zero ..).1 m _ _ _ _ fun e => o (eq_sub_of_add_eq e.2)) (by ring)) (mem_hw_iff_coeff_eq_zero.2 fun i n j o => by
    cases j
    exacts [cf_zero_X_mul, by rw [cf_succ_X_mul, cf_dw_eq_succ_mul, (mem_Fw_iff_coeff_eq_zero ..).1 m _ _ _ _ fun e => o (by have := e.2; push_cast at this ⊢; linear_combination this), mul_zero]])
theorem exists_triangular_form (w : ∀ a b, B a b ∈ hw α α (μ b + (α - α) - μ a)) (R : ℕ → k → (Fin r → PolynomialPowerSeries k⟦X⟧) → Prop) (N : ℕ) (r0 : ∀ c y, R 0 c y → cf 0 0 0 ∘ y = 0)
    (r1 : ∀ s c l, ∀ y ∈ WeightVectorSubmodule α α μ l, R (s + 1) c y → ∀ n, R s c (lc n ∘ (tD B y - c • y))) (r2 : Submodule.span k {x | ∃ c l, ∃ y ∈ WeightVectorSubmodule α α μ l, R N c y ∧ cf 0 0 0 ∘ y = x} = ⊤) :
    ∃ (g B' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (c : _ → k) (o : _ → ℕ), IsUnit g ∧ IsWeightZeroMatrix α α μ μ g ∧ ∀ b, g *ᵥ B'ᵀ b = tD B (gᵀ b) ∧ o b < N ∧ R (o b + 1) (c b) (gᵀ b) ∧ ∀ a, B' a b ∈ hw α α (μ b + (α - α) - μ a) ∧
      ∀ n, cf 0 n 0 (B' a b - if a = b then c a • 1 else 0) ≠ 0 → o a < o b := by
  obtain ⟨P, o, u, p, q⟩ := exists_basis_adapted_to_flag₂ (fun s => {x | ∃ c l, ∃ y ∈ WeightVectorSubmodule α α μ l, R s c y ∧ cf 0 0 0 ∘ y = x}) (fun _ ⟨c, _, y, _, a, b⟩ => b.symm.trans (r0 c y a)) N r2
  choose c l y y1 y2 y3 using fun b => (p b).2
  obtain ⟨σ, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((det_apply Pᵀ).symm.trans_ne (det_transpose P ▸ ((isUnit_iff_isUnit_det _).1 u).ne_zero))
  replace y1 : ∀ b, y (σ b) ∈ WeightVectorSubmodule α α μ (μ b) := fun b => (show μ b = l (σ b) by simpa using (not_not.1 (mt ((mem_Fw_iff_coeff_eq_zero ..).1 (y1 (σ b)) b 0 0 0) ((congrFun (y3 _) b).trans_ne (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul e) b (Finset.mem_univ b))))).2) ▸ y1 _
  obtain ⟨g, hg⟩ : ∃ g : Matrix _ _ _, ∀ b, gᵀ b = y (σ b) := ⟨(of (y ∘ σ))ᵀ, fun _ => rfl⟩
  have g1 : IsWeightZeroMatrix α α μ μ g := fun a b i n j o => not_not.1 (mt ((mem_Fw_iff_coeff_eq_zero ..).1 (hg b ▸ y1 b) a i n j) o)
  have g2 : ∀ a b, cf 0 0 0 (g a b) = P a (σ b) := fun a b => congrFun (hg b ▸ y3 (σ b)) a
  have g3 : IsUnit g := by
    rw [← g1.io]
    refine ((isUnit_iff_isUnit_det _).2 (isUnit_iff_constantCoeff.2 (isUnit_iff_constantCoeff.2 ?_))).map io.mapMatrix
    rw [RingHom.map_det, RingHom.map_det, show RingHom.mapMatrix _ _ = P.submatrix id σ from Matrix.ext fun a b => Eq.trans (by rw [cf, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff]; rfl) (g2 a b), det_permute']
    exact ((Units.isUnit _).map (Int.castRingHom k)).mul ((isUnit_iff_isUnit_det _).1 u)
  choose z hz using fun b => mulVec_surjective_iff_isUnit.2 g3 (tD B (gᵀ b))
  refine ⟨g, (of z)ᵀ, c ∘ σ, o ∘ σ, g3, g1, fun b => ⟨hz b, (p _).1, hg b ▸ y2 _, fun a => ⟨mem_hw_iff_coeff_eq_zero.2 fun i n j e => ?_, fun n e => not_le.1 fun v => e ?_⟩⟩⟩
  · have : wt α α μ (μ b) (z b) = z b := mulVec_injective_of_isUnit g3 (by
      rw [← g1.wt, hz]; exact funext fun a => polynomialPowerSeries_coeff_ext fun i n j => (cf_wt_eq_ite ..).trans (ite_eq_left_iff.2 fun o => (mem_hw_iff_coeff_eq_zero.1 (tD_mem_hw w (hg b ▸ y1 b) a) i n j fun e => o (eq_sub_iff_add_eq.1 e)).symm))
    exact (congrArg (cf i n j <| · a) this).symm.trans ((cf_wt_eq_ite ..).trans (if_neg fun v => e (by linear_combination v)))
  have := q _ (p (σ b)).1.le (fun x => cf 0 n 0 ((z b - c (σ b) • (Pi.single b 1 : Fin r → PolynomialPowerSeries k⟦X⟧)) (σ.symm x))) ⟨_, μ b, _, (mem_Fw_iff_coeff_eq_zero ..).2 fun a i m j e => (cf_lc_eq_ite n).trans (ite_eq_right_iff.2 fun x => by
    rw [Pi.sub_apply, polynomialPowerSeries_coeff_sub, mem_hw_iff_coeff_eq_zero.1 (tD_mem_hw w (y1 b) a) i n j fun v => e ⟨x, eq_sub_iff_add_eq.1 v⟩, Pi.smul_apply, polynomialPowerSeries_coeff_smul, (mem_Fw_iff_coeff_eq_zero ..).1 (y1 b) a i n j fun v => e ⟨x, v.2⟩]; simp), r1 _ _ _ _ (y1 b) (y2 _) n, funext fun x => by
      rw [← hg, ← hz, show gᵀ b = g *ᵥ Pi.single b 1 from (mulVec_single_one g b).symm, ← mulVec_smul, ← mulVec_sub]
      refine ((cf_lc_eq_ite n).trans (if_pos rfl)).trans ((polynomialPowerSeries_coeff_sum _ _).trans (Fintype.sum_equiv σ _ _ fun a => ?_))
      rw [cf_zero_mul_of_const fun n => by_contra fun v => n.succ_ne_zero (g1 _ _ _ _ _ v).1, g2]
      simp⟩ _ v
  by_cases u : a = b <;> simpa [u] using this
theorem smul_mem_maxGenEigenspace_tD {c : k} (t s : ℕ) : ∀ (f : PolynomialPowerSeries k⟦X⟧) y, (∀ i ≥ t, ∀ n j, cf i n j f = 0) → ((tD B - c • 1) ^ s) y = 0 → f • y ∈ (tD B).maxGenEigenspace c := by
  induction t generalizing s with
  | zero => exact fun f y o _ => by simp [show f = 0 from polynomialPowerSeries_coeff_ext fun i n j => (o i i.zero_le n j).trans polynomialPowerSeries_coeff_zero.symm]
  | succ t ih =>
    induction s with
    | zero => exact fun f y _ o => by simp [show y = 0 from o]
    | succ s ih' => exact fun f y o u => ((Module.End.mem_maxGenEigenspace ..).1 (add_mem (ih _ (X * dw f) y (fun i l n j => by cases j <;> simp [o (i + 1) (by omega)]) u) (ih' f _ o u))).elim fun n e =>
        (Module.End.mem_maxGenEigenspace ..).2 ⟨n + 1, (congrArg (fun x => ((tD B - c • 1) ^ n) x) (funext fun a => show tD B (f • y) a - c • (f * y a) = X * dw f * y a + f * (tD B y a - c • y a) by
          simp only [tD_apply_eq_sum_add_X_mul, Pi.smul_apply, smul_eq_mul, polynomialPowerSeries_derivation_mul, mul_left_comm _ f, ← Finset.mul_sum]; simp only [Algebra.smul_def]; ring)).trans e⟩
end
theorem goodBasisAtPoint_holds : GoodBasisAtPoint := by
  intro k _ _ _ α β r a0 μ B m φ p s h l
  have w := mem_hw_of_iterate_Tm_eq_zero _ h
  obtain rfl | ne := eq_or_ne α β
  swap
  · refine ⟨1, B, isUnit_one, fun a b i n j o => ?_, Matrix.ext fun a b => by
      have : dw (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using polynomialPowerSeries_derivation_mul (f := (1 : PolynomialPowerSeries k⟦X⟧)) (g := 1)
      have : dw (0 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using polynomialPowerSeries_derivation_mul (f := (0 : PolynomialPowerSeries k⟦X⟧)) (g := 0)
      by_cases a = b <;> simp [*], good_matrix_of_triangular φ p w 0 (fun _ => rfl) 0 1 (fun _ => one_pos) (s.imp_right fun s => (s.2.resolve_left ne).le)
      (fun e => (s.elim (fun s => (p.trans s).ne e) fun s => (s.2.resolve_left ne).ne e).elim) fun _ => rfl⟩
    rw [one_apply, apply_ite (cf i n j), ← map_one io, cf_io_eq_ite] at o
    by_cases i = 0 <;> by_cases j = 0 <;> simp_all [coeff_one]
  have bd : ∀ c : k, ∃ t, ∀ d : ℕ, d * α = c → d < t := fun c => (em (∃ d : ℕ, d * α = c)).elim (fun ⟨d, e⟩ => ⟨d + 1, fun d' e' => Nat.lt_succ_of_le (Nat.cast_injective (mul_right_cancel₀ a0 (e'.trans e.symm))).le⟩) fun n => ⟨0, fun d e => (n ⟨d, e⟩).elim⟩
  have e1 : ∀ a, (Pi.single a (io (C (X ^ 0))) : Fin r → PolynomialPowerSeries k⟦X⟧) ∈ WeightVectorSubmodule α α μ (μ a) ∧ cf 0 0 0 ∘ (Pi.single a (io (C (X ^ 0))) : Fin r → PolynomialPowerSeries k⟦X⟧) = Pi.single a 1 := fun a =>
    ⟨(mem_Fw_iff_coeff_eq_zero ..).2 fun b l n j w => (sk_s a 0 b l n j).trans (if_neg fun e => w ⟨e.2.1, by simp [e.1, e.2.2.1, e.2.2.2]⟩), funext fun b => (sk_s a 0 b 0 0 0).trans (by simp [Pi.single_apply])⟩
  have tp : ∀ S : Submodule k (Fin r → k), (∀ a, Pi.single a 1 ∈ S) → S = ⊤ := fun S o => top_unique fun x _ => pi_eq_sum_univ' x ▸ S.sum_mem fun a _ => S.smul_mem _ (o a)
  obtain ⟨N, g, B', c, o, g1, g2, g3⟩ : ∃ (N : ℕ) (g B' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (c : _ → k) (o : _ → ℕ), IsUnit g ∧ IsWeightZeroMatrix α α μ μ g ∧ ∀ b, g *ᵥ B'ᵀ b = tD B (gᵀ b) ∧ o b < N ∧ ∀ a, (B' a b ≠ 0 → c a = c b) ∧ B' a b ∈ hw α α (μ b + (α - α) - μ a) ∧
      ∀ n, cf 0 n 0 (B' a b - if a = b then c a • 1 else 0) ≠ 0 → o a < o b := by
    have tm : ∀ j a b i n l, cf i n l ((Tm α α (α - α) μ μ)^[j] B a b) = (n + 1).ascFactorial j * cf i (n + j) l (B a b) := fun j a b i n l => by
      induction j generalizing n with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', Tm, of_apply, polynomialPowerSeries_coeff_add, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, ih, ih, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial, add_right_comm n 1 j, ← add_assoc]
        push_cast
        linear_combination ((n + 1).ascFactorial j : k) * mul_eq_zero.2 ((em _).imp sub_eq_zero.2 (mem_hw_iff_coeff_eq_zero.1 (w a b) i (n + j) l))
    obtain rfl | ⟨N, l⟩ := l rfl
    · have st : ∀ c, ∀ y ∈ WeightVectorSubmodule α α μ c, tD B y ∈ WeightVectorSubmodule α α μ c := fun c y m => (mem_Fw_iff_coeff_eq_zero ..).2 fun a i n j e => (em (n = 0)).elim (fun z => mem_hw_iff_coeff_eq_zero.1 (tD_mem_hw w m a) i n j fun v => e ⟨z, eq_sub_iff_add_eq.1 v⟩) fun z => by
        rw [show tD B y a = (B *ᵥ y) a + X * dw (y a) from rfl, polynomialPowerSeries_coeff_add, show cf i n j ((B *ᵥ y) a) = 0 from (mem_Fw_iff_coeff_eq_zero ..).1 (IsWeightZeroMatrix.lin (ν := μ) (B := B) (fun a b i n j o => ⟨by_contra fun z => o ((Nat.exists_eq_succ_of_ne_zero z).elim fun n e => e ▸ by
          simpa [Nat.ascFactorial_succ, n.cast_add_one_ne_zero] using (tm 1 a b i n j).symm.trans ((congrArg (cf i n j <| · a b) h).trans polynomialPowerSeries_coeff_zero)), by linear_combination not_not.1 (mt (mem_hw_iff_coeff_eq_zero.1 (w a b) i n j) o)⟩) c ⟨y, m⟩).2 a i n j e]
        cases j <;> simp [(mem_Fw_iff_coeff_eq_zero ..).1 m a (i + 1) n _ fun v => z v.1]
      obtain ⟨g, B', c, o, g1, g2, g3⟩ := exists_triangular_form w (fun s c y => ((tD B - c • 1) ^ s) y = 0) (Finset.univ.sup fun a => Module.finrank k (WeightVectorSubmodule α α μ (μ a))) (fun c y o => funext fun a => by simp [show y = 0 from o]) (fun s c l y m o n => by
        have := (mem_Fw_iff_coeff_eq_zero ..).1 (sub_mem (st l y m) (Submodule.smul_mem _ c m))
        obtain _ | n := n
        · exact (congrArg _ (funext fun a => polynomialPowerSeries_coeff_ext fun i n j => (cf_lc_eq_ite 0).trans ((em (n = 0)).elim (fun z => by simp [z]) fun z => (if_neg z).trans (this a i n j fun v => z v.1).symm))).trans o
        · exact (congrArg _ (funext fun a => polynomialPowerSeries_coeff_ext fun i n j => (cf_lc_eq_ite _).trans (by rw [this a i _ j (by simp)]; simp))).trans (map_zero _)) (tp _ fun a => by
        choose t ht using fun b => bd (μ a - μ b)
        have := Module.Finite.of_injective (LinearMap.pi fun x : Σ b, Fin (t b) × Fin (t b) => kc x.2.1 0 x.2.2 ∘ₗ .proj x.1 ∘ₗ (WeightVectorSubmodule α α μ (μ a)).subtype) ((injective_iff_map_eq_zero _).2 fun y o => Subtype.ext (funext fun b => polynomialPowerSeries_coeff_ext fun i n j => Eq.trans (by_contra fun z => by
          obtain ⟨rfl, u⟩ := not_not.1 (mt ((mem_Fw_iff_coeff_eq_zero ..).1 y.2 b i n j) z)
          have := ht b (i + j) (by push_cast; linear_combination u)
          exact z (congrFun o ⟨b, ⟨i, by omega⟩, j, by omega⟩)) polynomialPowerSeries_coeff_zero.symm))
        rw [← (e1 a).2]
        refine Submodule.mem_comap.1 ((Module.End.iSup_maxGenEigenspace_eq_top ((tD B).restrict (st _))).ge.trans (iSup_le (a := Submodule.comap ((kc 0 0 0).compLeft _ ∘ₗ (WeightVectorSubmodule α α μ (μ a)).subtype) _) fun c y m => ?_) (x := ⟨_, (e1 a).1⟩) trivial)
        refine Submodule.subset_span ⟨c, _, y, y.2, ?_, rfl⟩
        rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_restrict] at m
        exact Module.End.mem_genEigenspace_nat.1 (((tD B).genEigenspace c).monotone (Nat.cast_le.2 (Finset.le_sup (f := fun a => Module.finrank k (WeightVectorSubmodule α α μ (μ a))) (Finset.mem_univ a))) m))
      refine ⟨_, g, B', c, o, g1, g2, fun b => ⟨(g3 b).1, (g3 b).2.1, fun a => ⟨Not.imp_symm fun n => ?_, (g3 b).2.2.2 a⟩⟩⟩
      have z : ∀ x, B' x b • gᵀ x ∈ (tD B).maxGenEigenspace (c x) := fun x => (bd (μ b + (α - α) - μ x)).elim fun t ht => smul_mem_maxGenEigenspace_tD t _ _ _ (fun i l n j => mem_hw_iff_coeff_eq_zero.1 ((g3 b).2.2.2 x).1 i n j fun e => (ht (i + j) (by push_cast; linear_combination e)).not_ge (l.le.trans le_self_add)) (g3 x).2.2.1
      have sm : ∀ y, g *ᵥ y = ∑ x, y x • gᵀ x := fun y => funext fun a => by simp [mulVec, dotProduct, mul_comm]
      have := Submodule.disjoint_def.1 ((tD B).independent_maxGenEigenspace (c a)) (g *ᵥ fun x => if c x = c a then B' x b else 0) (sm _ ▸ sum_mem fun x _ => by
        split_ifs with u
        exacts [u ▸ z x, by simp]) (by
        rw [show (fun x => if c x = c a then B' x b else 0) = B'ᵀ b - fun x => if c x = c a then 0 else B' x b from funext fun x => by by_cases c x = c a <;> simp [*], mulVec_sub, (g3 b).1, sm]
        refine sub_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (Ne.symm n) (Module.End.mapsTo_maxGenEigenspace_of_comm rfl _ ((Module.End.mem_maxGenEigenspace ..).2 ⟨_, (g3 b).2.2.1⟩)))) (sum_mem fun x _ => ?_)
        split_ifs with u
        exacts [by simp, Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem u (z x))])
      simpa using congrFun (mulVec_injective_of_isUnit g1 (this.trans (mulVec_zero g).symm)) a
    have wd : ∀ (l : List ℕ) x, cf 0 0 0 ∘ l.foldr (de α α μ B) x = ((l.map Nat.factorial).prod : k) • (l.map fun n => B.map (cf 0 n 0)).prod *ᵥ (cf 0 0 0 ∘ x) := fun l x => l.rec (by simp) fun n l ih => by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul, mul_smul, ← mulVec_mulVec, ← mulVec_smul, ← ih]
      clear ih
      exact funext fun a => by by_cases o : n = 0 <;> simp [de, mulVec, dotProduct, polynomialPowerSeries_coeff_mul, -sub_self, tm, Finset.mul_sum, mul_assoc, o, show cf 0 0 0 (X : PolynomialPowerSeries k⟦X⟧) = 0 by simp [cf]]
    obtain ⟨g, B', c, o, g1, g2, g3⟩ := exists_triangular_form w (fun s c y => c = 0 ∧ ∀ l : List ℕ, l.length = s → (l.map fun n => B.map (cf 0 n 0)).prod *ᵥ (cf 0 0 0 ∘ y) = 0) N (fun c y o => by simpa using o.2 [] rfl) (fun s c l y m o n => ⟨o.1, fun l e => by
      rw [← o.2 (l ++ [n]) (by simp [e]), List.map_append, List.prod_append, ← mulVec_mulVec]
      exact congrArg _ (funext fun a => by simp [o.1, tD_apply_eq_sum_add_X_mul, mulVec, dotProduct, show ∀ b, cf 0 n 0 (B a b * y b) = cf 0 n 0 (B a b) * cf 0 0 0 (y b) from fun b => by
        rw [mul_comm, cf_zero_mul_of_const fun n => (mem_Fw_iff_coeff_eq_zero ..).1 m b 0 (n + 1) 0 (by simp), mul_comm]])⟩)
      (tp _ fun a => Submodule.subset_span ⟨0, _, _, (e1 a).1, ⟨rfl, fun l' e => (smul_eq_zero.1 ((wd l' _).symm.trans (funext fun b => l l' e _ b 0 0 0 one_pos))).resolve_left (by simp [Nat.factorial_ne_zero])⟩, (e1 a).2⟩)
    exact ⟨N, g, B', c, o, g1, g2, fun b => ⟨(g3 b).1, (g3 b).2.1, fun a => ⟨fun _ => (g3 a).2.2.1.1.trans (g3 b).2.2.1.1.symm, (g3 b).2.2.2 a⟩⟩⟩
  exact ⟨g, B', g1, g2, Matrix.ext fun a b => congrFun (g3 b).1 a, good_matrix_of_triangular φ p (fun a b => ((g3 b).2.2 a).2.1) c (· rfl |>.elim) (N - o ·) (N + 1) (fun a => Nat.sub_lt_succ _ _) (.inr le_rfl)
    (fun _ a b => ⟨((g3 b).2.2 a).1, fun n z => Nat.sub_lt_sub_left (g3 a).2.1 (((g3 b).2.2 a).2.2 n z)⟩) (· rfl |>.elim)⟩
end ProPGrothendieck.SO.P
