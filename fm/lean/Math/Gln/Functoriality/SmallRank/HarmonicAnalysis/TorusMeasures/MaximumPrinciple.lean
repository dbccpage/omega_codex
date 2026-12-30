import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepSetMaximumPrinciple
variable {n : ℕ}

theorem avg_eq {ι : Type*} (s : Finset ι) (a g : ι → ℝ) (c : ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hg : ∀ i ∈ s, g i ≤ c) (h : (∑ i ∈ s, a i) * c = ∑ i ∈ s, a i * g i) : ∀ i ∈ s, g i = c := by
  have h0 : ∑ i ∈ s, a i * (c - g i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; linarith
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (ha j hj).le (sub_nonneg.2 (hg j hj)))).1 h0 i hi
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (ha i hi).ne'
  · linarith

theorem exists_top (F : W n → ℝ) (V : Finset ℝ) (hV : ∀ᶠ M in deep n, F M ∈ V) :
    ∃ c, (∃ᶠ M in deep n, F M = c) ∧ ∀ᶠ M in deep n, F M ≤ c := by
  let V0 := V.filter fun v => ∃ᶠ M in deep n, F M = v
  have hout : ∀ᶠ M in deep n, ∀ v ∈ V, v ∉ V0 → F M ≠ v := by
    refine (Filter.eventually_all_finset V).2 fun v hv => ?_
    by_cases h : v ∈ V0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have : ¬ ∃ᶠ M in deep n, F M = v := fun h' => h (Finset.mem_filter.2 ⟨hv, h'⟩)
      exact (Filter.not_frequently.1 this).mono fun M hM _ => hM
  have hin : ∀ᶠ M in deep n, F M ∈ V0 := by
    filter_upwards [hV, hout] with M h1 h2
    by_contra h3; exact h2 _ h1 h3 rfl
  have hne : V0.Nonempty := by
    obtain ⟨M, h, _⟩ := deep_diff hin 0
    exact ⟨_, h⟩
  exact ⟨V0.max' hne, (Finset.mem_filter.1 (V0.max'_mem hne)).2,
    hin.mono fun M hM => V0.le_max' _ hM⟩

theorem eventually_const_of_biharmonic (F : W n → ℝ) (V : Finset ℝ) (a b : Fin n → ℝ) (ha : ∀ r, 0 < a r) (hb : ∀ r, 0 < b r)
    (h : ∀ᶠ M in deep n, F M ∈ V ∧ (∑ r, a r) * F M = ∑ r, a r * F (M + er r) ∧
      (∑ r, b r) * F M = ∑ r, b r * F (M - er r)) : ∃ c, ∀ᶠ M in deep n, F M = c := by
  obtain ⟨c, hfr, hle⟩ := exists_top F V (h.mono fun M hM => hM.1)
  have hup : ∀ᶠ M in deep n, ∀ r, F (M + er r) ≤ c :=
    eventually_all.2 fun r => deep_shift_ev (er r) hle
  have hdn : ∀ᶠ M in deep n, ∀ r, F (M - er r) ≤ c :=
    eventually_all.2 fun r => (deep_shift_ev (-er r) hle).mono fun M hM => by
      rw [sub_eq_add_neg]; exact hM
  obtain ⟨D, hD, hpD, hcon⟩ := deep_conn (h.and (hup.and hdn))
  obtain ⟨M₀, hM₀c, hM₀D⟩ := (hfr.and_eventually hD).exists
  refine ⟨c, Filter.mem_of_superset hD fun M hM => hcon (fun M => F M = c) M₀ hM₀D hM₀c ?_ M hM⟩
  intro M hM r hMr
  show F M = c ↔ F (M + er r) = c
  constructor
  · intro hc
    have hh := hpD M hM
    exact avg_eq Finset.univ a (fun r => F (M + er r)) c (fun r _ => ha r) (fun r _ => hh.2.1 r)
      (by rw [← hc]; exact hh.1.2.1) r (Finset.mem_univ _)
  · intro hc
    have hh := hpD _ hMr
    have h2 := avg_eq Finset.univ b (fun r' => F (M + er r - er r')) c (fun r _ => hb r)
      (fun r _ => hh.2.2 r) (by rw [← hc]; exact hh.1.2.2) r (Finset.mem_univ _)
    simpa using h2

def chi (x : Fin n → ℝˣ) : IntLaurentPolynomialRing n →+* ℝ := (AddMonoidAlgebra.lift ℤ ℝ (W n)
  { toFun := fun w => ((∏ i, x i ^ (Multiplicative.toAdd w i) : ℝˣ) : ℝ)
    map_one' := by simp
    map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }).toRingHom

theorem evalRealUnits_monomial (x : Fin n → ℝˣ) (w : W n) : chi x (laurentMonomial₃ w) = ((∏ i, x i ^ w i : ℝˣ) : ℝ) := by
  simp [chi, laurentMonomial₃, AddMonoidAlgebra.lift_single]

theorem chi_eq (x : Fin n → ℝˣ) (f : IntLaurentPolynomialRing n) :
    chi x f = f.coeff.sum fun w c => (c : ℝ) * chi x (laurentMonomial₃ w) := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  simp only [Finsupp.sum, map_sum, zsmul_eq_mul, map_mul, map_intCast]

theorem evalRealUnits_variable (x : Fin n → ℝˣ) (r : Fin n) : chi x (laurentMonomial₃ (er r)) = x r := by
  rw [evalRealUnits_monomial, Finset.prod_eq_single r (fun i _ hi => by simp [er, hi]) (by simp)]
  simp [er]

theorem evalRealUnits_inv_variable (x : Fin n → ℝˣ) (r : Fin n) : chi x (laurentMonomial₃ (-er r)) = (((x r)⁻¹ : ℝˣ) : ℝ) := by
  rw [evalRealUnits_monomial, Finset.prod_eq_single r (fun i _ hi => by simp [er, hi]) (by simp)]
  simp [er]

theorem prod_zpow' {ι : Type*} (s : Finset ι) (T : ℝ) (hT : T ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, T ^ e i = T ^ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hT]

theorem exists_pos (f : IntLaurentPolynomialRing n) (hf : f ≠ 0) :
    ∃ x : Fin n → ℝˣ, (∀ i, 0 < (x i : ℝ)) ∧ chi x f ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_sep f.coeff.support
  set S := f.coeff.support with hS
  let N : ℕ := ∑ w ∈ S, (dot w d).natAbs
  have hN : ∀ w ∈ S, ((dot w d + N).toNat : ℤ) = dot w d + N := fun w hw => by
    have : (dot w d).natAbs ≤ N :=
      Finset.single_le_sum (f := fun w => (dot w d).natAbs) (fun _ _ => Nat.zero_le _) hw
    apply Int.toNat_of_nonneg; omega
  let q : Polynomial ℝ := ∑ w ∈ S, Polynomial.C (f.coeff w : ℝ) * Polynomial.X ^ (dot w d + N).toNat
  obtain ⟨w₀, hw₀⟩ := exists_coeff_ne hf
  have hw₀S : w₀ ∈ S := Finsupp.mem_support_iff.2 hw₀
  have hq : q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff (dot w₀ d + N).toNat) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single w₀] at hc
    · simp at hc; exact hw₀ hc
    · intro w hw hne
      rw [if_neg]
      intro he
      apply hne; apply hd hw hw₀S
      have e1 := hN w hw; have e2 := hN w₀ hw₀S
      have e3 := congrArg (Nat.cast : ℕ → ℤ) he
      show dot w d = dot w₀ d
      linarith
    · intro h; exact absurd hw₀S h
  obtain ⟨T, hT, hTr⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff q.roots.toFinset.finite_toSet).nonempty
  have hT0 : (0 : ℝ) < T := hT
  let x : Fin n → ℝˣ := fun i => Units.mk0 (T ^ d i) (zpow_ne_zero _ hT0.ne')
  have hchi : ∀ w, chi x (laurentMonomial₃ w) = T ^ dot w d := fun w => by
    rw [evalRealUnits_monomial, Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val, x, Units.val_mk0, ← zpow_mul]
    rw [prod_zpow' _ T hT0.ne']
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨x, fun i => zpow_pos hT0 _, fun h0 => hTr ?_⟩
  have hev : q.eval T = T ^ N * chi x f := by
    rw [chi_eq, Finsupp.sum, Finset.mul_sum]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hchi, ← zpow_natCast, hN w hw, zpow_add₀ hT0.ne', zpow_natCast]; ring
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot, hev, h0,
    mul_zero]

theorem exists_inj (S : Finset (IntLaurentPolynomialRing n)) :
    ∃ x : Fin n → ℝˣ, (∀ i, 0 < (x i : ℝ)) ∧ Set.InjOn (chi x) S := by
  let P : IntLaurentPolynomialRing n := ∏ p ∈ S.offDiag, (p.1 - p.2)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2
  obtain ⟨x, hx, h⟩ := exists_pos P hP
  refine ⟨x, hx, fun a ha b hb hab => ?_⟩
  by_contra hne
  apply h
  simp only [P, map_prod]
  exact Finset.prod_eq_zero (i := (a, b)) (Finset.mem_offDiag.2 ⟨ha, hb, hne⟩) (by simp [hab])

end DeepSetMaximumPrinciple
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

theorem evalTorus_variable_eq_fourier (t : T n) (i : Fin n) : ev t (laurentMonomial₃ (er i)) = fourier 1 (t i) := by
  simp [ev, laurentMonomial₃, er, AddMonoidAlgebra.lift_single, UnitAddTorus.mFourier_single]

theorem evalTorus_variableSum (t : T n) (I : Finset (Fin n)) : ev t (eI I) = ∑ i ∈ I, fourier 1 (t i) := by
  simp only [eI, map_sum, evalTorus_variable_eq_fourier]

theorem norm_four (x : UnitAddCircle) : ‖fourier 1 x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

theorem variableSum_ne_zero {I : Finset (Fin n)} (hI : I.Nonempty) : eI I ≠ 0 := by
  intro h
  have := evalTorus_variableSum (0 : T n) I
  rw [h, map_zero] at this
  simp at this
  exact hI.ne_empty (Finset.card_eq_zero.mp (by exact_mod_cast this.symm))

theorem ae_evalTorus_variableSum_ne_zero {I : Finset (Fin n)} (hI : I.Nonempty) : ∀ᵐ t ∂dz n, ev t (eI I) ≠ 0 :=
  ev_ne_zero_ae (variableSum_ne_zero hI)

theorem memLp_perm {f : T n → ℂ} (hf : MemLp f 2 (dz n)) (s : Perm (Fin n)) :
    MemLp (fun t => f (t ∘ s)) 2 (dz n) :=
  hf.comp_measurePreserving (measurePreserving_perm s)

theorem meas_ev (f : IntLaurentPolynomialRing n) : Measurable fun t : T n => ev t f := (continuous_ev f).measurable

theorem aestronglyMeasurable_div_of_continuous (f g : T n → ℂ) (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun t => f t / g t) (dz n) :=
  (hf.measurable.div hg.measurable).aestronglyMeasurable

theorem eval_swap_variableSum (t : T n) {I : Finset (Fin n)} {p q : Fin n} (hp : p ∈ I) (hq : q ∈ I) :
    ev (t ∘ swap p q) (eI I) = ev t (eI I) := by
  rw [evalTorus_variableSum, evalTorus_variableSum]
  refine Finset.sum_equiv (swap p q) (fun i => ?_) (fun i _ => rfl)
  rcases eq_or_ne i p with rfl | h1
  · simp [hp, hq]
  rcases eq_or_ne i q with rfl | h2
  · simp [hp, hq]
  rw [swap_apply_of_ne_of_ne h1 h2]

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

def RootQuotientFunction (I : Finset (Fin n)) (i j : Fin n) (t : T n) : ℂ :=
  (fourier 1 (t i) - fourier 1 (t j)) / ev t (eI I)

theorem memLp_rootQuotientFunction_swap {I : Finset (Fin n)} {a b : Fin n} (ha : a ∈ I) (hb : b ∈ I) {i j : Fin n}
    (h : MemLp (RootQuotientFunction I i j) 2 (dz n)) : MemLp (RootQuotientFunction I (swap a b i) (swap a b j)) 2 (dz n) := by
  have e : (fun t => RootQuotientFunction I i j (t ∘ swap a b)) = RootQuotientFunction I (swap a b i) (swap a b j) := funext fun t => by
    simp only [RootQuotientFunction, eval_swap_variableSum t ha hb, Function.comp_apply]
  rw [← e]; exact memLp_perm h _

theorem ev_swap_out (t : T n) {I' : Finset (Fin n)} {p q : Fin n} (hp : p ∈ I') (hq : q ∉ I') :
    ev (t ∘ swap p q) (eI I') = ev t (eI I') - fourier 1 (t p) + fourier 1 (t q) := by
  rw [evalTorus_variableSum, evalTorus_variableSum, ← Finset.add_sum_erase I' _ hp, ← Finset.add_sum_erase I' _ hp]
  have : ∑ x ∈ I'.erase p, fourier 1 ((t ∘ swap p q) x) = ∑ x ∈ I'.erase p, fourier 1 (t x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : x ≠ p := Finset.ne_of_mem_erase hx
    have h2 : x ≠ q := fun h => hq (h ▸ Finset.mem_of_mem_erase hx)
    simp [swap_apply_of_ne_of_ne h1 h2]
  rw [this]; simp; ring

theorem memLp_Hq_of_memLp_variableSum_div {I I' : Finset (Fin n)} (hs : I' ⊆ I) {p q : Fin n} (hp : p ∈ I') (hqI : q ∈ I)
    (hq : q ∉ I') (hg : MemLp (fun t => ev t (eI I') / ev t (eI I)) 2 (dz n)) :
    MemLp (RootQuotientFunction I p q) 2 (dz n) := by
  have h2 := hg.sub (memLp_perm hg (swap p q))
  have e : ((fun t => ev t (eI I') / ev t (eI I)) - fun t => ev (t ∘ swap p q) (eI I') / ev (t ∘ swap p q) (eI I))
      = RootQuotientFunction I p q := funext fun t => by
    simp only [Pi.sub_apply, RootQuotientFunction, eval_swap_variableSum t (hs hp) hqI, ev_swap_out t hp hq]
    rw [← sub_div]; congr 1; ring
  rw [← e]; exact h2

theorem memLp_rootQuotientFunction_of_pair {I : Finset (Fin n)} {p q : Fin n} (hp : p ∈ I) (hqI : q ∈ I) (hpq : p ≠ q)
    (h : MemLp (RootQuotientFunction I p q) 2 (dz n)) : ∀ i ∈ I, ∀ j ∈ I, MemLp (RootQuotientFunction I i j) 2 (dz n) := by
  have s1 : ∀ j ∈ I, j ≠ p → MemLp (RootQuotientFunction I p j) 2 (dz n) := by
    intro j hj hjp
    rcases eq_or_ne j q with rfl | hjq
    · exact h
    have := memLp_rootQuotientFunction_swap hqI hj h
    rwa [swap_apply_of_ne_of_ne hpq (Ne.symm hjp), swap_apply_left] at this
  have s2 : ∀ i ∈ I, ∀ j ∈ I, j ≠ p → i ≠ j → MemLp (RootQuotientFunction I i j) 2 (dz n) := by
    intro i hi j hj hjp hij
    rcases eq_or_ne i p with rfl | hip
    · exact s1 j hj hjp
    have := memLp_rootQuotientFunction_swap hp hi (s1 j hj hjp)
    rwa [swap_apply_left, swap_apply_of_ne_of_ne hjp (Ne.symm hij)] at this
  intro i hi j hj
  rcases eq_or_ne i j with rfl | hij
  · have e : RootQuotientFunction I i i = fun _ => 0 := funext fun t => by simp [RootQuotientFunction]
    rw [e]; exact memLp_const 0
  rcases eq_or_ne j p with rfl | hjp
  · have e : RootQuotientFunction I i j = -RootQuotientFunction I j i := funext fun t => by simp only [RootQuotientFunction, Pi.neg_apply]; ring
    rw [e]; exact (s2 j hj i hi hij (by first | exact hij | exact Ne.symm hij)).neg
  · exact s2 i hi j hj hjp hij

theorem memLp_z {I : Finset (Fin n)} (hI : I.Nonempty) {i : Fin n}
    (h : ∀ j ∈ I, MemLp (RootQuotientFunction I i j) 2 (dz n)) :
    MemLp (fun t => fourier 1 (t i) / ev t (eI I)) 2 (dz n) := by
  have hc : (I.card : ℂ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  have hR : MemLp (fun t => (1 / (I.card : ℂ)) * ((∑ j ∈ I, RootQuotientFunction I i j t) + 1)) 2 (dz n) :=
    ((memLp_finsetSum I h).add (memLp_const 1)).const_mul _
  refine hR.ae_eq ?_
  filter_upwards [ae_evalTorus_variableSum_ne_zero hI] with t ht
  simp only [RootQuotientFunction, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← evalTorus_variableSum]
  field_simp
  ring

theorem l2'_core : L2' := by
  intro hL n I I' hI
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : ¬ MemLp (fun t => 1 / ev t (eI I)) 2 (dz n) := by
    simpa using hL n 0 I hI
  refine ⟨h1, fun hne hsub hg => h1 ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hqI, hqI'⟩ := Finset.exists_of_ssubset hsub
  have hpq : p ≠ q := fun h => hqI' (h ▸ hp)
  have hall := memLp_rootQuotientFunction_of_pair (hsub.subset hp) hqI hpq (memLp_Hq_of_memLp_variableSum_div hsub.subset hp hqI hqI' hg)
  have hz := memLp_z hIne (hall p (hsub.subset hp))
  refine hz.of_le (aestronglyMeasurable_div_of_continuous _ _ continuous_const (continuous_ev _)) (ae_of_all _ fun t => ?_)
  rw [norm_div, norm_div, norm_four, norm_one]

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

theorem f_eq (x : UnitAddCircle) : fourier 1 x = (AddCircle.toCircle x : ℂ) := by
  rw [fourier_one]

theorem f_inj {x y : UnitAddCircle} (h : fourier 1 x = fourier 1 y) : x = y := by
  rw [f_eq, f_eq] at h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.coe_inj.mp h)

theorem f_add (x y : UnitAddCircle) : fourier 1 (x + y) = fourier 1 x * fourier 1 y := by
  rw [f_eq, f_eq, f_eq, AddCircle.toCircle_add, Circle.coe_mul]

theorem f_coe (x : ℝ) : fourier 1 (x : UnitAddCircle) = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]; push_cast; ring_nf

theorem f_sub_one (z : UnitAddCircle) : ‖fourier 1 z - 1‖ ≤ 2 * Real.pi * ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hx : ((x - round x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  have hn : ‖((x : ℝ) : UnitAddCircle)‖ = |x - round x| := by
    simpa using AddCircle.norm_eq (p := (1 : ℝ)) (x := x)
  change ‖fourier 1 ((x : ℝ) : UnitAddCircle) - 1‖ ≤ _
  rw [hn, ← hx, f_coe]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

theorem f_lip (x y : UnitAddCircle) : ‖fourier 1 x - fourier 1 y‖ ≤ 2 * Real.pi * ‖x - y‖ := by
  have e : fourier 1 x - fourier 1 y = (fourier 1 (x - y) - 1) * fourier 1 y := by
    rw [sub_mul, ← f_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, norm_four, mul_one]
  exact f_sub_one _

theorem f_surj {u : ℂ} (hu : ‖u‖ = 1) : ∃ x : UnitAddCircle, fourier 1 x = u := by
  refine ⟨((Complex.arg u / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [f_coe]
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at this
  conv_rhs => rw [← this]
  congr 1; push_cast; field_simp

theorem f_half (x : UnitAddCircle) : fourier 1 (x + ((1 / 2 : ℝ) : UnitAddCircle)) = - fourier 1 x := by
  rw [f_add, f_coe]
  have : Complex.I * ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]; ring

instance instInfiniteUnitAddCircle : Infinite UnitAddCircle := by
  refine Infinite.of_injective (fun k : ℕ => ((1 / ((k : ℝ) + 2) : ℝ) : UnitAddCircle)) fun k l h => ?_
  have hb : ∀ k : ℕ, |1 / ((k : ℝ) + 2)| ≤ |(1 : ℝ)| / 2 := fun k => by
    rw [abs_one, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h1 := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := 1 / ((k : ℝ) + 2)) one_ne_zero).2 (hb k)
  have h2 := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := 1 / ((l : ℝ) + 2)) one_ne_zero).2 (hb l)
  have h3 : |1 / ((k : ℝ) + 2)| = |1 / ((l : ℝ) + 2)| := by
    rw [← h1, ← h2]; exact congrArg _ h
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h3
  field_simp at h3
  exact_mod_cast (by linarith : (k : ℝ) = l)

theorem f_avoid (S : Finset ℂ) : ∃ x : UnitAddCircle, fourier 1 x ∉ S ∧
    fourier 1 (x + ((1 / 2 : ℝ) : UnitAddCircle)) ∉ S := by
  have hf : ({x : UnitAddCircle | fourier 1 x ∈ S} ∪
      {x | fourier 1 (x + ((1 / 2 : ℝ) : UnitAddCircle)) ∈ S}).Finite := by
    refine Set.Finite.union ?_ ?_
    · exact S.finite_toSet.preimage fun x _ y _ h => f_inj h
    · exact S.finite_toSet.preimage (f := fun x => fourier 1 (x + ((1 / 2 : ℝ) : UnitAddCircle)))
        fun x _ y _ h => add_right_cancel (f_inj h)
  obtain ⟨x, hx⟩ := hf.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hx
  exact ⟨x, hx⟩

theorem ev_Del (y : T n) : ev y (Del n) ≠ 0 ↔ ∀ p q, p ≠ q → fourier 1 (y p) ≠ fourier 1 (y q) := by
  simp only [Del, map_prod, map_sub, evalTorus_variable_eq_fourier, Finset.prod_ne_zero_iff, Finset.mem_offDiag,
    Finset.mem_univ, true_and, sub_ne_zero]
  exact ⟨fun h p q hpq => h (p, q) hpq, fun h a ha => h a.1 a.2 ha⟩

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

def jj (a b : Fin n) (v : UnitAddCircle × UnitAddCircle) : T n :=
  fun i => (if i = a then v.1 else 0) + (if i = b then v.2 else 0)

theorem continuous_twoCoordMap (a b : Fin n) : Continuous (jj a b) :=
  continuous_pi fun i => by unfold jj; split_ifs <;> fun_prop

abbrev rho : Measure (UnitAddCircle × UnitAddCircle) :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

def RatioNormSq (A B : IntLaurentPolynomialRing n) (x : T n) : ℝ≥0∞ := (‖ev x A‖ₑ / ‖ev x B‖ₑ) ^ 2

theorem measurable_ratioNormSq (A B : IntLaurentPolynomialRing n) : Measurable (RatioNormSq A B) :=
  ((meas_ev A).enorm.div (meas_ev B).enorm).pow_const 2

theorem lintegral_ratioNormSq_ne_top {A B : IntLaurentPolynomialRing n} (hB : B ≠ 0) (hf : MemLp (fun t => ev t A / ev t B) 2 (dz n)) :
    ∫⁻ x, RatioNormSq A B x ∂dz n ≠ ∞ := by
  have hI := hf.integrable_norm_pow two_ne_zero
  have h2 : ∫⁻ x, ‖‖ev x A / ev x B‖ ^ 2‖ₑ ∂dz n < ∞ := hI.2
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr_ae ?_) h2)
  filter_upwards [ev_ne_zero_ae hB] with x hx
  rw [RatioNormSq, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos (norm_pos_iff.2 hx),
    ← ENNReal.ofReal_pow (by positivity), ← ofReal_norm, norm_pow, norm_norm, norm_div]

theorem ae_slice (a b : Fin n) {F : T n → ℝ≥0∞} (hF : Measurable F) (h : ∫⁻ x, F x ∂dz n ≠ ∞) :
    ∀ᵐ t ∂dz n, ∫⁻ v, F (t + jj a b v) ∂rho < ∞ := by
  have hm : Measurable (fun p : T n × (UnitAddCircle × UnitAddCircle) => F (p.1 + jj a b p.2)) :=
    hF.comp (continuous_fst.add ((continuous_twoCoordMap a b).comp continuous_snd)).measurable
  refine ae_lt_top' (hm.lintegral_prod_right').aemeasurable ?_
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have e : ∀ v, ∫⁻ t, F (t + jj a b v) ∂dz n = ∫⁻ t, F t ∂dz n := fun v => by
    simp_rw [add_comm _ (jj a b v)]; exact lintegral_add_left_eq_self F (jj a b v)
  simp_rw [e]
  rw [lintegral_const, measure_univ, mul_one]; exact h

theorem norm_jj_sub_le_two_mul_dist (a b : Fin n) (v w : UnitAddCircle × UnitAddCircle) (i : Fin n) :
    ‖jj a b v i - jj a b w i‖ ≤ 2 * dist v w := by
  have h1 : ‖v.1 - w.1‖ ≤ dist v w := by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖v.2 - w.2‖ ≤ dist v w := by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  have key : jj a b v i - jj a b w i =
      (if i = a then v.1 - w.1 else 0) + (if i = b then v.2 - w.2 else 0) := by
    unfold jj; split_ifs <;> abel
  have e1 : ‖(if i = a then v.1 - w.1 else 0 : UnitAddCircle)‖ ≤ dist v w := by
    split_ifs
    · exact h1
    · simp
  have e2 : ‖(if i = b then v.2 - w.2 else 0 : UnitAddCircle)‖ ≤ dist v w := by
    split_ifs
    · exact h2
    · simp
  rw [key]; exact (norm_add_le _ _).trans (by linarith)

theorem evalTorus_variableSum_lipschitz (I : Finset (Fin n)) (a b : Fin n) (t : T n) (v w : UnitAddCircle × UnitAddCircle) :
    ‖ev (t + jj a b v) (eI I) - ev (t + jj a b w) (eI I)‖ ≤ 4 * Real.pi * I.card * dist v w := by
  rw [evalTorus_variableSum, evalTorus_variableSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ I, ‖fourier 1 ((t + jj a b v) i) - fourier 1 ((t + jj a b w) i)‖ ≤
      4 * Real.pi * dist v w := by
    intro i _
    refine (f_lip _ _).trans ?_
    have e : (t + jj a b v) i - (t + jj a b w) i = jj a b v i - jj a b w i := by
      simp only [Pi.add_apply]; abel
    rw [e]; nlinarith [norm_jj_sub_le_two_mul_dist a b v w i, Real.pi_pos]
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem haar_ball (x : UnitAddCircle) (s : ℝ) :
    AddCircle.haarAddCircle (Metric.closedBall x s) = ENNReal.ofReal (min 1 (2 * s)) := by
  have := AddCircle.volume_closedBall (T := 1) (x := x) s
  rw [AddCircle.volume_eq_smul_haarAddCircle] at this
  simpa using this

theorem rho_ball (v : UnitAddCircle × UnitAddCircle) (s : ℝ) :
    rho (Metric.closedBall v s) = ENNReal.ofReal (min 1 (2 * s)) * ENNReal.ofReal (min 1 (2 * s)) := by
  rw [← closedBall_prod_same, Measure.prod_prod, haar_ball, haar_ball]

theorem rho_tendsto (v : UnitAddCircle × UnitAddCircle) :
    Tendsto (rho ∘ fun s : ℝ => Metric.closedBall v s) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (min 1 (2 * s))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => ENNReal.ofReal (min 1 (2 * s)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  have := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) h1 (Or.inr ENNReal.zero_ne_top)
  rw [mul_zero] at this
  refine this.congr (fun s => ?_)
  simp [rho_ball]

theorem slice_top (I : Finset (Fin n)) (a b : Fin n) (A : IntLaurentPolynomialRing n) (t : T n)
    (v0 : UnitAddCircle × UnitAddCircle)
    (h0 : ev (t + jj a b v0) (eI I) = 0) (h1 : ev (t + jj a b v0) A ≠ 0) :
    ∫⁻ v, RatioNormSq A (eI I) (t + jj a b v) ∂rho = ∞ := by
  by_contra hfin
  set L : ℝ := 4 * Real.pi * I.card + 1 with hL
  have hLpos : 0 < L := by positivity
  set c : ℝ := ‖ev (t + jj a b v0) A‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 h1
  have hg : Continuous fun v => ev (t + jj a b v) A :=
    (continuous_ev A).comp (continuous_const.add (continuous_twoCoordMap a b))
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 hg v0 (c / 2) (by positivity)
  set K : ℝ≥0∞ := ENNReal.ofReal ((c / L) ^ 2) with hKdef
  have hK : 0 < K := ENNReal.ofReal_pos.2 (by positivity)
  have hbd : ∀ s : ℝ, 0 < s → s < δ → s < 1 / 2 →
      K ≤ ∫⁻ v in Metric.closedBall v0 s, RatioNormSq A (eI I) (t + jj a b v) ∂rho := by
    intro s hs hsδ hs2
    have hpt : ∀ v ∈ Metric.closedBall v0 s,
        ENNReal.ofReal (((c / 2) / (L * s)) ^ 2) ≤ RatioNormSq A (eI I) (t + jj a b v) := by
      intro v hv
      have hv' : dist v v0 ≤ s := hv
      have hgv : c / 2 ≤ ‖ev (t + jj a b v) A‖ := by
        have h3 := hδc v (lt_of_le_of_lt hv' hsδ)
        rw [dist_eq_norm] at h3
        have h4 := norm_sub_norm_le (ev (t + jj a b v0) A) (ev (t + jj a b v) A)
        rw [norm_sub_rev] at h4
        linarith
      have hev : ‖ev (t + jj a b v) (eI I)‖ ≤ L * s := by
        have h3 := evalTorus_variableSum_lipschitz I a b t v v0
        rw [h0, sub_zero] at h3
        refine h3.trans ?_
        have : (0:ℝ) ≤ 4 * Real.pi * I.card := by positivity
        nlinarith [dist_nonneg (x := v) (y := v0)]
      rw [RatioNormSq, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
      refine pow_le_pow_left₀ zero_le (ENNReal.div_le_div ?_ ?_) 2
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hgv
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hev
    refine le_trans ?_ (setLIntegral_mono
      ((measurable_ratioNormSq A _).comp (measurable_const.add (continuous_twoCoordMap a b).measurable)) hpt)
    rw [setLIntegral_const, rho_ball v0 s, min_eq_right (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have ht := tendsto_setLIntegral_zero hfin (rho_tendsto v0)
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), K ≤ ∫⁻ v in Metric.closedBall v0 s, RatioNormSq A (eI I) (t + jj a b v) ∂rho := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min δ (1 / 2) by positivity)] with s hs
    exact hbd s hs.1 (lt_of_lt_of_le hs.2 (min_le_left _ _)) (lt_of_lt_of_le hs.2 (min_le_right _ _))
  have := ge_of_tendsto ht hev
  exact absurd (lt_of_lt_of_le hK this) (lt_irrefl 0)

theorem not_good {I : Finset (Fin n)} (hI : I.Nonempty) {m : ℕ} (a b : Fin n)
    (hf : MemLp (fun t => ev t (Del n ^ m) / ev t (eI I)) 2 (dz n)) :
    ∀ᵐ t ∂dz n, ∀ v0, ev (t + jj a b v0) (eI I) = 0 → ev (t + jj a b v0) (Del n) = 0 := by
  filter_upwards [ae_slice a b (measurable_ratioNormSq _ _) (lintegral_ratioNormSq_ne_top (variableSum_ne_zero hI) hf)] with t ht v0 h0
  by_contra h1
  exact ht.ne (slice_top I a b _ t v0 h0 (by rw [map_pow]; exact pow_ne_zero _ h1))

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology ComplexConjugate
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

theorem roots {w : ℂ} (hw0 : w ≠ 0) (hw2 : ‖w‖ < 2) :
    ∃ u1 u2 : ℂ, ‖u1‖ = 1 ∧ ‖u2‖ = 1 ∧ u1 + u2 + w = 0 ∧ u1 ≠ u2 := by
  set r := ‖w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hw0
  set h := Real.sqrt (1 - r ^ 2 / 4) with hhdef
  have hh : h ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hhpos : 0 < h := Real.sqrt_pos.2 (by nlinarith)
  set ω : ℂ := w / (r : ℂ) with hωdef
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, ← hr, div_self hr0.ne']
  have hω0 : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; exact zero_ne_one hω
  have hz : ∀ s : ℝ, s ^ 2 = h ^ 2 → ‖((-r / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
    intro s hs
    rw [Complex.norm_add_mul_I, hs, hh]
    rw [show (-r / 2) ^ 2 + (1 - r ^ 2 / 4) = (1:ℝ) by ring, Real.sqrt_one]
  refine ⟨ω * (((-r / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I),
    ω * (((-r / 2 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, hω, hz h rfl, one_mul]
  · rw [norm_mul, hω, hz (-h) (by ring), one_mul]
  · have e : ω * (r : ℂ) = w := by rw [hωdef]; field_simp
    push_cast
    linear_combination (-1 : ℂ) * e
  · intro heq
    have h2 := mul_left_cancel₀ hω0 heq
    have h4 : h = -h := by
      have := congrArg Complex.im h2
      simpa using this
    linarith

theorem small_pt (K : Finset (Fin n)) : ∃ t : T n, ‖∑ i ∈ K, fourier 1 (t i)‖ ≤ 1 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k K hk ih =>
    obtain ⟨t, ht⟩ := ih
    set s := ∑ i ∈ K, fourier 1 (t i) with hsdef
    obtain ⟨u, hu1, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u + s‖ ≤ 1 := by
      by_cases hs : s = 0
      · exact ⟨1, by simp, by simp [hs]⟩
      · have hns : 0 < ‖s‖ := norm_pos_iff.2 hs
        have hnc : ((‖s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hns.ne'
        refine ⟨-(s / (‖s‖ : ℂ)), ?_, ?_⟩
        · rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self hns.ne']
        · have e : -(s / (‖s‖ : ℂ)) + s = s * (((‖s‖ - 1) / ‖s‖ : ℝ) : ℂ) := by
            push_cast; field_simp; ring
          rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hns]
          have : ‖s‖ * (|‖s‖ - 1| / ‖s‖) = |‖s‖ - 1| := by field_simp
          rw [this, abs_le]; constructor <;> linarith
    obtain ⟨x, hx⟩ := f_surj hu1
    refine ⟨Function.update t k x, ?_⟩
    rw [Finset.sum_insert hk, Function.update_self, hx]
    have : ∑ i ∈ K, fourier 1 (Function.update t k x i) = s := Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (by rintro rfl; exact hk hi)]
    rw [this]; exact hu

theorem evalTorus_inv_variable (t : T n) (i : Fin n) : ev t (laurentMonomial₃ (-er i)) = conj (fourier 1 (t i)) := by
  have h1 : ev t (laurentMonomial₃ (-er i)) * fourier 1 (t i) = 1 := by
    rw [← evalTorus_variable_eq_fourier, ← map_mul, laurentMonomial_mul_laurentMonomial, neg_add_cancel]
    show ev t (AddMonoidAlgebra.single 0 1) = 1
    rw [← AddMonoidAlgebra.one_def, map_one]
  have h2 : fourier 1 (t i) ≠ 0 := fun h => by
    have := norm_four (t i); rw [h, norm_zero] at this; exact zero_ne_one this
  rw [eq_inv_of_mul_eq_one_left h1, Complex.inv_eq_conj (norm_four _)]

def NormSqSubOneLaurent (K : Finset (Fin n)) (c : Fin n) : IntLaurentPolynomialRing n :=
  (laurentMonomial₃ (er c) + eI K) * (laurentMonomial₃ (-er c) + ∑ i ∈ K, laurentMonomial₃ (-er i)) - 1

theorem ev_Qc (K : Finset (Fin n)) (c : Fin n) (t : T n) :
    ev t (NormSqSubOneLaurent K c) = ((‖fourier 1 (t c) + ev t (eI K)‖ ^ 2 : ℝ) : ℂ) - 1 := by
  have e : ev t (laurentMonomial₃ (-er c) + ∑ i ∈ K, laurentMonomial₃ (-er i)) = conj (fourier 1 (t c) + ev t (eI K)) := by
    rw [map_add, map_sum, evalTorus_inv_variable, evalTorus_variableSum, map_add, map_sum]
    simp only [evalTorus_inv_variable]
  rw [NormSqSubOneLaurent, map_sub, map_mul, e, map_one, map_add, evalTorus_variable_eq_fourier, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem Qc_ne_zero {K : Finset (Fin n)} (hK : K.Nonempty) (c : Fin n) : NormSqSubOneLaurent K c ≠ 0 := by
  intro h
  have h0 := ev_Qc K c 0
  rw [h, map_zero, evalTorus_variableSum] at h0
  simp only [Pi.zero_apply, Finset.sum_const, nsmul_eq_mul, fourier_eval_zero, mul_one] at h0
  have hk : (1 : ℝ) ≤ K.card := by exact_mod_cast hK.card_pos
  have h1 : ‖(1 : ℂ) + (K.card : ℂ)‖ = 1 + K.card := by
    rw [show (1 : ℂ) + (K.card : ℂ) = ((1 + K.card : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h1] at h0
  have h2 : ((1 + (K.card : ℝ)) ^ 2 : ℝ) = 1 := by
    have := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this; linarith
  nlinarith

theorem ae_Qc {K : Finset (Fin n)} (hK : K.Nonempty) :
    ∀ᵐ t ∂dz n, ∀ c, ‖fourier 1 (t c) + ev t (eI K)‖ ≠ 1 := by
  rw [ae_all_iff]; intro c
  filter_upwards [ev_ne_zero_ae (Qc_ne_zero hK c)] with t ht h1
  rw [ev_Qc, h1] at ht; simp at ht

theorem ae_dist : ∀ᵐ t ∂dz n, ∀ c d, c ≠ d → fourier 1 (t c) ≠ fourier 1 (t d) := by
  rw [ae_all_iff]; intro c; rw [ae_all_iff]; intro d
  by_cases hcd : c = d
  · exact ae_of_all _ fun t h => absurd hcd h
  have hne : laurentMonomial₃ (er c) - laurentMonomial₃ (er d) ≠ (0 : IntLaurentPolynomialRing n) :=
    sub_ne_zero.2 fun h => hcd (basisWeight_injective (laurentMonomial_injective h))
  filter_upwards [ev_ne_zero_ae hne] with t ht _
  rw [map_sub, evalTorus_variable_eq_fourier, evalTorus_variable_eq_fourier, sub_ne_zero] at ht; exact ht

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

theorem add_jj_apply_eq_ite (t : T n) {a b : Fin n} (hab : a ≠ b) (α β : UnitAddCircle) (i : Fin n) :
    (t + jj a b (α - t a, β - t b)) i = if i = a then α else if i = b then β else t i := by
  by_cases h1 : i = a
  · subst h1; simp [jj, hab]
  by_cases h2 : i = b
  · subst h2; simp [jj, h1]
  simp [jj, h1, h2]

theorem good_of (I : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ I) (hb : b ∈ I)
    (t : T n) (α β : UnitAddCircle)
    (hs : fourier 1 α + fourier 1 β + ev t (eI ((I.erase a).erase b)) = 0)
    (hd0 : fourier 1 α ≠ fourier 1 β)
    (hd1 : ∀ c, c ≠ a → c ≠ b → fourier 1 α ≠ fourier 1 (t c) ∧ fourier 1 β ≠ fourier 1 (t c))
    (hd2 : ∀ c d, c ≠ d → fourier 1 (t c) ≠ fourier 1 (t d)) :
    ∃ v0, ev (t + jj a b v0) (eI I) = 0 ∧ ev (t + jj a b v0) (Del n) ≠ 0 := by
  refine ⟨(α - t a, β - t b), ?_, ?_⟩
  · rw [evalTorus_variableSum, ← Finset.add_sum_erase I _ ha,
      ← Finset.add_sum_erase (I.erase a) _ (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
    rw [add_jj_apply_eq_ite t hab, add_jj_apply_eq_ite t hab, if_pos rfl, if_neg hab.symm, if_pos rfl]
    rw [← hs, evalTorus_variableSum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : i ≠ b := Finset.ne_of_mem_erase hi
    have h2 : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    rw [add_jj_apply_eq_ite t hab, if_neg h2, if_neg h1]
  · rw [ev_Del]
    have cls : ∀ p, (p = a ∧ (t + jj a b (α - t a, β - t b)) p = α) ∨
        (p = b ∧ (t + jj a b (α - t a, β - t b)) p = β) ∨
        (p ≠ a ∧ p ≠ b ∧ (t + jj a b (α - t a, β - t b)) p = t p) := by
      intro p; rw [add_jj_apply_eq_ite t hab]
      by_cases h1 : p = a
      · exact Or.inl ⟨h1, if_pos h1⟩
      by_cases h2 : p = b
      · exact Or.inr (Or.inl ⟨h2, by rw [if_neg h1, if_pos h2]⟩)
      exact Or.inr (Or.inr ⟨h1, h2, by rw [if_neg h1, if_neg h2]⟩)
    intro p q hpq
    rcases cls p with ⟨hpa, hp⟩ | ⟨hpb, hp⟩ | ⟨hpa, hpb, hp⟩ <;>
    rcases cls q with ⟨hqa, hq⟩ | ⟨hqb, hq⟩ | ⟨hqa, hqb, hq⟩ <;> rw [hp, hq] <;>
    first
    | exact absurd (hpa.trans hqa.symm) hpq
    | exact absurd (hpb.trans hqb.symm) hpq
    | exact hd0
    | exact hd0.symm
    | exact (hd1 q hqa hqb).1
    | exact (hd1 q hqa hqb).2
    | exact (hd1 p hpa hpb).1.symm
    | exact (hd1 p hpa hpb).2.symm
    | exact hd2 p q hpq

theorem exists_regular_zero_variableSum (I : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ I) (hb : b ∈ I)
    (hK : (I.erase a).erase b = ∅) (t : T n)
    (hd2 : ∀ c d, c ≠ d → fourier 1 (t c) ≠ fourier 1 (t d)) :
    ∃ v0, ev (t + jj a b v0) (eI I) = 0 ∧ ev (t + jj a b v0) (Del n) ≠ 0 := by
  obtain ⟨α, h1, h2⟩ := f_avoid (Finset.univ.image fun c => fourier 1 (t c))
  have hα : fourier 1 α ≠ 0 := fun h => by
    have := norm_four α; rw [h, norm_zero] at this; exact zero_ne_one this
  refine good_of I hab ha hb t α (α + ((1 / 2 : ℝ) : UnitAddCircle)) ?_ ?_ ?_ hd2
  · rw [hK, f_half]; simp [eI]
  · rw [f_half]; intro h; apply hα; linear_combination h / 2
  · intro c _ _
    exact ⟨fun h => h1 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, h.symm⟩),
      fun h => h2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, h.symm⟩)⟩

theorem exists_regular_zero_variableSum_of_norm_ne_one (I : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ I) (hb : b ∈ I) (t : T n)
    (hw0 : ev t (eI ((I.erase a).erase b)) ≠ 0) (hw2 : ‖ev t (eI ((I.erase a).erase b))‖ < 2)
    (hq : ∀ c, ‖fourier 1 (t c) + ev t (eI ((I.erase a).erase b))‖ ≠ 1)
    (hd2 : ∀ c d, c ≠ d → fourier 1 (t c) ≠ fourier 1 (t d)) :
    ∃ v0, ev (t + jj a b v0) (eI I) = 0 ∧ ev (t + jj a b v0) (Del n) ≠ 0 := by
  obtain ⟨u1, u2, n1, n2, hs, hne⟩ := roots hw0 hw2
  obtain ⟨α, hα⟩ := f_surj n1
  obtain ⟨β, hβ⟩ := f_surj n2
  refine good_of I hab ha hb t α β (by rw [hα, hβ]; exact hs) (by rw [hα, hβ]; exact hne)
    (fun c _ _ => ⟨?_, ?_⟩) hd2
  · rw [hα]; intro h; apply hq c; rw [← h]
    rw [show u1 + ev t (eI ((I.erase a).erase b)) = -u2 by linear_combination hs, norm_neg, n2]
  · rw [hβ]; intro h; apply hq c; rw [← h]
    rw [show u2 + ev t (eI ((I.erase a).erase b)) = -u1 by linear_combination hs, norm_neg, n1]

theorem good_pos {I : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (ha : a ∈ I) (hb : b ∈ I) :
    ¬ ∀ᵐ t ∂dz n, ∀ v0, ev (t + jj a b v0) (eI I) = 0 → ev (t + jj a b v0) (Del n) = 0 := by
  intro h
  by_cases hK : (I.erase a).erase b = ∅
  · obtain ⟨t, ht1, ht2⟩ := (h.and ae_dist).exists
    obtain ⟨v0, h0, h1⟩ := exists_regular_zero_variableSum I hab ha hb hK t ht2
    exact h1 (ht1 v0 h0)
  · have hKn : ((I.erase a).erase b).Nonempty := Finset.nonempty_iff_ne_empty.2 hK
    have hO : IsOpen {t : T n | ‖ev t (eI ((I.erase a).erase b))‖ < 2} :=
      isOpen_lt (continuous_ev _).norm continuous_const
    obtain ⟨t0, ht0⟩ := small_pt ((I.erase a).erase b)
    have hpos : 0 < dz n {t : T n | ‖ev t (eI ((I.erase a).erase b))‖ < 2} :=
      hO.measure_pos _ ⟨t0, show ‖ev t0 (eI ((I.erase a).erase b))‖ < 2 by rw [evalTorus_variableSum]; linarith⟩
    have hnull : dz n {t : T n | ‖ev t (eI ((I.erase a).erase b))‖ < 2} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h, ae_dist, ae_Qc hKn, ae_evalTorus_variableSum_ne_zero hKn] with t ht1 ht2 ht3 ht4 ht5
      obtain ⟨v0, h0, h1⟩ := exists_regular_zero_variableSum_of_norm_ne_one I hab ha hb t ht4 ht5 ht3 ht2
      exact h1 (ht1 v0 h0)
    exact hpos.ne' hnull

theorem l2_core : L2 := by
  intro n m I hI hf
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
  exact good_pos hab ha hb (not_good (Finset.card_pos.1 (by omega)) a b hf)

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts

theorem l2 : L2 := LaurentSliceTopTerm.l2_core

theorem l2' : L2' := LaurentSliceTopTerm.l2'_core

end SchurFunctorLifts

end
