import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield}
def Big (π π' : UC K.K) (S : Finset (SymmetricPowerDeduction.Pl K)) : Prop := (∀ w, .inr w ∈ S) ∧
  ∀ v, Sum.inl v ∉ S → Unr (π.par (.inl v)) ∧ Unr (π'.par (.inl v))
abbrev pp (X : GaloisHodgeTateData) (π π' : UC K.K) : (world X).Fam K := tensorFamily₂ ((world X).par π) ((world X).par π')
structure Core (X : GaloisHodgeTateData) (π π' : UC K.K) (f g e Q : ℂ → ℂ) : Prop where
  df : Differentiable ℂ f
  dg : Differentiable ℂ g
  dQ : Differentiable ℂ Q
  Q2 : ∀ s : ℂ, 1 < s.re → Q s ≠ 0
  cases : ((∀ t : ℝ, π.dual ≠ π'.abs t) ∧ Q = 1 ∧
        ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C) ∨
      ∃ t : ℝ, π.dual = π'.abs t ∧ Q = fun s => (s - t * Complex.I) * (s - 1 - t * Complex.I)
  lam : ∀ S, Big π π' S → ∀ s : ℂ, 1 < s.re → f s * ∏ v ∈ S, ParameterLFactorInv (pp X π π' v) s = Q s * EulerProductFunction (tr (pp X π π')) S s
  completedLFunctionDual : ∀ S, Big π π' S → ∀ s : ℂ, 1 < s.re →
    g s * ∏ v ∈ S, ParameterLFactorInv (dualFamily₂ (pp X π π') v) s = Q (1 - s) * EulerProductFunction (tr (dualFamily₂ (pp X π π'))) S s
  eps : IsEps (pp X π π') e
  fe : ∀ s, f s = e s * g (1 - s)
  nz : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0
namespace AutomorphicLFunctionHypotheses
variable (A : AutomorphicLFunctionHypotheses)
include A
theorem big (π π' : UC K.K) : ∀ᶠ S in atTop, Big π π' S := by
  have := (A.par_unr π).and (A.par_unr π')
  filter_upwards [eventually_ge_atTop ((Set.Finite.toFinset this).image Sum.inl ∪ Finset.univ.image Sum.inr)]
    with S hS
  exact ⟨fun w => hS (by simp), fun v hv => by_contra fun c => hv (hS (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset this).2 c))))⟩
theorem abs_pairParameter_lt_one (π π' : UC K.K) (v) : ∀ a ∈ pp X π π' v, |a.2| < 1 := fun x hx => by
  obtain ⟨a, ha, c, hc, -, e⟩ := mem_tensorParameter.1 hx
  rw [e]
  linarith [abs_add_le a.2 c.2, (A.G.exp K π v).1 a ha, (A.G.exp K π' v).1 c hc]
theorem summable_term_pairParameter {π π' : UC K.K} {S} (h : Big π π' S) (s : ℂ) (hs : 1 < s.re) :
    Summable (term (tr (pp X π π')) S s) := A.G.jacquetShalikaConvergence K π π' S h.2 s hs
variable (lf : LocalFacts (world X)) (sh : AutomorphicComparison.LocalFactorShape (world X))
include lf
theorem dualF_pp_eq_pp_dual (π π' : UC K.K) : dualFamily₂ (pp X π π') = pp X π.dual π'.dual := funext fun v =>
  ((lf.laws K v).dual_tensorParameter _ _).trans (congrArg₂ tenP (A.par_dual π v).symm (A.par_dual π' v).symm)
theorem big_dual {π π' : UC K.K} {S} (h : Big π π' S) : Big π.dual π'.dual S := ⟨h.1, fun v hv => by
  rw [A.par_dual, A.par_dual]
  exact ⟨(lf.laws K _).unramified_dualParameter (h.2 v hv).1, (lf.laws K _).unramified_dualParameter (h.2 v hv).2⟩⟩
include sh
theorem core (π π' : UC K.K) : ∃ f g e Q, Core X π π' f g e Q := by
  have gd := fun (ρ : UC K.K) v => (A.B.locF _ _ ρ.1.2 v).1.1
  have gp := fun v => (A.W.psi.std (pt K v)).2
  have gn := fun (ρ : UC K.K) v => A.G.sha K v _ ρ.1.2 _ (gp v)
  choose P Pd ε h using fun v => A.G.loc.jacquetPiatetskiShapiroShalika (pt K v) _ _ _ _ _ π.2.1 π'.2.1 (gd π v) (gd π' v) (gp v)
    (gn π v) (gn π' v)
  have k := fun v => (A.G.recs.1 (pt K v)).pair _ _ _ _ _ _ _ _ π.2.1 π'.2.1 (gd π v) (gd π' v) (gp v)
    (gn π v) (gn π' v) (h v)
  obtain ⟨f, g, Q, x₀, df, dg, c, h1, h2, h3⟩ := A.G.rs K π π' P Pd ε h
  have dQ : Differentiable ℂ Q := by
    rcases c with ⟨-, rfl, -⟩ | ⟨t, -, -, rfl⟩
    exacts [differentiable_const _, by fun_prop]
  have u := fun S (b : Big π π' S) v hv => (lf.laws K (.inl v)).unramified_tensorParameter (b.2 v hv).1 (b.2 v hv).2
  refine ⟨f, g, _, Q, df, dg, dQ, fun s hs => ?_, c.imp id fun ⟨t, a, _, b⟩ => ⟨t, a, b⟩, fun S b => ?_,
    fun S b => ?_, ?_, h2, h3⟩
  · rcases c with ⟨-, rfl, -⟩ | ⟨t, -, -, rfl⟩
    · exact one_ne_zero
    · refine mul_ne_zero (fun e => ?_) fun e => ?_ <;>
      · have := congrArg Complex.re e; simp at this; linarith
  · refine lam_of lf sh (A.abs_pairParameter_lt_one π π') b.1 (u S b) (A.summable_term_pairParameter b) df dQ (x₀ := x₀) fun s hs => ?_
    obtain ⟨a, -, a1, -, a2, -⟩ := h1 s hs
    exact ⟨a, by convert a1 using 3 with v; exact (k v s).1.symm, a2⟩
  · refine lam_of lf sh (A.dualF_pp_eq_pp_dual lf π π' ▸ A.abs_pairParameter_lt_one _ _) b.1 (fun v hv => (lf.laws K _).unramified_dualParameter (u S b v hv))
      (A.dualF_pp_eq_pp_dual lf π π' ▸ A.summable_term_pairParameter (A.big_dual lf b)) dg (by fun_prop) (x₀ := x₀) fun s hs => ?_
    obtain ⟨-, a, -, a1, -, a2⟩ := h1 s hs
    exact ⟨a, by convert a1 using 3 with v; exact (k v s).2.1.symm, a2⟩
  · have := ((A.par_unr π).and (A.par_unr π')).and (A.W.psi.ae K.K)
    filter_upwards [eventually_ge_atTop ((Set.Finite.toFinset this).image Sum.inl ∪ Finset.univ.image Sum.inr)]
      with S hS s
    have e : S.toRight = Finset.univ := Finset.eq_univ_of_forall fun w => Finset.mem_toRight.2 (hS (by simp))
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum, e]
    congr 1
    rw [finprod_eq_prod_of_mulSupport_subset (s := S.toLeft)]
    · exact Finset.prod_congr rfl fun v _ => (k v s).2.2
    · intro v hv
      refine Finset.mem_toLeft.2 (hS (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset this).2 fun c => hv ?_))))
      exact (k v s).2.2.trans (A.W.eps.unr _ _ _ _ (gp v) c.2 ((lf.laws K (.inl v)).unramified_tensorParameter c.1.1 c.1.2))
omit sh in
theorem isLam {π π' : UC K.K} {f g e Q} (C : Core X π π' f g e Q) :
    IsLam (pp X π π') Q f ∧ IsLam (dualFamily₂ (pp X π π')) (fun s => Q (1 - s)) g :=
  ⟨(A.big π π').mono fun S b => ⟨1, fun s hs => ⟨_, eulerProduct_eulerProductFunction (A.summable_term_pairParameter b s hs), C.lam S b s hs⟩⟩,
   (A.big π π').mono fun S b => ⟨1, fun s hs => ⟨_, eulerProduct_eulerProductFunction (A.dualF_pp_eq_pp_dual lf π π' ▸ A.summable_term_pairParameter (A.big_dual lf b) s hs),
     C.completedLFunctionDual S b s hs⟩⟩⟩
theorem hasMeromorphicFunctionalEq_rankinSelberg (π π' : UC K.K) : HasMeromorphicFunctionalEq (pp X π π') := by
  obtain ⟨f, g, e, Q, C⟩ := A.core lf sh π π'
  have := C.dQ
  exact ⟨f, g, e, Q, fun s => Q (1 - s), C.df, C.dg, C.dQ, by fun_prop, Function.ne_iff.2 ⟨2, C.Q2 2 (by simp)⟩,
    Function.ne_iff.2 ⟨-1, C.Q2 _ (by norm_num)⟩, (A.isLam lf C).1, (A.isLam lf C).2, C.eps,
    fun s => by rw [C.fe s]; simp only [sub_sub_cancel]; ring⟩
theorem nice {π π' : UC K.K} (h : ∀ t : ℝ, π.dual ≠ π'.abs t) : Nice (pp X π π') := by
  obtain ⟨f, g, e, Q, C⟩ := A.core lf sh π π'
  obtain ⟨-, rfl, b⟩ := C.cases.resolve_right fun ⟨t, a, _⟩ => h t a
  exact ⟨f, g, e, C.df, C.dg, (A.isLam lf C).1, (A.isLam lf C).2, C.eps, C.fe, b⟩
theorem nice' {π π' : UC K.K} (h : π.1.1 ≠ π'.1.1) : Nice (pp X π π') := A.nice lf sh fun t e => h (by
  have := congrArg (·.1.1) e
  simpa only [UC.dual_val, UC.abs_val] using this)
theorem part {π π' : UC K.K} {S} (b : Big π π' S) {f g e Q} (C : Core X π π' f g e Q) :
    let N := fun s => f s * ∏ v ∈ S, ParameterLFactorInv (pp X π π' v) s
    Differentiable ℂ N ∧ (∀ s : ℂ, 1 ≤ s.re → N s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (pp X π π')) S s (N s / Q s)) ∧ DifferentiableOn ℂ (fun s => N s / Q s) H1 ∧
    ∀ w : ℂ, 1 ≤ w.re → ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖N s / Q s‖ := by
  intro N
  have dN : Differentiable ℂ N := C.df.mul (diff_S lf _ S)
  have n : ∀ s : ℂ, 1 ≤ s.re → N s ≠ 0 := fun s hs => mul_ne_zero (C.nz s hs) (Finset.prod_ne_zero_iff.2
    fun v _ => parameterLFactorInv_ne_zero_of_abs_lt_re lf sh v _ fun a ha => (A.abs_pairParameter_lt_one π π' v a ha).trans_le hs)
  refine ⟨dN, n, fun s hs => ?_, dN.differentiableOn.div C.dQ.differentiableOn C.Q2,
    fun w hw => lower dN C.dQ ⟨2, C.Q2 2 (by simp)⟩ (n w hw)⟩
  rw [show N s = _ from C.lam S b s hs, mul_div_cancel_left₀ _ (C.Q2 s hs)]
  exact eulerProduct_eulerProductFunction (A.summable_term_pairParameter b s hs)
theorem rs (ρ ρ' : UC K.K) : ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∃ L : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (tensorFamily₂ ((world X).par ρ) (dualFamily₂ ((world X).par ρ')))) S s (L s)) ∧
    DifferentiableOn ℂ L {s | 1 < s.re} ∧
    (∀ w : ℂ, 1 ≤ w.re → ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖L s‖) ∧
    (ρ = ρ' → ∃ c ≠ 0, Tendsto (fun s => (s - 1) * L s) (𝓝[≠] 1) (𝓝 c)) ∧
    (ρ ≠ ρ' → ∃ c ≠ 0, Tendsto L (𝓝[≠] 1) (𝓝 c)) := by
  obtain ⟨f, g, e, Q, C⟩ := A.core lf sh ρ ρ'.dual
  filter_upwards [A.big ρ ρ'.dual] with S b
  obtain ⟨h1, h2, h3, h4, h5⟩ := A.part lf sh b C
  rw [show dualFamily₂ ((world X).par ρ') = (world X).par ρ'.dual from funext fun v => (A.par_dual ρ' v).symm]
  refine ⟨_, h3, h4, h5, ?_, fun n => ?_⟩
  · rintro rfl
    obtain ⟨t, a, rfl⟩ := C.cases.resolve_left fun a => a.1 0 (UC.abs_zero _).symm
    obtain rfl := UC.abs_eq a
    refine ⟨_, div_ne_zero (h2 1 (by simp)) one_ne_zero, (((h1.continuous.tendsto 1).div tendsto_id
      one_ne_zero).mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := sub_ne_zero.2 (show s ≠ 1 from hs)
    simp only [Pi.div_apply, id, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [← mul_div_assoc, mul_comm s, mul_div_mul_left _ _ this]
  · have q : Q 1 ≠ 0 := by
      rcases C.cases with ⟨-, rfl, -⟩ | ⟨t, a, rfl⟩
      · exact one_ne_zero
      · refine mul_ne_zero (fun e => ?_) fun e => n ?_
        · simpa using congrArg Complex.re e
        · obtain rfl : t = 0 := by simpa using e
          exact UC.dual_inj (a.trans (UC.abs_zero _))
    exact ⟨_, div_ne_zero (h2 1 (by simp)) q,
      ((h1.continuous.tendsto 1).div (C.dQ.continuous.tendsto 1) q).mono_left nhdsWithin_le_nhds⟩
omit sh in
theorem pairParameter_one (ρ : UC K.K) : pp X ρ (UC.one _) = (world X).par ρ := funext fun v =>
  (congrArg (tenP _) (A.par_one v)).trans ((lf.laws K v).tensorParameter_one _)
theorem gj (ρ : UC K.K) : ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∃ L : ℂ → ℂ,
    MeromorphicOn L Set.univ ∧ (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr ((world X).par ρ)) S s (L s)) ∧
    (∀ x : ℝ, meromorphicOrderAt L x < 0 → ρ = UC.one _ ∧ x = 1) ∧
    (ρ = UC.one _ → meromorphicOrderAt L 1 < 0) := by
  obtain ⟨f, g, e, Q, C⟩ := A.core lf sh ρ (UC.one _)
  filter_upwards [A.big ρ (UC.one _)] with S b
  obtain ⟨h1, h2, h3, -⟩ := A.part lf sh b C
  refine ⟨_, fun x _ => mero_div h1 C.dQ x, fun s hs => A.pairParameter_one lf ρ ▸ h3 s hs, fun x hx => ?_, ?_⟩
  · have q : Q x = 0 := by_contra fun q => hx.not_ge (ord_nonneg h1 C.dQ q)
    rcases C.cases with ⟨-, rfl, -⟩ | ⟨t, a, rfl⟩
    · exact absurd q one_ne_zero
    obtain rfl : t = 0 := by
      rcases mul_eq_zero.1 q with e | e <;> simpa using congrArg Complex.im e
    obtain rfl : ρ = UC.one _ := UC.dual_inj (a.trans ((UC.abs_zero _).trans UC.one_dual.symm))
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hx q
    refine ⟨rfl, ?_⟩
    rcases mul_eq_zero.1 q with e | e
    · rw [e] at hx
      refine absurd (ord_zero h1 (mul_eq_zero_of_right _ ?_)) hx.not_ge
      obtain ⟨w⟩ : Nonempty (TotallyRealFieldInfinitePlace K) := inferInstance
      refine Finset.prod_eq_zero (b.1 w) ?_
      rw [A.pairParameter_one lf]
      refine (congrArg (ParameterLFactorInv · 0) (A.par_one (.inr w))).trans ?_
      show ParameterLFactorInv (l := locR) {(.inl (false, 0), 0)} 0 = 0
      simp [ParameterLFactorInv, locR, RI.RealWeilLFactorInv, Complex.Gammaℝ_eq_zero_iff]
    · exact_mod_cast sub_eq_zero.1 e
  · rintro rfl
    obtain ⟨t, a, rfl⟩ := C.cases.resolve_left fun a => a.1 0 (UC.one_dual.trans (UC.abs_zero _).symm)
    obtain rfl := UC.abs_eq (UC.one_dual.symm.trans a)
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact ord_one h1 (h2 1 (by simp))
end AutomorphicLFunctionHypotheses
end AutomorphicRepresentationsGL
