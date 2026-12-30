import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Uniqueness
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
open scoped Classical Matrix Pointwise
open Finset hiding sup
open CharactersWithLocalConditions MeasureTheory SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData Filter NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.E
variable {F K : TotallyRealSubfield} {R : Rest}
theorem lf0 (R : Rest) : EulerFactorInduction (world R) where
  q_eq K v := congrArg Nat.cast (weil.phi (pt K v)).2.2.2
  ind_unr h v w e he := by
    subst e
    obtain ⟨f0, h1, h2, h3⟩ := relIndex_weilGroup_eq_inertia_mul_fIdx weil h w
    exact ⟨h1, f0, induceIndecomposable_unramified weil (liesOver_point_below weil h w) f0 h2 h3 ((weil.idx h w).1.trans he)⟩
  ind_L h v w e φ s := by
    subst e; rcases w with w | w
    · exact parameterLFactorInv_induceParameter weil (liesOver_point_below weil h w) φ s
    · exact congrArg (ParameterLFactorInv (l := locR) · s) (induceParameter_real (R := R) h (w.comap (incl h)) w φ)
def oneF (R : Rest) (K : TotallyRealSubfield) : (world R).Fam K := fun v => {((loc K v).one, 0)}
theorem conj_mem (v : TotallyRealFieldInfinitePlace F) (K : TotallyRealSubfield) (u : G) :
    u⁻¹ * Classical.epsilon (IsConjAt F.K v) * u ∈ CharactersWithLocalConditions.Gal K.K := by
  obtain ⟨φ, -, h⟩ : IsConjAt F.K v (Classical.epsilon (IsConjAt F.K v)) := Classical.epsilon_spec (by
    obtain ⟨ψ, h⟩ := exists_ext F.K v.embedding
    obtain ⟨c, hc⟩ := emb_rel ψ (ComplexEmbedding.conjugate ψ)
    exact ⟨c, ψ, (congrArg InfinitePlace.mk (RingHom.ext h)).trans v.mk_embedding, hc⟩)
  refine mem_Gal.2 fun z hz => ?_
  have := congr($(emb_real K ((twistedEmbedding₃ φ u).comp (algebraMap K.K Qb))) ⟨z, hz⟩)
  have e : Classical.epsilon (IsConjAt F.K v) (u z) = u z := φ.injective ((h _).trans this)
  simp [e]
theorem Z_one (x : Pt) (t g) : Z x {((locOf x).one, 0)} t g = if g ∈ x.W then 1 else 0 := by
  refine (Z_apply x _ t g).trans ((Multiset.sum_singleton _).trans ?_)
  change (trivialIrreducibleWeilCharacter x.k x.P).1 g * nrm x.k x.P (0 : ℝ) g * sg 0 t = _
  split_ifs with h
  · simp [trivialIrreducibleWeilCharacter_apply h]
  · simp [BoundedIrreducibleWeilCharacter.not_mem _ h]
theorem exists_ind (h : F ≤ K) : ∃ (n : ℕ) (ρ : CharactersWithLocalConditions.Gal F.K →* Mat n ℂ) (N : Fld), FiniteDimensional ℚ N ∧
    (∀ g : CharactersWithLocalConditions.Gal F.K, (g : G) ∈ CharactersWithLocalConditions.Gal N → ρ g = 1) ∧ artinLocalParameters F (ch ρ) = InduceFamily h (oneF R K) := by
  obtain ⟨T, _, r, H⟩ := reps_gal F K
  obtain ⟨N, m1, m2, m3, -⟩ := exists_normal_gal_le_gal K.fd K.fd
  obtain ⟨σ, e, h1, h2, h3⟩ := exists_fin (inducedMatrixRep₃ H (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ)) (m := Fintype.card T) (by simp)
  have tr : ∀ g ∈ CharactersWithLocalConditions.Gal F.K, ch σ g = ∑ t, if (r t)⁻¹ * g * r t ∈ CharactersWithLocalConditions.Gal K.K then 1 else 0 := fun g hg => by
    rw [show ch σ g = _ from subgroupExtendByZero_of_mem₂ _ hg, h3, trace_inducedMatrixRep₂]
    exact sum_congr rfl fun t _ => by simp [ch, subgroupExtendByZero₃]
  have sm : ∀ g : CharactersWithLocalConditions.Gal F.K, (g : G) ∈ CharactersWithLocalConditions.Gal N → σ g = 1 := fun g v => h2 g (by
    rw [← map_one (inducedMatrixRep₃ H (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ))]
    ext p q
    have k1 : (r p.1)⁻¹ * g * r p.1 ∈ CharactersWithLocalConditions.Gal N := by simpa using m2.conj_mem _ v (r p.1)⁻¹
    have := subgroupExtendByZero_coe_mul (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ) ⟨_, m3 k1⟩ ((r p.1)⁻¹ * r q.1)
    rw [MonoidHom.one_apply, one_mul] at this
    simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one, ← this]
    simp [mul_assoc])
  refine ⟨_, σ, N, m1, sm, funext fun v => ?_⟩
  rcases v with v | v
  · refine Z_inj weil (pt F v) (funext fun t => funext fun g => ?_)
    have lw : (pt F v).W ≤ CharactersWithLocalConditions.Gal F.K := fun g hg => ((weil.le _).2 hg).2
    have b : IsSmoothCharacterBounded False (pt F v).k (pt F v).P _ (restrictConjCharacter (pt F v).W 1 (ch σ)) :=
      ⟨σ.comp (Subgroup.inclusion lw), ⟨N, m1, fun g _ b => sm _ b⟩, False.elim, funext fun g => by
        by_cases hg : g ∈ (pt F v).W
        · simp [restrictConjCharacter_of_mem hg, ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (lw hg)]; rfl
        · rw [restrictConjCharacter_of_not_mem hg, ch, subgroupExtendByZero_of_not_mem _ hg]⟩
    refine (invariant_parameterOfCharacter weil _ b t g).trans (Eq.trans ?_ (invariant_induction_eq_sum_transportedInvariant weil h _ t v H g).symm)
    have key : ∀ τ, Th (oneF R K) t ((r τ)⁻¹ • (pt F v).P) ((r τ)⁻¹ * g * r τ) =
        if g ∈ (pt F v).W ∧ (r τ)⁻¹ * g * r τ ∈ CharactersWithLocalConditions.Gal K.K then 1 else 0 := fun τ => by
      have mx := max_smul (r τ)⁻¹ (pt F v).max
      obtain ⟨w, u, hu, e⟩ := exists_pt K mx
      rw [Th_eq weil _ t hu e]
      refine (Z_one _ t _).trans (if_congr ?_ rfl rfl)
      rw [← (weil.conj (pt K w) u _ hu).1, ← e]
      refine (SetLike.ext_iff.1 (weil.sub (ptP F.K F.fd _ mx) (ptP K.K K.fd _ mx) ⟨h, rfl⟩).1 _).trans
        (and_congr_left' ((weil.conj (pt F v) _ _ (inv_mem (H.mem τ))).1.trans ?_))
      simp [mul_assoc]
    simp only [key]
    by_cases hg : g ∈ (pt F v).W
    · simp [restrictConjCharacter_of_mem hg, tr g (lw hg), hg]
    · simp [restrictConjCharacter_of_not_mem hg, hg]
  · obtain ⟨φ, -⟩ := exists_ext F.K v.embedding
    obtain ⟨g, rfl⟩ := exists_infinitePlace_eq φ v
    refine Eq.trans ?_ (induction_real_eq_sum h φ g H _).symm
    have c := conj_mem (plR φ F g) F 1
    simp only [inv_one, one_mul, mul_one] at c
    have e1 : ch σ 1 = Fintype.card T := by simp [tr 1 (one_mem _), one_mem]
    have e2 : ch σ (Classical.epsilon (IsConjAt F.K (plR φ F g))) = Fintype.card T := by
      simp [tr _ c, conj_mem]
    simp only [artinLocalParameters, e1, e2, add_self_div_two, sub_self, Complex.natCast_re, Nat.floor_natCast, zero_div,
      Complex.zero_re, Nat.floor_zero, Multiset.replicate_zero, add_zero]
    exact ((sum_const _).trans (Multiset.nsmul_singleton _ _)).symm
theorem artinLocalParameters_one (R : Rest) (K : TotallyRealSubfield) : artinLocalParameters K (ch (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ)) = oneF R K := by
  have tr : ∀ g ∈ CharactersWithLocalConditions.Gal K.K, ch (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ) g = 1 := fun g hg => by simp [ch, subgroupExtendByZero_of_mem₂ _ hg]
  funext v
  rcases v with v | v
  · have : restrictConjCharacter (pt K v).W 1 (ch (1 : CharactersWithLocalConditions.Gal K.K →* Mat 1 ℂ)) = triv (pt K v).W := funext fun g => by
      by_cases hg : g ∈ (pt K v).W
      · simp [restrictConjCharacter_of_mem hg, tr g ((weil.le _).2 hg).2, triv, subgroupExtendByZero_of_mem₂ _ hg]
      · rw [restrictConjCharacter_of_not_mem hg, triv, subgroupExtendByZero_of_not_mem _ hg]
    refine Z_inj weil (pt K v) (funext fun t => funext fun g => ?_)
    refine (invariant_parameterOfCharacter weil _ (this ▸ isWeilCharacter_iff.1 (isCh_one_triv _)) t g).trans (Eq.trans ?_ (Z_one _ t g).symm)
    rw [this]; simp [triv, subgroupExtendByZero₃]
  · have c := conj_mem v K 1
    simp only [inv_one, one_mul, mul_one] at c
    simp only [artinLocalParameters, tr _ c, tr _ (one_mem _), add_self_div_two, sub_self, Complex.one_re, Nat.floor_one, zero_div,
      Complex.zero_re, Nat.floor_zero, Multiset.replicate_zero, add_zero]
    rfl
theorem dual_one (R : Rest) (K : TotallyRealSubfield) : dualFamily₂ (oneF R K) = oneF R K := by
  funext v
  rcases v with v | v
  · refine Z_inj weil (pt K v) (funext fun t => funext fun g => ?_)
    exact (Z_dual weil _ _ t g).trans ((Z_one _ t _).trans ((if_congr inv_mem_iff rfl rfl).trans (Z_one _ t g).symm))
  · change ({(RI.dual (.inl (false, 0)), -0)} : Multiset (RI × ℝ)) = {(.inl (false, 0), 0)}
    simp [RI.dual]
theorem dual_ind (h : F ≤ K) (φ : (world R).Fam K) : dualFamily₂ (InduceFamily h φ) = InduceFamily h (dualFamily₂ φ) := by
  funext v
  simp only [dualFamily₂, InduceFamily, dualParameter_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain rfl := mem_above'.1 hw
  rcases w with w | w
  · exact (induceParameter_dual weil (liesOver_point_below weil h w) _).symm
  · have H := induceParameter_real (R := R) h (w.comap (incl h)) w
    exact ((H _).trans (congrArg (dualP (l := locR)) (H _)).symm).symm
variable (hD : DeligneEpsilonExistsUnique₂) (hR : T.Rec) (hP : T.Psi) (hT : T.TrGood)
include hD hP
theorem ind_eps (h : F ≤ K) (w) (φ : ((world R).loc K w).Par) (s) :
    parameterEpsilon (induceParameter h (below h w) w φ) s = lam h w ^ parameterDim φ * parameterEpsilon φ s := by
  rcases w with w | w
  · exact epsilon_induceParameter hD hP (liesOver_point_below weil h w) φ s
  · refine (congrArg (parameterEpsilon (l := locR) · s) (induceParameter_real (R := R) h (w.comap (incl h)) w φ)).trans ?_
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
theorem dim_one (v) : parameterDim (oneF R K v) = 1 := by
  rcases v with v | v
  · change ({⌊((trivialIrreducibleWeilCharacter _ _).1 1).re⌋₊ * (0 + 1)} : Multiset ℕ).sum = 1
    simp [trivialIrreducibleWeilCharacter_apply (one_mem _)]
  · rfl
include hR hT
theorem lam_prod (h5 : Del511) (h : F ≤ K) : ∀ᶠ S : Finset (Pl K) in atTop, ∏ w ∈ S, lam h w = 1 := by
  let R : Rest := ⟨fun _ => Unit, fun _ => 0, fun _ _ => 0, fun _ => (), id, fun _ _ => (), fun _ _ _ _ => ∅,
    fun _ _ _ => ⟨0, 1⟩, fun _ => True, fun _ _ => 0, fun _ => True, fun _ => ()⟩
  have u : ∀ w : TotallyRealFieldFinitePlace K, Unr (oneF R K (.inl w)) := fun w a ha => by
    rw [Multiset.mem_singleton.1 ha]; exact ⟨rfl, fun _ hg => trivialIrreducibleWeilCharacter_apply ((weil.le (pt K w)).1 hg)⟩
  have ae : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, lam h (.inl w) = 1 := by
    have t : Tendsto (finitePlaceBelow h) cofinite cofinite := Filter.Tendsto.cofinite_of_finite_preimage_singleton
      fun v => fin_above h v
    filter_upwards [main_FieldFacts.unram h, hP.ae K.K, t.eventually (hP.ae F.K)] with w a b c
    have e := ind_eps (R := R) hD hP h (.inl w) (oneF R K _) 0
    have e1 := (eps' hD hR hP hT).unr (pt K w) _ _ 0 (hP.std _).2 b (u w)
    have e2 := (eps' hD hR hP hT).unr (pt F (finitePlaceBelow h w)) _ (induceParameter (W := world R) h (.inl _) (.inl w) (oneF R K _)) 0
      (hP.std _).2 c fun a' ha => by
        obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
        exact (((lf0 R).ind_unr h _ w rfl a).2.2 _ (u w b hb)).1 c hc
    rw [dim_one hD hP, pow_one] at e
    exact ((e2.symm.trans e).trans ((congrArg (_ * ·) e1).trans (mul_one _))).symm
  obtain ⟨n, ρ, N, k1, k2, k3⟩ := exists_ind (R := R) h
  obtain ⟨f, g, e, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := artinLocalParameters_one R K ▸ h5 R K 1 1 ⊥ inferInstance fun _ _ => rfl
  have dd := dual_one R K
  have dd' : dualFamily₂ (InduceFamily h (oneF R K)) = InduceFamily h (oneF R K) := by rw [dual_ind, dd]
  obtain ⟨e', s, b1, b2⟩ := eps_uniq (φ := InduceFamily h (oneF R K)) a1 a2 a3 a4 a5 a6
    (isLam_induction (lf0 R) h (.of_forall u) a7) (by rw [dd']; exact isLam_induction (lf0 R) h (.of_forall u) (dd ▸ a8))
    a10 (k3 ▸ h5 R F n ρ N k1 k2)
  obtain ⟨S, ⟨c1, c2⟩, c3⟩ := ((b1.and ((tendsto_pre h).eventually a9)).and
    ((tendsto_pre h).eventually (ev_out ae |>.and (eventually_ge_atTop (univ.image Sum.inr))))).exists
  have e0 : e s ≠ 0 := by
    rw [c2]
    refine prod_ne_zero_iff.2 fun v _ => ?_
    rcases v with v | v
    · obtain ⟨c, A, x1, x2, x3⟩ := shape hD hR hP hT (pt K v) (locOf _).one
      refine ((Multiset.prod_singleton _).trans (x3 _)).trans_ne (mul_ne_zero x1 fun e => x2.ne' ?_)
      exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 e).1
    · exact (Multiset.prod_singleton _).trans_ne (pow_ne_zero _ Complex.I_ne_zero)
  have e1 : ∏ w ∈ pre h S, lam h w = 1 := by
    refine mul_right_cancel₀ e0 ?_
    rw [one_mul]
    refine Eq.trans ?_ b2
    rw [c1, c2, ← prod_mul_distrib, ← prod_pre]
    symm
    refine prod_congr rfl fun v _ => ?_
    rw [InduceFamily, parameterEpsilon_sum]
    refine prod_congr rfl fun w hw => ?_
    obtain rfl := mem_above'.1 hw
    rw [ind_eps hD hP, dim_one hD hP, pow_one]
  filter_upwards [eventually_ge_atTop (pre h S)] with S' hS
  rw [← e1]
  refine (prod_subset hS fun w _ hw => ?_).symm
  rcases w with w | w
  · exact c3.1 w hw
  · rfl
theorem epsLoc (h5 : Del511) : T.EpsLoc where
  shape := shape hD hR hP hT
  gam _ := gam hD hP
  ind R _ _ h v w e φ s := by subst e; exact ind_eps hD hP h (.inl w) φ s
  lam_prod := lam_prod hD hR hP hT h5
omit hR hT in
theorem parEps : T.ParEps := fun x n V ψ s g1 => by
  have g2 := (hP.sd x ψ g1).1
  have k : ∀ (a : BoundedIrreducibleWeilCharacter x.k x.P) (r : ℝ), (if IsUnramifiedIrreducible a then 0 - (x.q : ℂ) ^ (-s) *
      (a.1 (Phi x.k x.P) * nrm x.k x.P r (Phi x.k x.P)) else 1) = xf a (s + r) := fun a r => by
    rw [xf, P.nrm_Phi, neg_add, Complex.cpow_add _ _ (q_ne weil x)]
    split_ifs <;> ring
  have d1 := P.det_inv V (U := LinearMap.ker (P.L V.N))
    (fun w => by simpa using P.st_ker (P.rel V w) (P.nu_ne ℂ x _) 1) _ (P.prim_sum V) ((x.q : ℂ) ^ (-s)) 0
  have d2 := P.det_inv V (U := ⊤) (fun _ _ _ => trivial) (V.par.bind fun a =>
    (range (a.1.2 + 1)).val.map fun i : ℕ => (a.1.1, a.2 + a.1.2 / 2 - i)) (fun w => by
      rw [P.traceOn_top, P.L_trace, ← show ch V.ρ w = _ from subgroupExtendByZero_coe _ w, ← P.character_par]
      change _ = (V.par.map fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2).sum w
      rw [multiset_map_sum_apply₃, Multiset.map_bind, Multiset.sum_bind]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
      rw [Multiset.map_map]
      change ∑ i ∈ range (a.1.2 + 1), _ = _
      simp [seg, Finset.sum_apply, mul_sum]) ((x.q : ℂ) ^ (-s)) 0
  simp only [zero_smul, zero_sub (_ • V.Fr), k, inf_top_eq, ← neg_smul] at d1 d2
  have d3 : detOn (-(x.q : ℂ) ^ (-s) • V.Fr) V.invN =
      (V.par.map fun a => xf a.1.1 (s + a.2 + a.1.2 / 2)).prod := by
    refine d1.trans ?_
    simp only [WeilDeligneRep₂.par, P.multiset_map_finset_sum₂₅, Multiset.prod_sum, Multiset.map_map]
    refine prod_congr rfl fun j _ => congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply]
    congr 1; push_cast; ring
  rw [WeilDeligneRep₂.eps, d2, d3, ← P.character_par, show chP x V.par = (V.par.map fun a : IrrF x × ℝ =>
      a.1.1.1 * seg x a.1.2 a.2).sum from rfl, ← Multiset.sum_map_mul_right,
    (eps0_multiset_sum hD g1 g2 _ fun a => (isLocalWeilCharacter_mul_segment (ch_of_irreducible _) _ _).tw _).2, Multiset.map_bind, Multiset.prod_bind,
    ← Multiset.prod_map_div, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  refine (indecomposableEpsilon_eq ψ a.1 _).trans ?_
  rw [seg_tw _ (s + _), seg_tw _ (a.2 : ℝ), mul_assoc, mul_assoc, ← nrm_add weil, add_comm (a.2 : ℂ), Multiset.map_map]
  congr 1
  change _ = (∏ i ∈ range (a.1.2 + 1), _) / _
  rw [prod_range_succ', eq_div_iff (xf_ne_zero _ _)]
  simp only [Function.comp_apply]
  congr 1
  · exact prod_congr rfl fun i _ => by congr 1; push_cast; ring
  · congr 1; push_cast; ring
end WeilDeligneTheory.E
