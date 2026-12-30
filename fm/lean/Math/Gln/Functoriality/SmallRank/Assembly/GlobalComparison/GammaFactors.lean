import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.Correspondence
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.FourierJacobiUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc AutomorphicComparison
theorem gam_eq {l : SymmetricPowerDeduction.Loc} (H : l.Laws) {φ φ' : l.Par} (h : sup φ = sup φ') (s : ℂ) :
    parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ') (1 - s) =
      parameterEpsilon φ' s * ParameterLFactorInv φ' s * ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ) (1 - s) := by
  have d : ∀ φ : l.Par, Differentiable ℂ fun s => ParameterLFactorInv φ (1 - s) := fun φ =>
    (H.diff_L φ).1.comp (differentiable_id.const_sub 1)
  obtain ⟨s₀, h₀⟩ := (H.diff_L (SymmetricPowerDeduction.Loc.dualP (sup φ'))).2.ex
  refine SymmetricPowerDeduction.ext_half (f := fun s => parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ') (1 - s))
    (g := fun s => parameterEpsilon φ' s * ParameterLFactorInv φ' s * ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ) (1 - s))
    (((H.diff_eps _).1.mul (H.diff_L _).1).mul (d _)) (((H.diff_eps _).1.mul (H.diff_L _).1).mul (d _)) 0
    ((SymmetricPowerDeduction.holdsCodiscretely_ne_zero_of_differentiable (d (SymmetricPowerDeduction.Loc.dualP (sup φ'))) ⟨1 - s₀, by simpa using h₀⟩).mono fun s hs _ => ?_) s
  have a := H.gam φ s
  rw [h] at a
  refine mul_right_cancel₀ hs ?_
  linear_combination ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ') (1 - s) * a - ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ) (1 - s) * H.gam φ' s
theorem small_bd {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (h : SymmetricPowerDeduction.Loc.Small φ) : ∃ θ < (1 / 2 : ℝ), ∀ a ∈ φ, |a.2| ≤ θ := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons a s ih =>
    obtain ⟨θ, a1, a2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨max θ |a.2|, max_lt a1 (h a (Multiset.mem_cons_self _ _)), fun b hb => ?_⟩
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact le_max_right _ _
    · exact (a2 b hb).trans (le_max_left _ _)
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem whittakerFamily_invariant_smooth_subquotient {𝔣 : Fam n v} (hJ : InJac 𝔣 χ) (z) : IsRightInvariantSpace (𝔣.FamilyWhittakerModel χ z) ∧ (∀ W ∈ 𝔣.FamilyWhittakerModel χ z, FSmooth W) ∧
    ∀ ρ, IsSubquotientRep (𝔣.FamilyWhittakerModel χ z) ρ → IsSubquotientRep (𝔣.InducedFamilySpace z) ρ := by
  obtain ⟨S, s1, s2, -⟩ := exists_whittaker_map_surjective hJ z
  rw [← s1]
  refine ⟨rightInvariant_map (rightInvariant_inducedFamily 𝔣 z) S fun g f _ => s2 g f, ?_, fun ρ ⟨A, a1, a2, a3⟩ => ⟨𝔣.InducedFamilySpace z ⊓ A.comap S, inf_le_left,
    fun g f hf => ⟨rightInvariant_inducedFamily 𝔣 z g f hf.1, show S _ ∈ A from s2 g f ▸ a2 g _ hf.2⟩, a3.comp S ?_ fun g f _ => s2 g f⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Subgroup.isOpen_mono (H₁ := AutomorphicComparison.stab (rtR _ _) f) (H₂ := AutomorphicComparison.stab (rtR _ ℂ) (S f))
      (fun g (hg : rt g f = f) => show rt g (S f) = S f by rw [← s2, hg]) (smooth_of_mem_inducedFamily 𝔣 z f hf)
  · exact le_antisymm (by rintro _ ⟨f, hf, rfl⟩; exact hf.2) fun W hW =>
      let ⟨f, hf, e⟩ := a1 hW; ⟨f, ⟨hf, show S f ∈ A from e ▸ hW⟩, e⟩
theorem jac (c : Continuous χ) (c1 : χ ≠ 1) (𝔣 : Fam n v) : InJac 𝔣 χ :=
  WhittakerFunctionals.inJac c c1 (GelfandKazhdan.inWhAll F n inIrrAdm casselmanCriterionGL_holds v χ 𝔣 c c1)
end
theorem addChar_conductor_eq_zero_of_unramified (P : WeilDeligneTheory.T.Psi) (x : WeilDeligneTheory.Pt) (h : Unram x.v (WeilDeligneTheory.psi x)) : WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) = 0 := by
  have k := P.additiveCharacterLevel x _ (P.std x).2
  refine le_antisymm (Int.lt_add_one_iff.1 (not_le.1 fun z => ?_))
    ((k 0).1 fun y hy => h.1 y (Valued.toNormedField.norm_le_one_iff.2 hy))
  obtain ⟨y, a, b⟩ := h.2
  refine b ((k _).2 z y ?_)
  by_cases e : Valued.v y = 0
  · rw [e]; exact zero_le
  have e' := (WithZero.exp_log e).symm
  rw [norm_of_val x.v e'] at a
  rw [e', WithZero.exp_le_exp, zero_add]
  have q : (1 : ℝ) < SymplecticTransfer.qv x.v := by
    rw [SymplecticTransfer.qv, ← (WeilDeligneTheory.weil.phi x).2.2.2]; exact one_lt_q x
  exact (zpow_le_zpow_iff_right₀ q).1 (by rwa [zpow_one])
variable [Fact CharCusp] {R : LLC W0} {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K}
def familyParameter {v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} (𝔣 : Fam n v) (z : 𝔣.Z) : WeilDeligneTheory.Par (WeilDeligneTheory.pt K v) :=
  ∑ i, twP (z i) (rec' (WeilDeligneTheory.pt K v) _ (squareIntegrableRep (𝔣.δ i)))
theorem sup_fam (r : IsLocalLanglandsRec R) (rx : T.LocalLanglandsCompatibilities) {v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} {𝔣 : Fam n v} {z ρ} (g : Rp.Good ρ) (h : IsSubquotientRep (𝔣.InducedFamilySpace z) ρ) :
    sup (rec' (WeilDeligneTheory.pt K v) _ ρ) = sup (familyParameter 𝔣 z) := by
  have := R.supp 𝔣.β _ z ρ (fun i => sq_good _) g h
  simp only [r.1] at this
  refine this.trans (congrArg sup (Finset.sum_congr rfl fun i _ => ?_))
  exact ((rx (WeilDeligneTheory.pt K v)).1 _ _ _ (sq_good _)).2.trans (tensor_normCharacter_eq_twist _ _)
theorem fac (r : IsLocalLanglandsRec R) (G : Glob R K n lam v₀) {σ 𝒲} (h1 : InT G.ψ G.m G.σ0 σ) (h2 : IsComp G.ψ G.m σ 𝒲)
    (v : Pf K.K {v₀}) (𝔣 : Fam n v.1) (z : 𝔣.Z) (s : ℂ) :
    iL G.ℒ (𝒲 v) 𝔣 (fun i => s + z i) = ParameterLFactorInv (tenP (W0.par (G.tau σ) (.inl v.1)) (familyParameter 𝔣 z)) s ∧
    iLd G.ℒ (𝒲 v) 𝔣 (fun i => s - z i) =
      ParameterLFactorInv (tenP (W0.par (G.tau σ) (.inl v.1)) (SymmetricPowerDeduction.Loc.dualP (familyParameter 𝔣 z))) s ∧
    eps G.ℒ (𝒲 v) 𝔣 (fun i => s + z i) = parameterEpsilon (tenP (W0.par (G.tau σ) (.inl v.1)) (familyParameter 𝔣 z)) s := by
  have k := fun i => G.Lε σ 𝒲 h1 h2 v 𝔣.β i (𝔣.δ i)
  simp only [r.1] at k
  rw [familyParameter, dualParameter_sum, tensorParameter_sum, tensorParameter_sum, parameterLFactorInv_sum₂, parameterLFactorInv_sum₂, parameterEpsilon_sum]
  refine ⟨Finset.prod_congr rfl fun i _ => (k i _).1.trans ?_, Finset.prod_congr rfl fun i _ => (k i _).2.1.trans ?_,
    Finset.prod_congr rfl fun i _ => (k i _).2.2.trans ?_⟩
  · exact ((congrArg (ParameterLFactorInv · s) (tensor_twist₂ _ _ _)).trans (L_tw _ _ _)).symm
  · rw [dual_tw]; simp only [sub_eq_add_neg]; exact ((congrArg (ParameterLFactorInv · s) (tensor_twist₂ _ _ _)).trans (L_tw _ _ _)).symm
  · exact ((congrArg (parameterEpsilon · s) (tensor_twist₂ _ _ _)).trans (eps_tw _ _ _)).symm
theorem inGamMul (r : IsLocalLanglandsRec R) (rx : T.LocalLanglandsCompatibilities) (l : SymmetricPowerDeduction.LocalFacts W0) (G : Glob R K n lam v₀)
    (sd : ∀ σ, InT G.ψ G.m G.σ0 σ → ∀ v, SymmetricPowerDeduction.Loc.dualP (W0.par (G.tau σ) v) = W0.par (G.tau σ) v) :
    InGamMul G.ψ G.m G.σ0 G.ℒ := by
  intro σ 𝒲 h1 h2 v 𝔣 𝔤 z z' ne s
  obtain ⟨a1, a2, a3⟩ := whittakerFamily_invariant_smooth_subquotient (jac (G.ψ.loc_cont v) (G.ψ.ne v) 𝔣) z
  obtain ⟨b1, -, b3⟩ := whittakerFamily_invariant_smooth_subquotient (jac (G.ψ.loc_cont v) (G.ψ.ne v) 𝔤) z'
  obtain ⟨ρ, g, ⟨A, c1, c2⟩, -⟩ := common (P := 𝔣.FamilyWhittakerModel (G.ψ.loc v) z ⊓ 𝔤.FamilyWhittakerModel (G.ψ.loc v) z')
    (fun g f hf => ⟨a1 g f hf.1, b1 g f hf.2⟩) a2 LinearMap.id (fun f hf => hf.1) (fun _ _ _ => rfl)
    ((Submodule.ne_bot_iff _).1 ne)
  have e := (sup_fam r rx g (a3 ρ ⟨A, c1.trans inf_le_left, c2⟩)).symm.trans
    (sup_fam r rx g (b3 ρ ⟨A, c1.trans inf_le_right, c2⟩))
  have H := l.laws K (.inl v.1)
  have := gam_eq H (φ := tenP (W0.par (G.tau σ) (.inl v.1)) (familyParameter 𝔣 z))
    (φ' := tenP (W0.par (G.tau σ) (.inl v.1)) (familyParameter 𝔤 z'))
    ((H.supTensor _ _).trans ((congrArg _ e).trans (H.supTensor _ _).symm)) (s + 1 / 2)
  rw [H.dual_tensorParameter, H.dual_tensorParameter, sd σ h1] at this
  have f := fac r G h1 h2 v 𝔣 z
  have f' := fac r G h1 h2 v 𝔤 z'
  rw [← (f _).1, ← (f _).2.1, ← (f _).2.2, ← (f' _).1, ← (f' _).2.1, ← (f' _).2.2] at this
  unfold gN gD
  convert this using 4 <;> (try funext i) <;> ring
end AutomorphicRepresentationsGL.Gl
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open Gl SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc AutomorphicComparison
variable [Fact CharCusp] {R : LLC W0} (H : GlobalComparisonHypotheses R) {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K}
  (hn : 1 ≤ n) {D : GlobalData K n lam v₀} {σ : Submodule ℂ (SymplecticTransfer.GA K.K {v₀} n → ℂ)} {𝒲 : WMs {v₀} n}
include H
theorem GlobalComparisonHypotheses.unrδ {v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (h : ∀ k ∈ IntegralGLSubgroup v ι, δ.π k = 1) :
    Unr (rec' (WeilDeligneTheory.pt K v) ι (squareIntegrableRep δ)) := by
  have := δ.irr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : δ.V)
  have := (R.sph (squareIntegrableRep δ) 0 (sq_good δ)).2 ⟨y, hy, fun k hk => by
    show δ.π k y = y
    rw [h k hk]; rfl⟩
  rwa [tw_zero, H.r.1] at this
include hn
theorem GlobalComparisonHypotheses.unr (cs : CasselmanShalikaSymplecticFormula) (h : InT D.ψ D.m D.σ0 σ) (c : IsComp D.ψ D.m σ 𝒲) (v) (o : OddUnram v.1 (D.ψ.loc v))
    {W} (hW : W ∈ 𝒲 v) (s : IsNormalizedSphericalSp W) : ∃ t, IsCasselmanShalikaSp t W ∧ Unr (LL K v.1 n (D.ψ.loc v) (𝒲 v)) ∧
      sat (LL K v.1 n (D.ψ.loc v) (𝒲 v)) = Finset.univ.val.map (soEig t) := by
  obtain ⟨t, a, b⟩ := cs K.K n v.1 _ _ o (c.1 v) W hW s
  have := (isLocalLift_of_genericSymplecticFunctoriality H.ck).unr K _ n D.ψ D.m σ v.1 _ t hn h.1 h.2.1 (whittakerComponent_of_isComp c v) ((lp1 D.ψ v).symm ▸ o) ⟨W, hW, s⟩ a
  rw [lp1] at this
  exact ⟨t, b, this⟩
theorem GlobalComparisonHypotheses.sd (h : InT D.ψ D.m D.σ0 σ) (v) : SymmetricPowerDeduction.Loc.dualP (W0.par (transferredCuspForm D σ) v) = W0.par (transferredCuspForm D σ) v := by
  have := congrFun (H.af.par_dual (K := K) (transferredCuspForm D σ)) v
  rw [show W0.dual (transferredCuspForm D σ) = transferredCuspForm D σ from ((H.tau hn h).1.2.2.1 _ (Multiset.mem_singleton_self _)).1] at this
  exact this.symm
theorem GlobalComparisonHypotheses.rank (h : InT D.ψ D.m D.σ0 σ) : W0.rank (transferredCuspForm D σ) = 2 * n + 1 :=
  (Multiset.sum_singleton _).symm.trans (H.tau hn h).1.2.1
theorem GlobalComparisonHypotheses.small (h : InT D.ψ D.m D.σ0 σ) (c : IsComp D.ψ D.m σ 𝒲) (v) :
    SymmetricPowerDeduction.Loc.Small (LL K v.1 n (D.ψ.loc v) (𝒲 v)) ∧ parameterDim (LL K v.1 n (D.ψ.loc v) (𝒲 v)) = 2 * n + 1 := by
  rw [← tau_par (H.tau hn h) c v]
  exact ⟨(H.af.exp (K := K) (transferredCuspForm D σ) (.inl v.1)).1, (H.af.par_dim (K := K) (transferredCuspForm D σ) (.inl v.1)).trans (H.rank hn h)⟩
theorem GlobalComparisonHypotheses.genericExponentBound_holds : GenericExponentBound D.ψ D.m D.σ0 := fun σ 𝒲 h c v => by
  obtain ⟨θ, a, b⟩ := H.ckD hn h c v
  refine ⟨θ, ?_, a⟩
  rcases b with rfl | ⟨x, hx, rfl⟩
  · norm_num
  · exact (le_abs_self _).trans_lt ((H.small hn h c v).1 x hx)
theorem GlobalComparisonHypotheses.casselmanShalikaSp_of_casselmanShalika (cs : CasselmanShalikaSymplecticFormula) : CasselmanShalikaSp D.ψ D.m D.σ0 (ℒD D) := fun σ 𝒲 h c v o W hW s => by
  obtain ⟨t, a, u, e⟩ := H.unr hn cs h c v o hW s
  refine ⟨t, a, fun 𝔣 χ f1 f2 i x => ?_⟩
  obtain ⟨j, hj⟩ := 𝔣.β.surj i
  have : Unique (𝔣.β.B i) := ⟨⟨⟨j, hj⟩⟩, fun b => Subtype.ext (f1.1 (b.2.trans hj.symm))⟩
  obtain ⟨b, hb⟩ := H.sq (𝔣.δ i)
  have ub := H.unrδ (𝔣.δ i) (f1.2 i)
  have L := H.lf.laws K (.inl v.1)
  have q : (WeilDeligneTheory.locOf (WeilDeligneTheory.pt K v.1)).q ≠ 0 := (GaloisRepresentationBasics.q_pos _).ne'
  have sb : sat (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep (𝔣.δ i))) = {χ i} := by
    have d : (GeneralLinearGroup.scalar (𝔣.β.B i) (unif v.1)).val.det = (unif v.1).val := by
      simp [GeneralLinearGroup.scalar]
    have e0 := ((R.cft _ b (sq_good _) ((H.r.1 _ _ _ _).trans hb) (ub (b, 0) (hb ▸ Multiset.mem_singleton_self _))).2
      _ d).symm.trans (f2 i _ d)
    have := (𝔣.δ i).irr.1
    have e1 : (W0.loc K (.inl v.1)).ev b = χ i := smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ (𝔣.δ i).V)) e0
    rw [hb, ← e1]
    simp [sat]; rfl
  have ud : Unr (SymmetricPowerDeduction.Loc.dualP (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep (𝔣.δ i)))) := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    exact (L.unr_dual _ (ub y hy)).1
  refine ⟨(pol_unr (L.unramified_tensorParameter u ub) x).trans ?_, (pol_unr (L.unramified_tensorParameter u ud) x).trans ?_⟩
  · rw [L.satakeClass_tensorParameter q u ub]; erw [e, sb]; simp
  · rw [L.satakeClass_tensorParameter q u ud, L.sat_dual ub]; erw [e, sb]; simp
theorem GlobalComparisonHypotheses.lBasic (cs : CasselmanShalikaSymplecticFormula) (P : WeilDeligneTheory.T.Psi) (E : WeilDeligneTheory.T.Eps) : LBasic D.ψ D.m D.σ0 (ℒD D) := fun σ 𝒲 h c v => by
  obtain ⟨sm, dm⟩ := H.small hn h c v
  obtain ⟨θ, t1, t2⟩ := small_bd sm
  refine ⟨θ, t1, fun β i δ => ?_⟩
  have L := H.lf.laws K (.inl v.1)
  have ep := lf_c_ne_zero_and_monomial_eq_epsP H.lf H.sh v.1 (LL K v.1 n (D.ψ.loc v) (𝒲 v)) (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep δ))
  obtain ⟨j, hj⟩ := β.surj i
  have : Nonempty (β.B i) := ⟨⟨j, hj⟩⟩
  obtain ⟨b, hb⟩ := H.sq δ
  have dδ : parameterDim (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep δ)) = Fintype.card (β.B i) := (congrArg parameterDim (H.r.1 K v.1 _ (squareIntegrableRep δ))).symm.trans (R.dim _ (sq_good δ))
  have k : ∀ r : WeilDeligneTheory.Par (WeilDeligneTheory.pt K v.1), IsTemperedParameter₂ r → parameterDim r = Fintype.card (β.B i) →
      ∀ Q, Q = inverseLPolynomial (tenP (LL K v.1 n (D.ψ.loc v) (𝒲 v)) r) → Q.eval 0 = 1 ∧
      Q.natDegree ≤ (2 * n + 1) * Fintype.card (β.B i) ∧ ∀ x, Q.eval x = 0 → SymplecticTransfer.qv v.1 ^ (-θ) ≤ ‖x‖ := by
    rintro r r1 r2 _ rfl
    refine ⟨by simp [pol_ev], (pol_deg _).trans ((L.card_le_parameterDim _).trans ?_), fun x hx => ?_⟩
    · exact ((L.dim_tensorParameter _ _).trans (congrArg₂ _ dm r2)).le
    · rw [residueCard_eq_point]
      refine pol_root (fun a ha => ?_) hx
      obtain ⟨y, hy, z, hz, -, e⟩ := mem_tensorParameter.1 ha
      rw [e, r1 z hz, add_zero]
      exact (abs_le.1 (t2 y hy)).1
  have tp : IsTemperedParameter₂ (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep δ)) := fun a ha => by rw [hb, Multiset.mem_singleton] at ha; rw [ha]
  refine ⟨ep.1, ?_, fun u o ⟨W, hW, s⟩ _ hδ => ?_⟩
  · rintro Q (e | e)
    · exact k _ tp dδ Q e
    · refine k _ (fun a ha => ?_) ((L.parameterDim_dualParameter _).trans dδ) Q e
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
      exact neg_eq_zero.2 (tp y hy)
  · obtain ⟨-, -, ut, -⟩ := H.unr hn cs h c v ⟨o, u⟩ hW s
    have st : D.ψ.loc v = WeilDeligneTheory.psi (WeilDeligneTheory.pt K v.1) := (lp1 D.ψ v).symm.trans (D.std v.1)
    have one := fun s => (ep.2 s).trans (E.unr _ _ _ s (P.std _).2 (addChar_conductor_eq_zero_of_unramified P _ (st ▸ u)) (L.unramified_tensorParameter ut (H.unrδ δ hδ)))
    have c1 := one 0
    rw [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at c1
    refine ⟨c1, ?_⟩
    have := one 1
    rw [c1, one_mul, mul_one, ← Int.cast_neg, Complex.cpow_intCast, residueCard_eq_point_complex] at this
    have q := one_lt_q (WeilDeligneTheory.pt K v.1)
    exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (zero_le_one.trans q.le) q.ne').1 (by
      have := congrArg norm this
      rwa [norm_zpow, Complex.norm_natCast, norm_one] at this))
omit hn in
theorem functorialLiftHypotheses_of_functionalEquation (cs : CasselmanShalikaSymplecticFormula) (W : WeilGroupTheorems) (rx : T.LocalLanglandsCompatibilities) (h : Nonempty (GlobalData K n lam v₀)) (hn : 1 ≤ n)
    (sp : ∀ w, SymmetricPowerDeduction.Spread 1 (lam w)) (X : Aux h.some.ψ n) (G) (hG : G = glob H h hn sp X)
    (rs : RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l) : FunctorialLiftHypotheses G.ψ G.m G.σ0 G.ℒ G.l := by
  subst hG
  exact ⟨H.genericExponentBound_holds hn, H.casselmanShalikaSp_of_casselmanShalika hn cs, H.lBasic hn cs W.psi W.eps,
    inGamMul H.r rx H.lf (glob H h hn sp X) fun _ a => H.sd hn a, rs⟩
end AutomorphicRepresentationsGL
end
end
