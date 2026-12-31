import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.LocalLemmas
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.JacquetIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareTempered
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.ParameterTwists
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.WhittakerLocalComponents
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.RestrictedProductFlath AdelicSymplecticBasics AutomorphicComparison
theorem slice {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
    [TopologicalSpace H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H) {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} {P} (hP : P ∈ R.Span 𝒰) (v)
    (h) (h1 : R.ev v h = 1) : (fun g => P (h * R.emb v g)) ∈ 𝒰 v := by
  refine (Submodule.span_le (p := (𝒰 v).comap (LinearMap.funLeft ℂ ℂ fun g => h * R.emb v g))).2 ?_ hP
  rintro _ ⟨W, hW, rfl⟩
  have : (fun g => ∏ᶠ w, W w (R.ev w (h * R.emb v g))) =
      (∏ᶠ w, if w ∈ ({v} : Finset I) then 1 else W w (R.ev w h)) • W v := funext fun g => by
    rw [RestrictedProductData.fp_S (R.ae_one hW.2 _) {v}, Finset.prod_singleton, map_mul, R.ev_emb, h1, one_mul, mul_comm]
    congr 2; funext w
    split_ifs with e
    · rfl
    · rw [map_mul, R.ev_ne _ _ _ (by simpa using e), mul_one]
  exact (this ▸ (𝒰 v).smul_mem _ (hW.1 v) :)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {l : LeviMeasureData F S0 n}
theorem link (hn : 1 ≤ n) {ρ 𝒰} (hρ : l.Cusp ρ) (hU : IsCompL ψ l ρ 𝒰) : ∃ r : CuspFin F S0 (Fin n),
    ∀ v, ∃ c : LocComp r v, AutomorphicRepresentationsGL.IsIsomorphicRep (localComponentRep c) (invariantSubrepresentation (𝒰 v) (hU.1 v).1.1) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r, -, rfl⟩ := exists_cuspFin_of_cuspRep (m := l.m) hρ
  refine ⟨r, fun v => ?_⟩
  obtain ⟨c, -⟩ := cuspFin_local_decomposition r v
  let R := restrictedProductGeneralLinear F S0 (Fin n)
  have je : ∀ h y, r.j (r.π h y) = rt (finiteAdelicLiftGL h) (r.j y) := fun h y => r.j_eq h _ y (lift_iff.2 rfl)
  have ct : ∀ y, Continuous (ex (r.j y)) := fun y => E2.ex_cont (hρ.1.1 (r.j_mem y)).1
  have sm : ∀ y, FinSmooth (ex (r.j y)) := fun y => fs_iff.2
    (mem_of_superset ((r.smooth y).mem_nhds (by simp)) fun h e => by
      show rt _ _ = _
      rw [← je, show r.π h y = y from e])
  obtain ⟨y, hy⟩ : ∃ y, r.j (c.j y) ≠ 0 := by
    by_contra! z
    have i := (r.irr.2 (LinearMap.ker r.j) fun g y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [je, hy]; rfl).resolve_right fun h => r.j_ne (LinearMap.ker_eq_top.1 h)
    exact c.j_ne (LinearMap.ext fun y => (Submodule.mem_bot ℂ).1 (i ▸ z y))
  obtain ⟨⟨g, h⟩, hg⟩ := Function.ne_iff.1 fun e =>
    hy ((Four.inFourier hn ψ l (inBddL hn l) _ hρ _ (r.j_mem _)).1 e)
  let h' := h * (R.emb v (R.ev v h))⁻¹
  let Φ : c.Y →ₗ[ℂ] 𝒰 v :=
    { toFun := fun y => ⟨fun a => WL ψ l (ex (r.j (c.j y))) (g, h' * R.emb v a),
        slice R ((span_eq 𝒰).ge (hU.2.2 _ (r.j_mem _) (sm _) g)) v h' (by simp [h', R.ev_emb])⟩
      map_add' := fun x y => Subtype.ext (funext fun a => by
        simp only [map_add]; exact E4.whittaker_add₂ (ct _) (ct _) _)
      map_smul' := fun z x => Subtype.ext (funext fun a => by
        simp only [map_smul]; exact E4.leviWhittaker_smul _ _ _) }
  refine ⟨c, AutomorphicRepresentationsGL.Loc.iso_of_irreducible_of_ne_zero c.irr (good_sub _ (hU.1 v).1.2.2.1 (hU.1 v).1.2.1 (hU.1 v).1.2.2.2.1).2 Φ
    (fun e => hg ?_) fun b y => Subtype.ext (funext fun a => ?_)⟩
  · have := congrFun (congrArg Subtype.val (LinearMap.congr_fun e y)) (R.ev v h)
    simp only [Φ, h', LinearMap.coe_mk, AddHom.coe_mk, inv_mul_cancel_right] at this
    exact this
  · show WL ψ l (ex (r.j (c.j (c.π b y)))) _ = WL ψ l _ (g, h' * R.emb v (a * b))
    rw [c.j_eq b _ y (finitePlaceEmbeddingGL_spec v b), je, extend_rightTranslate_finite, E4.leviWhittaker_rightTranslate, map_mul, ← mul_assoc]
    simp; rfl
theorem jac {v : Pl F} {χ : AddChar (Fv F v) Circle} (c : Continuous χ) (c1 : χ ≠ 1) (𝔣 : Fam n v) : InJac 𝔣 χ :=
  WhittakerFunctionals.inJac c c1 (GelfandKazhdan.inWhAll F n inIrrAdm casselmanCriterionGL_holds v χ 𝔣 c c1)
theorem subquotient_induced_of_le_whittaker {v : Pl F} {χ : AddChar (Fv F v) Circle} (c : Continuous χ) (c1 : χ ≠ 1) {𝔣 : Fam n v} {z 𝒱}
    (h : IsRightInvariantSpace 𝒱) (le : 𝒱 ≤ 𝔣.FamilyWhittakerModel χ z) : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace 𝔣.β (fun i => squareIntegrableRep (𝔣.δ i)) z) (invariantSubrepresentation 𝒱 h) :=
  let ⟨A, a1, a2, T, a3, a4⟩ := E2.subquotient_of_le_whittakerModel (jac c c1 𝔣) h le
  ⟨A, a1, a2, (quo_self h).comp T a3 a4⟩
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc in
theorem gamma_eq_of_cuspidalSupport_eq {l : SymmetricPowerDeduction.Loc} (H : l.Laws) {φ φ' : l.Par} (e : sup φ = sup φ') (s : ℂ) :
    parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP φ') (1 - s) = parameterEpsilon φ' s * ParameterLFactorInv φ' s * ParameterLFactorInv (dualP φ) (1 - s) := by
  have d : ∀ φ : l.Par, Differentiable ℂ fun s => ParameterLFactorInv φ (1 - s) := fun φ =>
    (H.diff_L φ).1.comp (by fun_prop)
  obtain ⟨u, hu⟩ := (H.diff_L (dualP (sup φ'))).2.ex
  refine ext_half ((((H.diff_eps φ).1.mul (H.diff_L φ).1).mul (d _))) ((((H.diff_eps _).1.mul (H.diff_L _).1).mul
    (d _))) 0 ((holdsCodiscretely_ne_zero_of_differentiable (d (dualP (sup φ'))) ⟨1 - u, by simpa using hu⟩).mono fun s hs _ => ?_) s
  refine mul_right_cancel₀ hs ?_
  have a := H.gam φ s; have b := H.gam φ' s
  rw [e] at a
  simp only [Pi.mul_apply]
  linear_combination ParameterLFactorInv (dualP φ') (1 - s) * a - ParameterLFactorInv (dualP φ) (1 - s) * b
theorem val_le {v : Pl F} {x : Fv F v} (h : ‖x‖ ≤ qv v) : Valued.v x ≤ WithZero.exp 1 := by
  obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp 1)
  rw [← hy, ← Valued.toNormedField.norm_le_iff, norm_of_val v hy]
  simpa using h
end AutomorphicRepresentationsGL.WhittakerLocalComponents
end
end
section
open NumberField Filter Topology IsDedekindDomain Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData EulerProductAnalysis AutomorphicComparison WeilDeligneTheory
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield} {n : ℕ} {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}
theorem AutomorphicLFunctionHypotheses.pfe (A : AutomorphicLFunctionHypotheses) (lf : LocalFacts (world X)) (sh : LocalFactorShape (world X)) {τ π : UC K.K}
    (h : τ.1.1 ≠ π.1.1) (T : Finset (SymplecticTransfer.Pf K.K {v₀}))
    (u : ∀ v ∉ T, Unr (τ.par (.inl v.1)) ∧ Unr (π.par (.inl v.1)) ∧ nPsi (pt K v.1) (psi (pt K v.1)) = 0)
    (φ : ∀ v : SymplecticTransfer.Pf K.K {v₀}, ((world X).loc K (.inl v.1)).Par) (hφ : ∀ v, sup (pp X τ π (.inl v.1)) = sup (φ v)) :
    ∃ a b : ℂ → ℂ, Differentiable ℂ a ∧ Differentiable ℂ b ∧
      (∀ s : ℂ, 1 < s.re → a s = ∏' v : {v // v ∉ T}, (ParameterLFactorInv (pp X τ π (.inl v.1.1)) s)⁻¹ ∧
        b s = ∏' v : {v // v ∉ T}, (ParameterLFactorInv (dualP (pp X τ π (.inl v.1.1))) s)⁻¹) ∧
      ∀ s, a s * ((ParameterLFactorInv (dualP (pp X τ π (.inl v₀))) (1 - s) * ∏ w, ParameterLFactorInv (dualP (pp X τ π (.inr w))) (1 - s)) *
          ∏ v ∈ T, ParameterLFactorInv (dualP (φ v)) (1 - s)) =
        b (1 - s) * ((parameterEpsilon (pp X τ π (.inl v₀)) s * ParameterLFactorInv (pp X τ π (.inl v₀)) s *
          ∏ w, parameterEpsilon (pp X τ π (.inr w)) s * ParameterLFactorInv (pp X τ π (.inr w)) s) *
          ∏ v ∈ T, parameterEpsilon (φ v) s * ParameterLFactorInv (φ v) s) := by
  obtain ⟨f, g, e, Q, C⟩ := A.core lf sh τ π
  obtain ⟨-, rfl, -⟩ := C.cases.resolve_right fun ⟨t, a, _⟩ => h (by
    have := congrArg (·.1.1) a
    simpa only [UC.dual_val, UC.abs_val] using this)
  let S : Finset (SymmetricPowerDeduction.Pl K) := (insert v₀ (T.map (Function.Embedding.subtype _))).disjSum Finset.univ
  have n0 : v₀ ∉ T.map (Function.Embedding.subtype _) := fun c => by
    obtain ⟨x, -, e⟩ := Finset.mem_map.1 c
    exact x.2 (Finset.mem_singleton.2 e)
  have pS : ∀ F : SymmetricPowerDeduction.Pl K → ℂ, ∏ v ∈ S, F v = (F (.inl v₀) * ∏ w, F (.inr w)) * ∏ v ∈ T, F (.inl v.1) :=
    fun F => by rw [Finset.prod_disjSum, Finset.prod_insert n0, Finset.prod_map]; simp only [mul_right_comm]; rfl
  let E : {v // v ∉ T} ≃ Out S :=
    { toFun := fun v => ⟨v.1.1, by simpa [S, v.2] using v.1.2⟩
      invFun := fun v => ⟨⟨v.1, fun c => v.2 (by simp [S, Finset.mem_singleton.1 c])⟩, fun c => v.2
        (Finset.inl_mem_disjSum.2 (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ c)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have u' := fun v hv => u _ (E.symm ⟨v, hv⟩).2
  have b : Big τ π S := ⟨fun w => by simp [S], fun v hv => ⟨(u' v hv).1, (u' v hv).2.1⟩⟩
  have ut := fun v hv => (lf.laws K (.inl v)).unramified_tensorParameter (b.2 v hv).1 (b.2 v hv).2
  refine ⟨_, _, C.df.mul (diff_S lf (pp X τ π) S), C.dg.mul (diff_S lf (dualFamily₂ (pp X τ π)) S),
    fun s hs => ⟨?_, ?_⟩, fun s => ?_⟩
  · refine ((C.lam S b s hs).trans (one_mul _)).trans (Eq.trans ?_ (E.tprod_eq
      fun v => (ParameterLFactorInv (pp X τ π (.inl v.1)) s)⁻¹).symm)
    exact (eul_prod lf sh ut (fun v a ha => (A.abs_pairParameter_lt_one τ π v a ha).trans hs) (A.summable_term_pairParameter b s hs).hasSum).tprod_eq.symm
  · refine ((C.completedLFunctionDual S b s hs).trans (one_mul _)).trans (Eq.trans ?_ (E.tprod_eq
      fun v => (ParameterLFactorInv (dualFamily₂ (pp X τ π) (.inl v.1)) s)⁻¹).symm)
    refine (eul_prod lf sh (fun v hv => (lf.laws K _).unramified_dualParameter (ut v hv)) ?_ ?_).tprod_eq.symm
    · rw [A.dualF_pp_eq_pp_dual lf]; exact fun v a ha => (A.abs_pairParameter_lt_one _ _ v a ha).trans hs
    · rw [A.dualF_pp_eq_pp_dual lf]; exact (A.summable_term_pairParameter (A.big_dual lf b) s hs).hasSum
  · obtain ⟨S', h1, h2⟩ := (C.eps.and (eventually_ge_atTop S)).exists
    have : e s = ∏ v ∈ S, parameterEpsilon (pp X τ π v) s := (h1 s).trans (Finset.prod_subset h2 (by
      rintro (v | w) - hv
      · exact A.W.eps.unr _ _ _ _ (A.W.psi.std (pt K v)).2 (u' v hv).2.2 (ut v hv)
      · exact absurd (b.1 w) hv)).symm
    have G : ∀ s, (∏ v ∈ T, parameterEpsilon (pp X τ π (.inl v.1)) s) * (∏ v ∈ T, ParameterLFactorInv (pp X τ π (.inl v.1)) s) *
        ∏ v ∈ T, ParameterLFactorInv (dualP (φ v)) (1 - s) = (∏ v ∈ T, parameterEpsilon (φ v) s * ParameterLFactorInv (φ v) s) *
        ∏ v ∈ T, ParameterLFactorInv (dualP (pp X τ π (.inl v.1))) (1 - s) := fun s => by
      simp only [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => WhittakerLocalComponents.gamma_eq_of_cuspidalSupport_eq (lf.laws K _) (hφ v) s
    simp only [Pi.mul_apply, C.fe s, this, pS, Finset.prod_mul_distrib, dualFamily₂] at G ⊢
    linear_combination (g (1 - s) * parameterEpsilon (pp X τ π (.inl v₀)) s * (∏ w, parameterEpsilon (pp X τ π (.inr w)) s) *
      ParameterLFactorInv (pp X τ π (.inl v₀)) s * (∏ w, ParameterLFactorInv (pp X τ π (.inr w)) s) *
      ParameterLFactorInv (dualP (pp X τ π (.inl v₀))) (1 - s) * ∏ w, ParameterLFactorInv (dualP (pp X τ π (.inr w))) (1 - s)) * G s
set_option maxHeartbeats 800000 in
theorem AutomorphicLFunctionHypotheses.rankinSelbergFunctionalEquation_of_components (A : AutomorphicLFunctionHypotheses) (lf : LocalFacts (world X)) (sh : LocalFactorShape (world X)) (R : LLC (world X))
    (hR : ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)),
      R.rec' ρ = rec' (pt K v) ι ρ) (G : Glob R K n lam v₀) (hn : 1 ≤ n) (std : StdPsi G.ψ)
    (hτ : ∀ σ, SymplecticTransfer.InT G.ψ G.m G.σ0 σ → (world X).rank (G.tau σ) ≠ n ∧ SD (G.tau σ))
    (hre : ∀ σ σ', SymplecticTransfer.InT G.ψ G.m G.σ0 σ → SymplecticTransfer.InT G.ψ G.m G.σ0 σ' → ∀ w,
      (world X).par (G.tau σ) (.inr w) = (world X).par (G.tau σ') (.inr w))
    (hu : ∀ σ 𝒲 v, SymplecticTransfer.InT G.ψ G.m G.σ0 σ → SymplecticTransfer.IsComp G.ψ G.m σ 𝒲 → SymplecticTransfer.OddUnram v.1 (G.ψ.loc v) →
      (∃ W ∈ 𝒲 v, SymplecticTransfer.IsNormalizedSphericalSp W) → Unr ((world X).par (G.tau σ) (.inl v.1))) :
    SymplecticTransfer.RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l := by
  intro ρ 𝒰 hρ hU
  by_cases ne : ∃ σ, SymplecticTransfer.InT G.ψ G.m G.σ0 σ
  swap
  · exact ⟨1, 1, differentiable_const _, differentiable_const _, one_ne_zero, one_ne_zero,
      fun σ _ h => absurd ⟨σ, h⟩ ne⟩
  obtain ⟨σ₀, h₀⟩ := ne
  have nn : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨r, hr⟩ := WhittakerLocalComponents.link hn hρ hU
  let C := cuspFormDictionary₂ A.G.flath A.B.cusps A.B.abs A.G.loc.ht A.B.locF R hR K {v₀}
  let π : UC K.K := C.cusp r 0
  have gd := fun v => good_sub (hU.1 v).1.1 (hU.1 v).1.2.2.1 (hU.1 v).1.2.1 (hU.1 v).1.2.2.2.1
  have pπ : ∀ v, π.par (.inl v.1) = R.rec' (invariantSubrepresentation (𝒰 v) (hU.1 v).1.1) := fun v => by
    obtain ⟨c, i⟩ := hr v
    refine (C.par r 0 v c nn).trans ?_
    rw [Complex.ofReal_zero, zero_mul, tw_zero, hR, hR]
    exact (A.G.recs.1 (pt K v.1)).iso _ _ (Equiv.refl _) _ _ ⟨c.smooth, c.irr⟩ (i.imp fun _ he g y => he g y)
  let θ₀ := pp X (G.tau σ₀) π
  have dL := fun v => ((lf.laws K v).diff_L (θ₀ v)).1
  have dL' := fun v => ((lf.laws K v).diff_L (dualP (θ₀ v))).1
  have dE := fun v => (lf.laws K v).diff_eps (θ₀ v)
  have nL : ∀ v, ParameterLFactorInv (θ₀ v) 1 ≠ 0 := fun v => parameterLFactorInv_ne_zero_of_abs_lt_re lf sh v _ (A.abs_pairParameter_lt_one _ _ v)
  have nL' : ∀ v, ParameterLFactorInv (dualP (θ₀ v)) 1 ≠ 0 := fun v => parameterLFactorInv_ne_zero_of_abs_lt_re lf sh v _
    (congrFun (A.dualF_pp_eq_pp_dual lf (G.tau σ₀) π) v ▸ A.abs_pairParameter_lt_one _ _ v : ∀ a ∈ dualFamily₂ θ₀ v, |a.2| < 1)
  refine ⟨fun s => parameterEpsilon (θ₀ (.inl v₀)) (s + 1 / 2) * ParameterLFactorInv (θ₀ (.inl v₀)) (s + 1 / 2) *
      ∏ w, parameterEpsilon (θ₀ (.inr w)) (s + 1 / 2) * ParameterLFactorInv (θ₀ (.inr w)) (s + 1 / 2),
    fun s => ParameterLFactorInv (dualP (θ₀ (.inl v₀))) (1 - (s + 1 / 2)) * ∏ w, ParameterLFactorInv (dualP (θ₀ (.inr w))) (1 - (s + 1 / 2)),
    ((differentiable_comp_add_const_complex (dE _).1 _).mul (differentiable_comp_add_const_complex (dL _) _)).mul (.fun_finsetProd fun w _ => (differentiable_comp_add_const_complex (dE _).1 _).mul (differentiable_comp_add_const_complex (dL _) _)),
    ((dL' _).comp (by fun_prop)).mul (.fun_finsetProd fun w _ => (dL' _).comp (by fun_prop)),
    Function.ne_iff.2 ⟨1 / 2, ?_⟩, Function.ne_iff.2 ⟨-(1 / 2), ?_⟩, fun σ 𝒲 h1 h2 p T un => ?_⟩
  · simp only [add_halves]
    exact mul_ne_zero (mul_ne_zero ((dE _).2 _) (nL _))
      (Finset.prod_ne_zero_iff.2 fun w _ => mul_ne_zero ((dE _).2 _) (nL _))
  · simp only [neg_add_cancel, sub_zero]
    exact mul_ne_zero (nL' _) (Finset.prod_ne_zero_iff.2 fun w _ => nL' _)
  let τ : UC K.K := G.tau σ
  let φ := fun v => ∑ i, R.rec' ((squareIntegrableRep ((p.fam v).δ i)).tw (p.z v i))
  have eφ : ∀ v, φ v = ∑ i, Gl.twP (x := pt K v.1) (p.z v i) (R.rec' (squareIntegrableRep ((p.fam v).δ i))) := fun v =>
    Finset.sum_congr rfl fun i _ => by
      rw [hR, hR]
      exact ((A.B.recX (pt K v.1)).1 _ _ _ (sq_good _)).2.trans (Gl.tensor_normCharacter_eq_twist _ _)
  have sd : ∀ v, dualP (τ.par v) = τ.par v := fun v => (A.par_dual τ v).symm.trans
    (congrArg (UC.par · v) (hτ σ h1).2)
  have sp : ∀ v, sup (π.par (.inl v.1)) = sup (φ v) := fun v => pπ v ▸
    R.supp _ _ _ _ (fun i => sq_good _) (gd v) (WhittakerLocalComponents.subquotient_induced_of_le_whittaker (G.ψ.loc_cont v) (G.ψ.ne v) _ (p.le v))
  have f1 : ∀ v (s : ℂ) w, (∀ i, w i = s + p.z v i) →
      SymplecticTransfer.iL G.ℒ (𝒲 v) (p.fam v) w = ParameterLFactorInv (tenP (τ.par (.inl v.1)) (φ v)) s ∧
      SymplecticTransfer.eps G.ℒ (𝒲 v) (p.fam v) w = parameterEpsilon (tenP (τ.par (.inl v.1)) (φ v)) s := fun v s w e => by
    erw [eφ, tensorParameter_sum, parameterLFactorInv_sum₂, parameterEpsilon_sum]
    constructor <;> refine Finset.prod_congr rfl fun i _ => ?_
    · erw [Gl.tensor_twist₂, Gl.L_tw, ← e]; exact (G.Lε σ 𝒲 h1 h2 v _ i _ _).1
    · erw [Gl.tensor_twist₂, Gl.eps_tw, ← e]; exact (G.Lε σ 𝒲 h1 h2 v _ i _ _).2.2
  have f2 : ∀ v (s : ℂ) w, (∀ i, w i = s + -p.z v i) →
      SymplecticTransfer.iLd G.ℒ (𝒲 v) (p.fam v) w = ParameterLFactorInv (dualP (tenP (τ.par (.inl v.1)) (φ v))) s := fun v s w e => by
    erw [(lf.laws K (.inl v.1)).dual_tensorParameter, sd, eφ, dualParameter_sum, tensorParameter_sum, parameterLFactorInv_sum₂]
    refine Finset.prod_congr rfl fun i _ => ?_
    erw [Gl.dual_tw, Gl.tensor_twist₂, Gl.L_tw, ← e]; exact (G.Lε σ 𝒲 h1 h2 v _ i _ _).2.1
  have uπ : ∀ v ∉ T, Unr (π.par (.inl v.1)) := fun v hv => by
    obtain ⟨W, w1, w2⟩ := (un v hv).2.1
    rw [pπ, ← tw_zero (invariantSubrepresentation _ _)]
    exact (R.sph _ _ (gd v)).2 ⟨⟨W, w1⟩, fun e => one_ne_zero (w2.1.symm.trans
      (congrFun (congrArg Subtype.val e) 1)), fun k hk => Subtype.ext (w2.2 k hk)⟩
  have eq : ∀ v ∉ T, π.par (.inl v.1) = φ v := fun v hv => by
    have uφ : Unr (φ v) := unr_sum.2 fun i => by
      have := ((p.fam v).δ i).irr.1
      obtain ⟨y, hy⟩ := exists_ne (0 : ((p.fam v).δ i).V)
      exact (R.sph _ _ (sq_good _)).2 ⟨y, hy, fun k hk => by
        show ((p.fam v).δ i).π k y = y
        rw [(un v hv).1.2.2 i k hk]; rfl⟩
    exact ((lf.laws K _).sup_unr (uπ v hv)).symm.trans ((sp v).trans ((lf.laws K _).sup_unr uφ))
  obtain ⟨a, b, da, db, e1, e2⟩ := A.pfe lf sh (τ := τ) (π := π)
    (fun e => (hτ σ h1).1 (e.trans ((C.rank r 0 nn).trans (Fintype.card_fin n)))) T (fun v hv =>
      ⟨hu σ 𝒲 v h1 h2 (un v hv).1.1 (un v hv).2.2, uπ v hv, by
        have e0 : Sp.locPsi G.ψ v.1 = G.ψ.loc v := dif_neg v.2
        have e : G.ψ.loc v = psi (pt K v.1) := e0.symm.trans (std v.1)
        have N := A.W.psi.additiveCharacterLevel _ _ (A.W.psi.std (pt K v.1)).2
        obtain ⟨a1, x, a2, a3⟩ := (un v hv).1.1.2
        have := (N 0).1 fun (y : AdelicSymplecticBasics.Fv K.K v.1) hy => Eq.trans (DFunLike.congr_fun e y).symm
          (a1 y (Valued.toNormedField.norm_le_one_iff.2 hy))
        have := mt (N 1).2 fun c => a3 ((DFunLike.congr_fun e x).trans (c x (WhittakerLocalComponents.val_le (F := K.K) a2)))
        omega⟩) (fun v => tenP (τ.par (.inl v.1)) (φ v)) fun v =>
      ((lf.laws K _).supTensor _ _).trans ((congrArg (tenP _) (sp v)).trans ((lf.laws K _).supTensor _ _).symm)
  refine ⟨1, fun s => a (s + 1 / 2), fun s => b (1 - (s + 1 / 2)), 1 / 2, differentiable_const _, one_ne_zero,
    differentiable_comp_add_const_complex da _, db.comp (by fun_prop), fun s hs => ?_, fun s => ?_⟩
  · have := e1 (s + 1 / 2) (by simp at hs ⊢; linarith)
    have k : ∀ v ∉ T, pp X τ π (.inl v.1) = tenP (τ.par (.inl v.1)) (φ v) := fun v hv =>
      congrArg (tenP (τ.par (.inl v.1))) (eq v hv)
    refine ⟨this.1.trans (Eq.trans ?_ (one_mul _).symm), (congrArg b (by ring)).trans
      (this.2.trans (Eq.trans ?_ (one_mul _).symm))⟩ <;> refine tprod_congr fun v => congrArg (·⁻¹) ?_
    · rw [k _ v.2]; exact (f1 v.1 _ _ fun _ => rfl).1.symm
    · rw [k _ v.2]; exact (f2 v.1 _ _ fun _ => sub_eq_add_neg _ _).symm
  · have t0 : θ₀ (.inl v₀) = pp X τ π (.inl v₀) := congrArg (tenP · _) (G.tau0 _ _ h₀ h1)
    have t1 : ∀ w, θ₀ (.inr w) = pp X τ π (.inr w) := fun w => congrArg (tenP · _) (hre _ _ h₀ h1 w)
    have g1 : ∀ v, SymplecticTransfer.gD G.ℒ (𝒲 v) (p.fam v) (fun i => p.z v i + s) =
      ParameterLFactorInv (dualP (tenP (τ.par (.inl v.1)) (φ v))) (1 - (s + 1 / 2)) := fun v => f2 v _ _ fun i => by ring
    have g2 : ∀ v, SymplecticTransfer.gN G.ℒ (𝒲 v) (p.fam v) (fun i => p.z v i + s) =
        parameterEpsilon (tenP (τ.par (.inl v.1)) (φ v)) (s + 1 / 2) * ParameterLFactorInv (tenP (τ.par (.inl v.1)) (φ v)) (s + 1 / 2) :=
      fun v => congrArg₂ (· * ·) (f1 v _ _ fun i => by ring).2 (f1 v _ _ fun i => by ring).1
    simp only [t0, t1, g1, g2]
    exact e2 _
theorem rankinSelbergFunctionalEquation_of_unramified (W : WeilGroupTheorems) (B : Bas) (P : GlobalGLTheorems) (O : T.ParOps) (hE : WeilDeligneTheory.T.EpsLoc) (R : LLC (world X))
    (hR : ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)),
      R.rec' ρ = rec' (pt K v) ι ρ) (G : Glob R K n lam v₀) (l11 : TwistFamilyLocalParameters (world X)) (hp : (2 * n + 1).Prime)
    (hv : Dv v₀ 2) (hs : ∀ w, Spread 1 (lam w)) (std : StdPsi G.ψ)
    (hu : ∀ σ 𝒲 v, SymplecticTransfer.InT G.ψ G.m G.σ0 σ → SymplecticTransfer.IsComp G.ψ G.m σ 𝒲 → SymplecticTransfer.OddUnram v.1 (G.ψ.loc v) →
      (∃ W ∈ 𝒲 v, SymplecticTransfer.IsNormalizedSphericalSp W) → Unr ((world X).par (G.tau σ) (.inl v.1))) :
    SymplecticTransfer.RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l :=
  have k := fun σ h => l11 K n lam v₀ hp hv hs _ ((G.T_eq _).2 ⟨σ, h, rfl⟩)
  AutomorphicLFunctionHypotheses.rankinSelbergFunctionalEquation_of_components ⟨W, B, P, O⟩ (localFacts weil hE _) (localShape_world weil hE _) R hR G (one_le_of hp) std
    (fun σ h => ⟨by rw [(k σ h).1]; omega, (k σ h).2.1⟩)
    (fun σ σ' h h' w => (Multiset.map_id' _).symm.trans
      ((((k σ h).2.2.2.2 w).trans ((k σ' h').2.2.2.2 w).symm).trans (Multiset.map_id' _))) hu
end AutomorphicRepresentationsGL
end
end
