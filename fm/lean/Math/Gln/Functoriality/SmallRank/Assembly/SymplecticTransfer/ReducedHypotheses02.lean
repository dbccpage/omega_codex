import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.ReducedHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.CompactCoefficientsCuspidal
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticCartan
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.WhittakerFunctions
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SeparationLemma
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.HarishChandraXi
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.KostantConvexity
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ConstantTerms
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {t : (Pf F S0 →₀ (Fin n → ℤ)) → FiniteAdelicSymplecticGroup F S0 n}
theorem exists_iwasawa_finiteAdelicSp (ht : ∀ a v, spMap (finiteAdeleEval v) (t a) = mS (tμ n v.1 (a v))) (g : FiniteAdelicSymplecticGroup F S0 n) :
    ∃ a, ∃ x ∈ unipotentRadicalSp (wtB n) (Af F S0), ∃ k ∈ Kf S0 n, g = x * t a * k := by
  have h : ∀ v : Pf F S0, ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∃ μ, ∃ k ∈ Kv n v.1,
      spMap (finiteAdeleEval v) g = x * mS (tμ n v.1 μ) * k ∧ (spMap (finiteAdeleEval v) g ∈ Kv n v.1 → x = 1 ∧ μ = 0) := fun v => by
    by_cases hv : spMap (finiteAdeleEval v) g ∈ Kv n v.1
    · exact ⟨1, one_mem _, 0, _, hv, by simp [tμ_zero], fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨x, a, μ, k, b, e⟩ := iwasawa_decomposition_symplectic_local (spMap (finiteAdeleEval v) g)
      exact ⟨x, a, μ, k, b, e, fun h => absurd h hv⟩
  choose x hx μ k hk e h0 using h
  have ev := eventually_spMap_evf_mem_Kv g
  obtain ⟨X, hX⟩ := exists_finiteAdelicSp_map_eq x (ev.mono fun v hv => by rw [(h0 v hv).1]; exact one_mem _)
  obtain ⟨K, hK⟩ := exists_finiteAdelicSp_map_eq k (Eventually.of_forall hk)
  refine ⟨Finsupp.ofSupportFinite μ ((eventually_cofinite.1 ev).subset fun v hv h => hv (h0 v h).2), X,
    mem_unipotentRadicalSp.2 (radical_iff_forall_finiteAdeleEval.2 fun v => mem_unipotentRadicalSp.1 (show spMap (finiteAdeleEval v) X ∈ _ from hX v ▸ hx v)), K,
    mem_Kf.2 fun v => hK v ▸ hk v, finiteAdelicSp_ext fun v => ?_⟩
  rw [spMap_mul, spMap_mul, hX, hK, ht, e]; rfl
theorem finiteAdelicSp_haar_isMulRightInvariant (ht : ∀ a v, spMap (finiteAdeleEval v) (t a) = mS (tμ n v.1 (a v))) (μ : Measure (FiniteAdelicSymplecticGroup F S0 n))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine right_of_mod μ fun g => ?_
  obtain ⟨a, x, hx, k, hk, rfl⟩ := exists_iwasawa_finiteAdelicSp ht g
  obtain ⟨s, hs⟩ := exists_units_tendsto_zero_finiteAdeles (F := F) (S0 := S0)
  have hK : ∀ k ∈ Kf S0 n, modularCharacter k = 1 := fun _ => mod_compact Kf_compact
  have e1 : modularCharacter x = 1 := by
    obtain ⟨m, hm⟩ := ((tendsto_tS_conj_one (wtB n) hs hx).eventually (Kf_open.mem_nhds (one_mem _))).exists
    rw [← chi_conj _ (tS (wtB n) (s m))]; exact hK _ hm
  have e2 : modularCharacter (t a) = 1 := by
    have e : wSp n _ * t a * (wSp n _)⁻¹ = (t a)⁻¹ := finiteAdelicSp_ext fun v => by
      have e : invTranspose (tμ n v.1 (a v)) = (tμ n v.1 (a v))⁻¹ := by
        refine Units.ext ?_
        change ((tμ n v.1 (a v))⁻¹).valᵀ = _
        rw [← tμ_neg, tμ, diagonalGL_val, diagonal_transpose]
      rw [spMap_mul, spMap_mul, spMap_inv, spMap_inv, ht, spMap_wSp, weylElement_mul_siegelLevi, mul_inv_cancel_right, e, siegelLevi_inv]
    have h := chi_conj modularCharacter (wSp n _) (t a)
    rw [e] at h
    refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    rw [sq]; nth_rw 2 [← h]
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, e1, e2, hK k hk]; simp
theorem mod_step (ht : ∀ a v, spMap (finiteAdeleEval v) (t a) = mS (tμ n v.1 (a v)))
    (ν : Measure (unipotentRadicalSp (n := n) (wtB n) (Af F S0))) [ν.IsHaarMeasure] (v : Pf F S0) (a b)
    (hab : ∀ w ≠ v, a w = b w) (hb : b v = 0) : ENNReal.ofReal (δinv n v.1 (a v)) *
      ν {x | (t a)⁻¹ * x.1 * t a ∈ Kf S0 n} = ν {x | (t b)⁻¹ * x.1 * t b ∈ Kf S0 n} := by
  let R : Set (unipotentRadicalSp (n := n) (wtB n) (Af F S0)) := {x | ∀ w ≠ v,
    (mS (tμ n w.1 (b w)))⁻¹ * spMap (finiteAdeleEval w) x.1 * mS (tμ n w.1 (b w)) ∈ Kv n w.1}
  have sc : ∀ w, Continuous fun x : unipotentRadicalSp (n := n) (wtB n) (Af F S0) => spMap (finiteAdeleEval w) x.1 := fun w =>
    (spMap_cont (continuous_finiteAdeleEval w)).comp continuous_subtype_val
  have hR : MeasurableSet R := by
    have : R = ⋂ w, ⋂ _ : w ≠ v, (fun x => (mS (tμ n w.1 (b w)))⁻¹ * spMap (finiteAdeleEval w) x.1 * mS (tμ n w.1 (b w))) ⁻¹'
      (Kv n w.1 : Set _) := by ext x; simp [R]
    rw [this]
    exact (isClosed_iInter fun w => isClosed_iInter fun _ => isCompact_integralSp.isClosed.preimage
      ((continuous_const.mul (sc w)).mul continuous_const)).measurableSet
  let ev : unipotentRadicalSp (n := n) (wtB n) (Af F S0) → unipotentRadicalSp (n := n) (wtB n) (Fv F v.1) := fun x =>
    ⟨_, spMap_mem_unipotentRadicalSp (finiteAdeleEval v) x.2⟩
  have me : Measurable ev := ((sc v).subtype_mk _).measurable
  let Φ := (ν.restrict R).map ev
  have ap : ∀ s, MeasurableSet s → Φ s = ν (ev ⁻¹' s ∩ R) := fun s hs => by
    rw [map_apply me hs, restrict_apply (me hs)]
  have li : Φ.IsMulLeftInvariant := ⟨fun y => Measure.ext fun s hs => by
    rw [map_apply (measurable_const_mul y) hs, ap _ (measurable_const_mul y hs), ap _ hs,
      ← measure_preimage_mul ν ⟨finitePlaceEmbeddingSp v y.1, embG_mem_unipotentRadicalSp y.2⟩ (ev ⁻¹' s ∩ R)]
    congr 1; ext x
    refine and_congr ?_ (forall₂_congr fun w hw => ?_)
    · have : ev (⟨finitePlaceEmbeddingSp v y.1, embG_mem_unipotentRadicalSp y.2⟩ * x) = y * ev x := Subtype.ext (by
        change spMap _ (finitePlaceEmbeddingSp v y.1 * x.1) = _
        rw [spMap_mul, eval_finitePlaceEmbeddingSp_self]; rfl)
      simp only [mem_preimage, this]
    · change _ ↔ _ * spMap _ (finitePlaceEmbeddingSp v y.1 * x.1) * _ ∈ _
      rw [spMap_mul, eval_finitePlaceEmbeddingSp_of_ne hw, one_mul]⟩
  let U : (Fin n → ℤ) → Set (unipotentRadicalSp (n := n) (wtB n) (Fv F v.1)) := fun μ =>
    {x | (mS (tμ n v.1 μ))⁻¹ * x.1 * mS (tμ n v.1 μ) ∈ Kv n v.1}
  have Uo : ∀ μ, IsOpen (U μ) := fun μ => isOpen_Kv.preimage (f := fun x : unipotentRadicalSp (n := n) (wtB n) (Fv F v.1) =>
    (mS (tμ n v.1 μ))⁻¹ * x.1 * mS (tμ n v.1 μ))
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have val : ∀ c, (∀ w ≠ v, c w = b w) → Φ (U (c v)) = ν {x | (t c)⁻¹ * x.1 * t c ∈ Kf S0 n} := fun c hc => by
    rw [ap _ (Uo _).measurableSet]
    congr 1; ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Kf, spMap_mul, spMap_inv, ht, U, R, ev]
    refine ⟨fun h w => ?_, fun h => ⟨h v, fun w hw => hc w hw ▸ h w⟩⟩
    by_cases hw : w = v
    · subst hw; exact h.1
    · rw [hc w hw]; exact h.2 w hw
  have fin : Φ (U (b v)) < ⊤ := by
    rw [val b fun _ _ => rfl]
    exact ((((Homeomorph.mulLeft (t b)⁻¹).trans (Homeomorph.mulRight (t b))).isClosedEmbedding.comp
      (unipotentRadicalSp_closed _).isClosedEmbedding_subtypeVal).isCompact_preimage Kf_compact).measure_lt_top
  have lf : IsLocallyFiniteMeasure Φ := ⟨fun y => ⟨(y⁻¹ * ·) ⁻¹' U (b v),
    ((Uo _).preimage (continuous_const_mul _)).mem_nhds (by simp [U, one_mem]), by rwa [measure_preimage_mul]⟩⟩
  let ν0 := haarAny (unipotentRadicalSp (n := n) (wtB n) (Fv F v.1))
  have e := isMulLeftInvariant_eq_smul Φ ν0
  have m1 := modulus_borel_unipotentRadical (a v) ν0 (isOpen_Kv (n := n) (v := v.1)).measurableSet
  rw [← val a hab, ← val b fun _ _ => rfl, e, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  congr 1
  refine m1.trans ?_
  simp [U, hb, tμ_zero]
theorem inIwaF : AdelicIwasawaIntegration (F := F) S0 n := fun μ ν t hμ hν ht => by
  classical
  have := finiteAdelicSp_haar_isMulRightInvariant ht μ
  refine iwasawa_integration_formula μ ν _ (unipotentRadicalSp_closed _) Kf_compact Kf_open t _ (fun a => ?_) (exists_iwasawa_finiteAdelicSp ht) fun a b x hx k hk e => ?_
  · have d1 : ∀ v : Pf F S0, δinv n v.1 0 = 1 := fun v => by simp [δinv]
    induction a using Finsupp.induction with
    | zero =>
      have : t 0 = 1 := finiteAdelicSp_ext fun v => by simp [ht, tμ_zero]
      simp [d1, this]
    | single_add v c b hv hc ih =>
      have b0 : b v = 0 := Finsupp.notMem_support_iff.1 hv
      have fs : ∀ a : Pf F S0 →₀ (Fin n → ℤ), ∀ s : Finset (Pf F S0), a.support ⊆ s →
          ∏ᶠ w, δinv n w.1 (a w) = ∏ w ∈ s, δinv n w.1 (a w) := fun a s hs =>
        finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
          by_contra h
          exact hw (by simp only [Finsupp.notMem_support_iff.1 (mt (@hs w) h), d1])
      have hab : ∀ w ≠ v, (Finsupp.single v c + b) w = b w := fun w hw => by simp [Finsupp.single_eq_of_ne hw]
      rw [← ih, ← mod_step ht ν v _ b hab b0, fs b _ le_rfl, fs _ (insert v b.support)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finset.subset_insert _ _))), Finset.prod_insert hv, ENNReal.ofReal_mul (LC.δinv_pos _).le,
        Finset.prod_congr rfl fun w hw => by rw [hab w (fun h => hv (h ▸ hw))]]
      ring
  · ext1 v
    refine iwasawa_torus_exponent_unique _ _ _ (spMap_mem_unipotentRadicalSp (finiteAdeleEval v) hx) _ (mem_Kf.1 hk v) ?_
    rw [← ht, ← ht, e, spMap_mul, spMap_mul]
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
theorem SymplecticTransferHypotheses.ab (I : SymplecticTransferHypotheses ψ m σ0 ℒ M C l ε) : InputsAB ψ m :=
  ⟨inKostant n, inXi_of I.xi, I.kFiniteness, I.hccusp, inSchurOrth, inMeas_of m I.vol, I.bdd, I.spec, I.flath, inSph ψ n, inSchur F,
    inBruhat, inIwaF, inHeis ψ n⟩
theorem SymplecticTransferHypotheses.ext (I : SymplecticTransferHypotheses ψ m σ0 ℒ M C l ε) : InputsExt F S0 n :=
  ⟨e1Quot, I.e2, I.e4, I.e5, I.e6, fun v χ 𝔣 z a b => ⟨exists_mem_whittakerModel_one_ne_zero (inJac a b (I.whD v χ 𝔣 a b)) z, I.e7 v χ 𝔣 z a b⟩⟩
theorem SymplecticTransferHypotheses.localInputs_of_symplecticTransferHypotheses (I : SymplecticTransferHypotheses ψ m σ0 ℒ M C l ε) : InputsLoc5 ψ m σ0 ℒ M :=
  ⟨inHowe n, inSchurBd n, inSchurDual n, I.ck, I.auxiliaryFact, fun v =>
    let ⟨a, b, c, _, _, h⟩ := I.loc v
    ⟨inIwa n v.1, ⟨tGeo, inBru v.1 n, a, b, gindikinKarpelevichConvergence_holds v.1 n, invariantIntegralParabolic_holds v.1 n⟩, fun 𝔣 =>
      ⟨inJac (ψ.loc_cont v) (ψ.ne v) (I.whD _ _ 𝔣 (ψ.loc_cont v) (ψ.ne v)), (sepAdm F n v.1 c).2 𝔣,
        inKir (inKirS n (ψ.loc_cont v) (ψ.ne v)) 𝔣, (h 𝔣).1, (h 𝔣).2⟩⟩⟩
theorem SymplecticTransferHypotheses.eis (I : SymplecticTransferHypotheses ψ m σ0 ℒ M C l ε) (hn : 1 ≤ n) :
    InputsEis ψ m σ0 ℒ M C l ε :=
  inputsEis_of hn I.eps (fun v =>
    let ⟨a, _, r, b, c, _⟩ := I.loc v
    let ⟨s, h⟩ := sepAdm F n v.1 r
    ⟨bernUni F n v.1 s h a b, s, inGen n (ψ.loc_cont v), c, inKirS n (ψ.loc_cont v) (ψ.ne v)⟩)
    I.gam (inSpecL_of l I.specL) I.four I.flath_levi I.bddL peterWeylDensity_holds
    (commonWhittakerFunction_holds ψ m σ0 hn I.ab peterWeylDensity_holds I.whU I.flath_semilocal I.whR)
    (EisensteinContinuation.inEis_of m l hn I.eps (inMeas_of m I.vol) I.e2 (inSpecL_of l I.specL) I.bddL I.admL) I.rs inProdHaar qU
theorem theoremA5 : SymplecticTransferReduced := by
  intro n d n0 b0 hn hb
  obtain ⟨κ0, h⟩ := FunFinal.theoremA4 n d n0 b0 hn hb
  exact ⟨κ0, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M φ C l ε I hg hN =>
    h κ hκ F S0 hd h0 ψ m σ0 ℒ M φ C l ε I.ab I.ext I.localInputs_of_symplecticTransferHypotheses I.lbasic (I.eis hn) hg hN⟩
end WhittakerFunctionals
end
