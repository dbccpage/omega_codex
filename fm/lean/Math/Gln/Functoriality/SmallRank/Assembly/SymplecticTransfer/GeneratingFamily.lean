import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.ParametersAndSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CentralCharacters
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FixedComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.GramComparison
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.DedekindIndices
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeLatticeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.ConstantZetaIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.TrilinearForm
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalTranslates
import Gln.Functoriality.SmallRank.Algebra.AdicCompletion.DomainCriterion
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.IntegralSumExchange
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AnalyticBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AdelicHeight
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AnnihilatingPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SymmetricSquareGammaFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem ht_nonneg (g : SAdicSymplecticGroup F S0 n) : 0 ≤ ht g :=
  Real.iSup_nonneg fun _ => le_max_of_le_left (norm_nonneg _)
theorem coefficientEstimate_congr {c c' : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ} {M : ℝ} (h : PoincareCoefficientExtension c M)
    (e : ∀ r g u, 0 < u → c r g u = c' r g u) : PoincareCoefficientExtension c' M := by
  obtain ⟨Cf, h1, h2, h3⟩ := h
  exact ⟨Cf, h1, fun r g u hu => (h2 r g u hu).trans (e r g u hu), h3⟩
theorem coefficientEstimate_mul_add {c c' : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ} {M : ℝ} (h : PoincareCoefficientExtension c M) (h' : PoincareCoefficientExtension c' M)
    (a : ℂ) : PoincareCoefficientExtension (fun r g u => a * c r g u + c' r g u) M := by
  obtain ⟨Cf, h1, h2, h3⟩ := h
  obtain ⟨Cf', h1', h2', h3'⟩ := h'
  refine ⟨fun x g u => a * Cf x g u + Cf' x g u, (continuousOn_const.mul h1).add h1',
    fun r g u hu => by simp only [h2 r g u hu, h2' r g u hu], fun 𝒦 hK => ?_⟩
  obtain ⟨C, h⟩ := h3 𝒦 hK
  obtain ⟨C', h'⟩ := h3' 𝒦 hK
  refine ⟨‖a‖ * C + C', fun x g u hg hu => (norm_add_le _ _).trans ?_⟩
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h x g u hg hu) (norm_nonneg _)) (h' x g u hg hu)
theorem coefficientEstimate_zero (M : ℝ) : PoincareCoefficientExtension (fun (_ : Fin n → F) (_ : SAdicSymplecticGroup F S0 n) _ => 0) M :=
  ⟨fun _ _ _ => 0, continuousOn_const, fun _ _ _ _ => rfl, fun _ _ => ⟨0, fun _ _ _ _ _ => by simp⟩⟩
theorem coefficientEstimate_scale {c : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ} {M A : ℝ} (h : PoincareCoefficientExtension c M) (hA : 0 < A) :
    PoincareCoefficientExtension (fun r g u => c r g (u / A)) (max M 0) := by
  obtain ⟨Cf, h1, h2, h3⟩ := h
  refine ⟨fun x g u => Cf x g (u / A), ?_, fun r g u hu => h2 r g _ (by positivity), fun 𝒦 hK => ?_⟩
  · exact h1.comp (f := fun p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ => (p.1, p.2.1, p.2.2 / A)) (by fun_prop)
      fun p hp => div_pos hp hA
  obtain ⟨C, h⟩ := h3 𝒦 hK
  refine ⟨|C| * (1 + A + A⁻¹) ^ max M 0, fun x g u hg hu => (h x g _ hg (by positivity)).trans ?_⟩
  have := ht_nonneg g
  have := norm_nonneg x.1
  have hA' := inv_pos.2 hA
  have hu' := inv_pos.2 hu
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  refine (Real.rpow_le_rpow_of_exponent_le ?_ (le_max_left M 0)).trans
    (Real.rpow_le_rpow (by positivity) ?_ (le_max_right _ _))
  · have : 0 < u / A + (u / A)⁻¹ := by positivity
    linarith
  · rw [inv_div, div_eq_mul_inv, div_eq_mul_inv]
    nlinarith [mul_pos hA hu, mul_pos hA' hu', mul_nonneg (add_pos hA hA').le (add_nonneg this ‹0 ≤ ht g›)]
theorem tAsm1a : TAsm1a := by
  intro h4 hf R n d n0 b0 hn hb
  obtain ⟨ς0, h4⟩ := h4 n d n0 b0 (b0 + n ^ 2) hn hb (by positivity)
  obtain ⟨κ0, M0, h4⟩ := h4 (max ς0 (b0 + n + 2)) (le_max_left _ _)
  have hς : b0 + n + 1 < max ς0 (b0 + n + 2) := lt_max_of_lt_right (by linarith)
  generalize max ς0 (b0 + n + 2) = ς at *
  refine ⟨max κ0 (n + 1), fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ φ M I hL hG hN ⟨pk⟩ => ?_⟩
  have hκ' : (n : ℝ) < κ := lt_of_lt_of_le (lt_max_of_lt_right (by linarith)) hκ
  obtain ⟨a, b, k, da, co⟩ := R F S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb
  obtain ⟨𝓕, h𝓕⟩ := hf F S0 n hn
  replace h4 := h4 κ ((le_max_left _ _).trans hκ) F S0 hd h0 𝓕 h𝓕
  obtain ⟨t, ht⟩ := b hκ' hG
  obtain ⟨Rep, hRep⟩ := exists_isReps (F := F) (n := n)
  obtain ⟨-, -, c1, -, c2⟩ := a hκ' t
  have key : ∀ ξ ∈ φ.Pif ψ, (∀ r, ∀ u > 0, LocallyUniformTails fun (a : Rep r) g => ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 a.1.val.det) *
      ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) ∧
      PoincareCoefficientExtension (cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) ξ) (max M0 0) := by
    have lin : ∀ (a : ℂ) (x y : FiniteAdelicGL₅ F S0 n → ℂ), _ → _ → _ := fun a x y
      (hx : (∀ r, ∀ u > 0, LocallyUniformTails fun (a : Rep r) g => ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 a.1.val.det) *
      x (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) ∧
      PoincareCoefficientExtension (cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) x) (max M0 0))
      (hy : (∀ r, ∀ u > 0, LocallyUniformTails fun (a : Rep r) g => ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 a.1.val.det) *
      y (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) ∧
      PoincareCoefficientExtension (cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) y) (max M0 0)) =>
      show (∀ r, ∀ u > 0, LocallyUniformTails fun (b : Rep r) g => ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix b.1) g *
      (finiteAbsAway S0 b.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 b.1.val.det) *
      (a • x + y) (GeneralLinearGroup.map (toFiniteAdelesAway F S0) b.1)‖) ∧
      PoincareCoefficientExtension (cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) (a • x + y)) (max M0 0) from by
        refine ⟨fun r u hu => (((hx.1 r u hu).smul (norm_nonneg a)).add (hy.1 r u hu)).comp id
          Function.injective_id id continuous_id fun b g => ?_,
          coefficientEstimate_congr (coefficientEstimate_mul_add hx.2 hy.2 a) fun r g u hu => ?_⟩
        · simp only [id, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_add, mul_left_comm, ← norm_mul]; exact norm_add_le _ _
        · have s1 := ((hx.1 r u hu).summable (fun _ _ => norm_nonneg _) g).of_norm
          have s2 := ((hy.1 r u hu).summable (fun _ _ => norm_nonneg _) g).of_norm
          have e : ∀ a : GL (Fin n) F, siegelLeviBlockMatrix a * siegelLeviBlockMatrix 1 = siegelLeviBlockMatrix a := fun a => by
            rw [mM_eq_siegelLevi_val, mM_eq_siegelLevi_val, siegelLevi_one₂]; simp
          simp only [cr, leviWhittakerSum, e]
          split_ifs
          · simp
          rw [← tsum_mul_left, ← (s1.mul_left a).tsum_add s2]
          refine tsum_congr fun b => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    intro ξ hξ
    rw [← pk.span] at hξ
    have z : _ := And.intro (fun r u (_ : u > (0 : ℝ)) => (LocallyUniformTails.zero (ι := Rep r) (X := SAdicSymplecticGroup F S0 n)))
      (coefficientEstimate_zero (F := F) (S0 := S0) (n := n) (max M0 0))
    have z' : (∀ r, ∀ u > 0, LocallyUniformTails fun (a : Rep r) g => ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 a.1.val.det) *
      (0 : FiniteAdelicGL₅ F S0 n → ℂ) (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) ∧
      PoincareCoefficientExtension (cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) 0) (max M0 0) :=
      ⟨by simpa using z.1, coefficientEstimate_congr z.2 fun r g u _ => by simp [cr, leviWhittakerSum]⟩
    induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ξ, hξ, rfl⟩ := hx
      obtain ⟨𝒟, A, hA, e⟩ := da hκ' hL hN t ς hς Rep hRep 𝓕 ξ hξ
      refine ⟨fun r u hu => LocallyUniformlySummable.lt (co hκ' t ς hς Rep hRep ξ hξ r u hu),
        coefficientEstimate_congr (coefficientEstimate_scale (h4 𝒟).2 hA) fun r g u hu => ?_⟩
      rw [e r g _ (by positivity), div_mul_cancel₀ _ hA.ne']
    | zero => exact z'
    | add x y _ _ hx hy => simpa using lin 1 x y hx hy
    | smul a x _ hx => simpa only [add_zero] using lin a x 0 hx z'
  exact ⟨{ Rep := Rep, hRep := hRep, wre := t.wre ψ, wS := t.wS ψ, w_cont := c1, w_N := c2, w_ne := ht
           k := pk.k ς, k_ne := k ς (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
           conv := fun ξ hξ u hu => ((key ξ hξ).1 _ u hu).lu fun _ _ => norm_nonneg _
           dense := dense_emb (CellEstimates.denseRange_emb S0 n)
           ext := fun ξ hξ => ⟨_, (key ξ hξ).2⟩ }⟩
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ} {M : Mps ψ n}
abbrev gv (v : Pf F S0) (a : GL (Fin n) F) : GL (Fin n) (Fv F v.1) := GeneralLinearGroup.map (toV v.1) a
theorem map_finiteAdeleEval_rational (v : Pf F S0) (a : GL (Fin n) F) :
    GeneralLinearGroup.map (finiteAdeleEval v) (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a) = gv v a := rfl
theorem eventually_gv_mem_integralGL (a : GL (Fin n) F) : ∀ᶠ v : Pf F S0 in cofinite, gv v a ∈ IntegralGLSubgroup v.1 (Fin n) :=
  eventually_map_finiteAdeleEval_mem_integralGL (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)
theorem det_gv_eq_toV_det (v : Pf F S0) (a : GL (Fin n) F) : (gv v a).val.det = toV v.1 a.val.det :=
  (RingHom.map_det _ _).symm
theorem line_re {sg : ℤ} (h : sg = 1 ∨ sg = -1) (ς τ : ℝ) :
    (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re = ς := by rcases h with rfl | rfl <;> simp
theorem continuous_and_bounded_tprod_on_line {T : Finset (Pf F S0)} {sg : ℤ} {ℓ : Pf F S0 → ℂ → ℂ} (h : SymFac T b0 sg ℓ)
    (hs : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς) :
    Continuous (fun τ : ℝ => ∏' v, ℓ v (sg * ς + τ * Complex.I)) ∧
      ∃ C, ∀ τ : ℝ, ‖∏' v, ℓ v (sg * ς + τ * Complex.I)‖ ≤ C := by
  obtain ⟨-, h1, C, h2⟩ := h
  refine tprod_continuous_and_bounded ((summable_residueCard_rpow_neg_subtype _ (σ := 2) one_lt_two).mul_left C) (fun v => ?_)
    fun v τ => (h2 v _ (by rwa [line_re hs])).2
  exact (h1 v).continuousOn.comp_continuous (by fun_prop) fun τ => by
    rw [Set.mem_ofPred_eq, line_re hs]; exact hς
theorem ev_sph {P sg} {f : LocalSectionFamilies M} (hf : GlobSec M P b0 sg f) {x : ∀ v, (M v).G}
    (hx : ∀ᶠ v in cofinite, ∃ k, x v = (M v).s k) (a : GL (Fin n) F) :
    ∀ᶠ v in cofinite, ∀ s : ℂ, b0 + 1 < sg * s.re → f v s (x v) (gv v a) = 1 := by
  filter_upwards [hf.2, hx, eventually_gv_mem_integralGL a] with v ⟨_, W, h1, _, h2⟩ ⟨k, hk⟩ ha s hs
  have := congrFun (h1.2 _ ha) 1
  rw [rightTranslate_apply₂, one_mul] at this
  rw [hk, h2 s hs, this, h1.1]
def Φr (r : Fin n → F) (v : Pf F S0) : SchwartzBruhatSpace n v.1 := ⟨fun x => integralVectorIndicator n v.1 (x - fun i => toV v.1 (r i)),
  (integralIndicator_mem_schwartzBruhat (n := n) (v := v.1)).1.comp_continuous (by fun_prop),
  (integralIndicator_mem_schwartzBruhat (n := n) (v := v.1)).2.comp_homeomorph (Homeomorph.subRight _)⟩
theorem Φr_pure (r : Fin n → F) : IsPureSchwartzTensor (Φr (S0 := S0) r) := by
  have : ∀ᶠ v : Pf F S0 in cofinite, ∀ i, ‖toV v.1 (r i)‖ ≤ 1 :=
    eventually_all.2 fun i => eventually_norm_finiteAdeleEval_le_one (toFiniteAdelesAway F S0 (r i))
  filter_upwards [this] with v hv
  funext x
  simp only [Φr, integralVectorIndicator, pi_norm_le_iff_of_nonneg zero_le_one, Pi.sub_apply]
  refine if_congr (forall_congr' fun i => ⟨fun h => ?_, fun h => norm_sub_le_of_le_local h (hv i)⟩) rfl rfl
  simpa using norm_add_le_of_le_local h (hv i)
theorem Φr_val {r : Fin n → F} {a : GL (Fin n) F} (h : lastBasisVector n F ᵥ* a.val = r) (v : Pf F S0) :
    (Φr r v).1 (eA n _ ᵥ* (gv v a).val) = 1 := by
  have : eA n _ ᵥ* (gv v a).val = fun i => toV v.1 (r i) := by
    funext i
    rw [← h, ← lastBasisVector_map (toV v.1), RingHom.map_vecMul, eVec_eq]; rfl
  rw [this]; simp [Φr, integralVectorIndicator]
theorem reps_ext {H : Type} [Group H] (N : Subgroup H) (S : Set H)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ N, a = x * b → a = b) :
    ∃ Rp : Set H, S ⊆ Rp ∧ ∀ γ, ∃! r, r ∈ Rp ∧ ∃ x ∈ N, γ = x * r := by
  obtain ⟨R, hR⟩ := exists_reps_left N
  have tr : ∀ {γ a b x y}, x ∈ N → y ∈ N → γ = x * a → γ = y * b → ∃ z ∈ N, a = z * b :=
    fun {γ a b x y} hx hy e e' => ⟨x⁻¹ * y, mul_mem (inv_mem hx) hy, by rw [mul_assoc, ← e', e]; simp⟩
  refine ⟨S ∪ {r ∈ R | ¬∃ a ∈ S, ∃ x ∈ N, r = x * a}, Set.subset_union_left, fun γ => ?_⟩
  by_cases h : ∃ a ∈ S, ∃ x ∈ N, γ = x * a
  · obtain ⟨a, ha, x, hx, e⟩ := h
    refine ⟨a, ⟨.inl ha, x, hx, e⟩, fun b ⟨hb, y, hy, e'⟩ => ?_⟩
    obtain ⟨z, hz, e''⟩ := tr hy hx e' e
    rcases hb with hb | hb
    · exact hS b hb a ha z hz e''
    · exact absurd ⟨a, ha, z, hz, e''⟩ hb.2
  · obtain ⟨r, ⟨hr, x, hx, e⟩, hu⟩ := hR γ
    refine ⟨r, ⟨.inr ⟨hr, fun ⟨a, ha, y, hy, e'⟩ =>
      h ⟨a, ha, x * y, mul_mem hx hy, by rw [e, e', mul_assoc]⟩⟩, x, hx, e⟩, fun b ⟨hb, y, hy, e'⟩ => ?_⟩
    rcases hb with hb | hb
    · exact absurd ⟨b, hb, y, hy, e'⟩ h
    · exact hu b ⟨hb.1, y, hy, e'⟩
theorem exists_unipotentRepresentatives_containing {Rep : (Fin n → F) → Set (GL (Fin n) F)} (h : IsReps Rep) (r) :
    ∃ Rp, IsRepsN Rp ∧ ∀ a ∈ Rep r, mS a ∈ Rp := by
  obtain ⟨Rp, h1, h2⟩ := reps_ext (unipotentRadicalSp (wtB n) F) (mS '' Rep r) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx e
    have : x = mS (a * b⁻¹) := by rw [siegelLevi_mul, siegelLevi_inv, e]; simp
    rw [this, siegelLevi_mem_unipotentRadical_wtB_iff, ← upperUni_iff] at hx
    obtain ⟨c, -, hc⟩ := (h r).2 a ((h r).1 a ha)
    rw [hc a ⟨ha, 1, upperUni_iff.2 (UniT.one (ι := Fin n)), by simp⟩,
      hc b ⟨hb, _, hx, by rw [← Units.val_mul]; simp⟩])
  exact ⟨Rp, h2, fun a ha => h1 ⟨a, ha, rfl⟩⟩
theorem wR_eq_wRR_toLocalProductGroup_mul (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ) (γ : Sp n F)
    (g : SAdicSymplecticGroup F S0 n) : wR wre wS γ.val g = semilocalProductFunction wre wS (toLocalProductGroup γ * g) := rfl
theorem wGl_rat (t : TestVec σ0) (Φ f s) (γ : Sp n F) (g : SAdicSymplecticGroup F S0 n) :
    globalProductFunction t M Φ f s (ιG S0 γ * (g, 1)) = wR (t.wre ψ) (t.wS ψ) γ.val g *
      ∏ᶠ v, wPhi (M v) (Φ v) (f v s) (spMap (toV v.1) γ) := by
  simp only [globalProductFunction, ιG, Prod.mk_mul_mk, mul_one, wF, spMap_spMap, finiteAdeleEval_comp_toFiniteAdelesAway, wR_eq_wRR_toLocalProductGroup_mul]
theorem finiteAbs_cpow_eq_finprod {x : F} (hx : x ≠ 0) (s : ℂ) :
    (finiteAbsAway S0 x : ℂ) ^ s = ∏ᶠ v : Pf F S0, (‖toV v.1 x‖ : ℂ) ^ s :=
  (fp_cpow (ev_norm hx) (fun _ => norm_nonneg _) s).symm
theorem globalProduct_siegelLevi_mul {P} {f : LocalSectionFamilies M} (hf : GlobSec M P b0 1 f) (t : TestVec σ0) {s : ℂ} (hs : b0 + 1 < s.re)
    {r} {a : GL (Fin n) F} (h : lastBasisVector n F ᵥ* a.val = r) (g : SAdicSymplecticGroup F S0 n) :
    globalProductFunction t M (Φr r) f s (ιG S0 (mS a) * (g, 1)) = wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a) g *
      ((finiteAbsAway S0 a.val.det : ℂ) ^ (s + 1 + n / 2) * ∏ᶠ v, f v s 1 (gv v a)) := by
  have hs' : b0 + 1 < (1 : ℤ) * s.re := by simpa using hs
  have hd := ev_norm (S0 := S0) (gl_det_isUnit a).ne_zero
  rw [wGl_rat, mM_eq_siegelLevi_val, finiteAbs_cpow_eq_finprod (gl_det_isUnit a).ne_zero, ← fp_mul
    (hd.mono fun v h => by simp [h]) ((ev_sph hf (x := fun _ => 1)
      (.of_forall fun v => ⟨1, (map_one _).symm⟩) a).mono fun v h => h s hs')]
  congr 1
  refine finprod_congr fun v => ?_
  rw [spMap_siegelLevi, section_transform_apply_eq_norm_det_cpow ((hf.1 v).1.1 s hs'), Φr_val h, det_gv_eq_toV_det]; simp
variable {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n} {φ : Datum F S0 n b0}
structure SD (pk : LocalPack ψ m σ0 ℒ φ M) (ξ : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ) where
  fA : LocalSectionFamilies M
  fB : LocalSectionFamilies M
  T' : Finset (Pf F S0)
  A : Pf F S0 → ℝ
  pos : ∀ v, 0 < A v
  gA : GlobSec M (φ.P ψ) b0 1 fA
  gB : GlobSec M (fun v => dualP (φ.P ψ v)) b0 (-1) fB
  off : ∀ v ∉ T', A v = 1
  sph : ∀ᶠ v in cofinite, ξ v ∈ φ.P ψ v ∧ IsNormalizedSphericalGL (ξ v)
  e32 : ∀ v (s : ℂ), b0 + 1 < s.re → fA v s 1 = (pk.p v s * (A v : ℂ) ^ s) • ξ v
  supp : ∀ (s : ℂ) x, b0 + 1 < -s.re → fB pk.v2 s x ≠ 0 →
      ∃ a b β, (M pk.v2).pr x = mS a * nS b * wSp n _ * nS β
  zeta : ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∀ W ∈ 𝒲 v, ∀ Φ : SchwartzBruhatSpace n v.1,
      ∃ R : ℂ → ℂ, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) R ∧
        (v ∉ T' → IsNormalizedSphericalSp W → Φ.1 = integralVectorIndicator n v.1 → R = 1) ∧
        (∀ s : ℂ, b0 + 1 < s.re → pk.ℓA v s * Zeta (M v) W Φ (fA v s) *
          iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R s) ∧
        ∀ s : ℂ, b0 + 1 < -s.re → pk.ℓB v s * Zeta (M v) W Φ (fB v s) *
          iLd ℒ (𝒲 v) (φ.fam v) (fun i => 1 / 2 - s - φ.z v i) =
          pk.c 𝒲 v * eps ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) * R s
variable {pk : LocalPack ψ m σ0 ℒ φ M} {ξ : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ}
theorem nonempty_localSectionData (hξ : ξ ∈ pk.𝔛) : Nonempty (SD pk ξ) := by
  obtain ⟨fA, fB, T', A, h1, h2, h3, h4, h5, h6, h7⟩ := pk.sec ξ hξ
  refine ⟨⟨fA, fB, T', A, h2, ⟨fun v => ⟨(h3 v).1, fun W hW => Fam.isWhittakerFunctionGL_of_mem_WM hW⟩,
    (ev_off T').mono fun v h => ⟨(h4 v h).2.1, (h4 v h).2.2.1⟩⟩, ⟨fun v => ⟨(h3 v).2, fun W hW => ?_⟩,
    (ev_off T').mono fun v h => ⟨(h4 v h).2.1, (h4 v h).2.2.2⟩⟩, fun v h => (h4 v h).1,
    (ev_off T').mono fun v h => ?_, h5, h6, h7⟩⟩
  · obtain ⟨W', hW', rfl⟩ := mem_dualWhittakerSpace.1 hW
    exact (Fam.isWhittakerFunctionGL_of_mem_WM hW').isWhittakerFunctionGL_dualWhittaker
  · obtain ⟨hA, -, ⟨W, hW, -, e⟩, -⟩ := h4 v h
    have hs : b0 + 1 < ((b0 + 2 : ℝ) : ℂ).re := by simp
    have hs' : b0 + 1 < (1 : ℤ) * ((b0 + 2 : ℝ) : ℂ).re := by simp
    have e1 := h5 v _ hs
    rw [(pk.hp v).2.2 fun h' => h (h1 h'), hA] at e1
    simp only [Pi.one_apply, Complex.ofReal_one, Complex.one_cpow, mul_one, one_smul] at e1
    have e2 := e _ hs' 1
    rw [map_one, e1] at e2
    exact ⟨e1 ▸ ((h3 v).1.1 _ hs').1 1, e2 ▸ hW⟩
def SD.At (d : SD pk ξ) : ℝ := ∏ᶠ v, d.A v
theorem SD.At_pos (d : SD pk ξ) : 0 < d.At := by
  rw [SD.At, fp_off d.T' d.off]; exact Finset.prod_pos fun v _ => d.pos v
theorem SD.fp1 (d : SD pk ξ) {s : ℂ} (hs : b0 + 1 < s.re) (a : GL (Fin n) F) :
    ∏ᶠ v, d.fA v s 1 (gv v a) = (∏ v ∈ pk.T, pk.p v s) * (d.At : ℂ) ^ s *
      whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a) := by
  have hA := (ev_off d.T').mono d.off
  have hp : ∀ v ∉ pk.T, pk.p v s = 1 := fun v h => by rw [(pk.hp v).2.2 h]; rfl
  have h1 := (ev_off pk.T).mono hp
  have h2 : ∀ᶠ v in cofinite, (d.A v : ℂ) ^ s = 1 := hA.mono fun v h => by simp [h]
  simp only [d.e32 _ s hs, Pi.smul_apply, smul_eq_mul]
  rw [fp_mul ((h1.and h2).mono fun v h => by rw [h.1, h.2, mul_one]), fp_mul h1 h2, fp_off _ hp,
    fp_cpow hA fun v => (d.pos v).le]
  · rfl
  · filter_upwards [d.sph, eventually_gv_mem_integralGL a] with v ⟨_, h⟩ ha
    simpa [h.1] using congrFun (h.2 _ ha) 1
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ} {M : Mps ψ n}
def glW (gc : GCover ψ M) (f : LocalSectionFamilies M) (s : ℂ) (x : gc.C.G) (a : GL (Fin n) F) : ℂ :=
  ∏ᶠ v, f v s (gc.x v x) (gv v a)
def WhittakerEquivariantSpace (ψ : Psi F S0) (Z : GL (Fin n) F → ℂ → Prop) : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {W | (∀ ν a, UpperUni ν.val → W (ν * a) = ψ.f (superdiagSum ν.val) * W a) ∧
    ∀ t c, Z t c → ∀ a, W (t * a) = c * W a}
  zero_mem' := by simp
  add_mem' := fun h h' => ⟨fun ν a hν => by simp only [Pi.add_apply, h.1 ν a hν, h'.1 ν a hν, mul_add],
    fun t c hz a => by simp only [Pi.add_apply, h.2 t c hz, h'.2 t c hz, mul_add]⟩
  smul_mem' := fun c _ h => ⟨fun ν a hν => by simp only [Pi.smul_apply, h.1 ν a hν, smul_eq_mul]; ring,
    fun t c hz a => by simp only [Pi.smul_apply, h.2 t c hz, smul_eq_mul]; ring⟩
theorem rInv_VZ (ψ : Psi F S0) (Z : GL (Fin n) F → ℂ → Prop) : IsRightInvariantSpace (WhittakerEquivariantSpace ψ Z) := fun g W h =>
  ⟨fun ν a hν => by simp only [rightTranslate_apply₂, mul_assoc, h.1 ν _ hν],
    fun t c hz a => by simp only [rightTranslate_apply₂, mul_assoc, h.2 t c hz]⟩
def γx (gc : GCover ψ M) (x : gc.C.G) : Sp n F := ⟨gc.C.pr x, gc.C.proj_mem₂ x⟩
theorem proj_globalCover_component (gc : GCover ψ M) (v x) : (M v).pr (gc.x v x) = spMap (toV v.1) (γx gc x) :=
  Subtype.ext (gc.projLocalComponent v x)
variable (gc : GCover ψ M) {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {sg : ℤ}
  {f : LocalSectionFamilies M} (hf : GlobSec M P b0 sg f) {s : ℂ} (hs : b0 + 1 < sg * s.re)
include hf hs
theorem eventually_localFactor_eq_one (x a) : ∀ᶠ v in cofinite, f v s (gc.x v x) (gv v a) = 1 :=
  (ev_sph hf (gc.ae x) a).mono fun _ h => h s hs
theorem whittaker_glW_upperUni_mul (x) (ν a : GL (Fin n) F) (hν : UpperUni ν.val) :
    glW gc f s x (ν * a) = ψ.toPsi.f (superdiagSum ν.val) * glW gc f s x a := by
  rw [ψ.prod, glW, glW, ← fp_mul _ (eventually_localFactor_eq_one gc hf hs x a)]
  · refine finprod_congr fun v => ?_
    rw [gv, map_mul, (hf.1 v).2 _ (((hf.1 v).1.1 s hs).1 _) _ ((upperUni_iff.1 hν).map _), superdiagSum_eq,
      ← superdiagonalSum_map₂]; rfl
  · exact eventually_cofinite.2 (ψ.finite_mulSupport_localCharacter (toFiniteAdelesAway F S0 (superdiagSum ν.val)))
theorem globalWhittaker_parabolic_mul (a : GL (Fin n) F) (b x) (hb : b.IsSymm) (a') :
    glW gc f s (gc.C.mt a * gc.C.nt b * x) a' = (gc.C.γψ a.val.det *
      (finiteAbsAway S0 a.val.det : ℂ) ^ (sg * s + (n + 1) / 2)) * glW gc f s x (a' * a) := by
  have d0 := (gl_det_isUnit a).ne_zero
  obtain ⟨h1, h2⟩ := gc.γψ_eq _ d0
  have h3 : ∀ᶠ v : Pf F S0 in cofinite, (‖toV v.1 a.val.det‖ : ℂ) ^ (sg * s + (n + 1) / 2) = 1 :=
    (ev_norm d0).mono fun v h => by simp [h]
  rw [h2, finiteAbs_cpow_eq_finprod d0, ← fp_mul h1 h3, glW, glW, ← fp_mul
    ((h1.and h3).mono fun v h => by rw [h.1, h.2, mul_one]) (eventually_localFactor_eq_one gc hf hs x _)]
  refine finprod_congr fun v => ?_
  obtain ⟨b', -, e⟩ := gc.localComponent_unipotentLift v b hb
  rw [map_mul, map_mul, gc.localComponent_leviLift, e, ((hf.1 v).1.1 s hs).2.2.1, ← det_gv_eq_toV_det]
  simp only [Pi.smul_apply, smul_eq_mul, rightTranslate_apply₂, map_mul]
theorem globalWhittaker_genuine (z x) (hz : gc.C.pr z = 1) (a) : glW gc f s (z * x) a = gc.C.ε z * glW gc f s x a := by
  obtain ⟨h1, h2⟩ := gc.ε_eq z hz
  rw [h2, glW, glW, ← fp_mul (h1.mono fun v h => by rw [if_pos h]) (eventually_localFactor_eq_one gc hf hs x _)]
  refine finprod_congr fun v => ?_
  rw [map_mul]
  split_ifs with h
  · rw [h, one_mul, one_mul]
  · have : (M v).pr (gc.x v z) = 1 := Subtype.ext (by rw [gc.projLocalComponent, hz]; simp)
    rw [(((M v).ker _).1 this).resolve_left h, ((hf.1 v).1.1 s hs).2.1]; simp
theorem globalWhittaker_central {ω : Pf F S0 → ℂ} (h1 : ∀ᶠ v in cofinite, ω v = 1) {t : GL (Fin n) F}
    (h : ∀ v, ∀ W ∈ P v, ∀ a, W (gv v t * a) = ω v * W a) (x a) :
    glW gc f s x (t * a) = (∏ᶠ v, ω v) * glW gc f s x a := by
  rw [glW, glW, ← fp_mul h1 (eventually_localFactor_eq_one gc hf hs x _)]
  exact finprod_congr fun v => by rw [gv, map_mul, h v _ (((hf.1 v).1.1 s hs).1 _)]
theorem wGl_x (t : TestVec σ0) (Φ : gc.ω.𝒮) (x) (g : SAdicSymplecticGroup F S0 n) :
    globalProductFunction t M (gc.Φ Φ) f s (ιG S0 (γx gc x) * (g, 1)) = wR (t.wre ψ) (t.wS ψ) (gc.C.pr x) g *
      (gc.ω.ev (gc.ω.act x Φ) (lastBasisVector n F) * glW gc f s x 1) := by
  have e : ∀ v : Pf F S0, (fun i => toV v.1 (lastBasisVector n F i)) = eA n _ := fun v => lastBasisVector_map _
  rw [wGl_rat, gc.ev_act, glW, ← fp_mul _ (eventually_localFactor_eq_one gc hf hs x _)]
  · congr 1
    refine finprod_congr fun v => ?_
    rw [← proj_globalCover_component, weilWhittakerProduct_proj _ _ ((hf.1 v).1.1 s hs).2.1, e, gv, map_one]
  · filter_upwards [gc.pure Φ, gc.ae x, hf.2] with v h1 ⟨k, hk⟩ ⟨h2, _⟩
    rw [hk, ((M v).good h2).2.2.2 k _ h1, h1, e, integralVectorIndicator, if_pos]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by unfold eA; split_ifs <;> simp
omit hs in
theorem continuous_globalWhittaker (hsg : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς) (x a) :
    Continuous fun τ : ℝ => glW gc f (sg * ς + τ * Complex.I) x a := by
  refine fp_cont ((ev_sph hf (gc.ae x) a).mono fun v h τ => h _ (by rwa [line_re hsg])) fun v => ?_
  exact ((hf.1 v).1.2.1 _ _).continuousOn.comp_continuous (by fun_prop) fun τ => by
    rw [Set.mem_ofPred_eq, line_re hsg]; exact hς
omit hs in
def mkSec (hsg : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς) (ℓ : ℝ → ℂ) (hℓ : Continuous ℓ)
    (Z : GL (Fin n) F → ℂ → Prop) (hZ : ∀ t c, Z t c → ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x a,
      glW gc f s x (t * a) = c * glW gc f s x a) : Sec ψ.toPsi gc.C sg ς where
  V := WhittakerEquivariantSpace ψ.toPsi Z
  addCommGroup₂ := inferInstance
  mod := inferInstance
  rep := (rInv_VZ ψ.toPsi Z).rep
  Λ := LinearMap.proj 1 ∘ₗ Submodule.subtype _
  whittakerEquivariant ν ξ hν := by
    have := ξ.2.1 ν 1 hν
    rw [mul_one] at this
    exact (congrArg ξ.1 (one_mul ν)).trans this
  f τ x := ℓ τ • (⟨glW gc f (sg * ς + τ * Complex.I) x, whittaker_glW_upperUni_mul gc hf (by rwa [line_re hsg]) x,
    fun t c h => hZ t c h _ (by rwa [line_re hsg]) x⟩ : WhittakerEquivariantSpace ψ.toPsi Z)
  law τ a b x hb := Subtype.ext <| funext fun a' => by
    change ℓ τ * glW gc f _ _ _ = _ * (ℓ τ * glW gc f _ _ (a' * a))
    rw [globalWhittaker_parabolic_mul gc hf (by rwa [line_re hsg]) a b x hb]; ring
  gen τ z x hz := Subtype.ext <| funext fun a' => by
    change ℓ τ * glW gc f _ _ _ = _ * (ℓ τ * glW gc f _ _ _)
    rw [globalWhittaker_genuine gc hf (by rwa [line_re hsg]) z x hz]; ring
  cont x a := hℓ.mul (continuous_globalWhittaker gc hf hsg hς x (1 * a))
omit hs
variable (hsg : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς) (ℓ : ℝ → ℂ) (hℓ : Continuous ℓ)
    (Z : GL (Fin n) F → ℂ → Prop) (hZ : ∀ t c, Z t c → ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x a,
      glW gc f s x (t * a) = c * glW gc f s x a)
theorem mkSec_W (x τ a) : (mkSec gc hf hsg hς ℓ hℓ Z hZ).W x τ a =
    ℓ τ * glW gc f (sg * ς + τ * Complex.I) x a := by
  change ℓ τ * glW gc f _ _ (1 * a) = _
  rw [one_mul]
theorem mkSec_cen {t : GL (Fin n) F} {c : ℂ} (h : Z t c) (hc : ∀ a, t * a = a * t) (ξ) :
    (mkSec gc hf hsg hς ℓ hℓ Z hZ).rep t ξ = c • ξ := Subtype.ext <| funext fun a =>
  (congrArg ξ.1 (hc a).symm).trans (ξ.2.2 t c h a)
theorem mkSec_ne {τ x} (h : (mkSec gc hf hsg hς ℓ hℓ Z hZ).f τ x ≠ 0) (v) :
    f v (sg * ς + τ * Complex.I) (gc.x v x) ≠ 0 := fun e => h <| Subtype.ext <| funext fun a => by
  change ℓ τ * glW gc f _ _ _ = 0
  rw [glW, finprod_eq_zero _ v (by rw [e]; rfl) (hfs (eventually_localFactor_eq_one gc hf (by rwa [line_re hsg]) x a)), mul_zero]
theorem section_eq_globalProductFunction (t : TestVec σ0) (Φ : gc.ω.𝒮) {T : ℕ} {g g' : SAdicSymplecticGroup F S0 n}
    (h1 : ∀ w, (g'.1 w).val = scalarLeviMatrix n ℝ T * (g.1 w).val) (h2 : ∀ v, (g'.2 v).val = scalarLeviMatrix n _ T * (g.2 v).val)
    (τ x) : whittakerSectionProduct gc.ω (mkSec gc hf hsg hς ℓ hℓ Z hZ) (t.wre ψ) (t.wS ψ) Φ T g τ x =
      ℓ τ * globalProductFunction t M (gc.Φ Φ) f (sg * ς + τ * Complex.I) (ιG S0 (γx gc x) * (g', 1)) := by
  rw [wGl_x gc hf (by rwa [line_re hsg]), whittakerSectionProduct, wR]
  simp only [h1, h2, Matrix.mul_assoc]
  change _ * (_ * (ℓ τ * glW gc f _ _ _)) = _
  ring
omit hf in
theorem exists_scaled_semilocal_element {T : ℕ} (hT : IsPrimeToPlaces S0 T) (g : SAdicSymplecticGroup F S0 n) : ∃ g' : SAdicSymplecticGroup F S0 n,
    (∀ w, (g'.1 w).val = scalarLeviMatrix n ℝ T * (g.1 w).val) ∧ ∀ v, (g'.2 v).val = scalarLeviMatrix n _ T * (g.2 v).val := by
  have : ∀ (R : Type) [Field R] (f : F →+* R),
      (spMap f (mS (dg fun _ : Fin n => Units.mk0 _ (goodT_ne hT)))).val = scalarLeviMatrix n R T := fun R _ f => by
    rw [spMap_val, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, scalarLeviMatrix]
    ext (i | i) (j | j) <;> simp [diagonal, one_apply, apply_ite f, eq_comm]
  exact ⟨toLocalProductGroup (mS (dg fun _ => Units.mk0 _ (goodT_ne hT))) * g, fun w => by rw [← this ℝ (re w)]; rfl,
    fun v => by rw [← this _ (toV v.1)]; rfl⟩
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n}
  {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {sg : ℤ} {f : LocalSectionFamilies M}
theorem loc_const (hn : 1 ≤ n) (hf : GlobSec M P b0 sg f) {ς : ℝ} (hς : b0 + 1 < ς) (v : Pf F S0) :
    ∃ (C' : ℝ) (c : ℤ), (OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v) → C' = 1 ∧ c = 0) ∧
    ∀ s : ℂ, sg * s.re = ς → ∀ x, (M v).pr x ∈ Kv n v.1 → ∀ (g k : GL (Fin n) (Fv F v.1)) ν
      (t : Fin n → Fv F v.1), UpperUni ν → k ∈ IntegralGLSubgroup v.1 (Fin n) → g.val = ν * diagonal t * k.val →
      (f v s x g ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → ‖t i / t j‖ ≤ qv v.1 ^ c) ∧
      ‖f v s x g‖ ≤ C' * ∏ i, max ‖t i‖ ‖t i‖⁻¹ ^ (b0 + n ^ 2) := by
  have wh : ∀ s : ℂ, sg * s.re = ς → ∀ x, IsWhittakerFunctionGL (ψ.loc v) (f v s x) := fun s hs x =>
    (hf.1 v).2 _ (((hf.1 v).1.1 s (hs ▸ hς)).1 x)
  by_cases h : OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)
  · exact ⟨1, 0, fun _ => ⟨rfl, rfl⟩, fun s hs x hx g k ν t hν hk e => support_and_norm_le_of_wBd
      (wBd_of_sphSec h.2 h.1 (hs ▸ hς) ((hf.1 v).1.1 s (hs ▸ hς)).2.1 x hx) (wh s hs x) (slack_good _ hn) hν hk e⟩
  · obtain ⟨C, c, D, h1⟩ := (hf.1 v).1.2.2.2 ς hς
    obtain ⟨C', h2⟩ := slack_bad v.1 hn C D
    exact ⟨C', c, fun h' => absurd h' h, fun s hs x hx g k ν t hν hk e =>
      support_and_norm_le_of_wBd (h1 s hs x hx) (wh s hs x) h2 hν hk e⟩
theorem upper_map {R R' : Type} [Field R] [Field R'] (φ : R →+* R') {ν : Matrix (Fin n) (Fin n) R}
    (h : UpperUni ν) : UpperUni (ν.map φ) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩
theorem iwasawa_decomposition_map (v : Pf F S0) {g k : GL (Fin n) F} {ν} {t : Fin n → F}
    (hk : ∀ i j, finitePlaceNormalisedAbs v.1 (k.val i j) ≤ 1 ∧ finitePlaceNormalisedAbs v.1 ((k⁻¹).val i j) ≤ 1)
    (e : g.val = ν * diagonal t * k.val) : gv v k ∈ IntegralGLSubgroup v.1 (Fin n) ∧
      (gv v g).val = ν.map (toV v.1) * diagonal (fun i => toV v.1 (t i)) * (gv v k).val := by
  refine ⟨mem_integralGLSubgroup.2 ⟨fun i j => (hk i j).1, fun i j => (hk i j).2⟩, ?_⟩
  change g.val.map _ = _ * k.val.map _
  rw [e, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]
theorem glW_W1 (hn : 1 ≤ n) (gc : GCover ψ M) (hf : GlobSec M P b0 sg f) (hsg : sg = 1 ∨ sg = -1) {ς : ℝ}
    (hς : b0 + 1 < ς) {ℓ : ℝ → ℂ} {B : ℝ} (hB : ∀ τ, ‖ℓ τ‖ ≤ B) (𝓕 : Frames F S0 n)
    (lift : 𝓕.Lag → gc.C.G) (hl : ∀ L, gc.C.pr (lift L) = 𝓕.g L) :
    W1 𝓕 (fun L τ a => ℓ τ * glW gc f (sg * ς + τ * Complex.I) (lift L) a) (b0 + n ^ 2) := by
  classical
  choose C' c h1 h2 using loc_const hn hf hς
  have ev1 := hf.2.mono h1
  have := 𝓕.fin
  let E : 𝓕.ι → Pf F S0 → ℝ := fun i v => ‖(gv v (𝓕.cls i v.1)).val.det‖ ^ (ς + (n + 1) / 2) * C' v
  have evc : ∀ i, ∀ᶠ v : Pf F S0 in cofinite, 𝓕.cls i v.1 = 1 := fun i =>
    Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite.2 (𝓕.cls_fin i))
  have evE : ∀ i, ∀ᶠ v in cofinite, E i v = 1 := fun i => by
    filter_upwards [ev1, evc i] with v h h'
    simp [E, h.1, h']
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |∏ᶠ v, E i v|).bddAbove
  refine ⟨fun v => if h : v ∈ S0 then 1 else qv v ^ c ⟨v, h⟩, B * C, ?_, fun L τ a t H => ?_⟩
  · refine ((eventually_cofinite.1 ev1).image Subtype.val).subset fun v hv => ?_
    by_cases h : v ∈ S0
    · simp [h] at hv
    · exact ⟨⟨v, h⟩, fun h' => hv (by simp [h, h'.2]), rfl⟩
  have hs := line_re hsg ς τ
  set s := (sg : ℂ) * ς + τ * Complex.I
  have hs' : b0 + 1 < sg * s.re := hs ▸ hς
  have key : ∀ v : Pf F S0, (f v s (gc.x v (lift L)) (gv v a) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 →
      finitePlaceNormalisedAbs v.1 (t v.1 i / t v.1 j) ≤ qv v.1 ^ c v) ∧ ‖f v s (gc.x v (lift L)) (gv v a)‖ ≤
      E (𝓕.cl L) v * ∏ i, max (finitePlaceNormalisedAbs v.1 (t v.1 i)) (finitePlaceNormalisedAbs v.1 (t v.1 i))⁻¹ ^ (b0 + n ^ 2) := fun v => by
    obtain ⟨b, k, hb, hk, e⟩ := 𝓕.frame L v.1
    obtain ⟨ν, k', hν, hk', e'⟩ := H v.1 v.2
    obtain ⟨m1, m2⟩ := iwasawa_decomposition_map v hk' e'
    have e1 : (M v).pr (gc.x v (lift L)) = nS (symMap (toV v.1) ⟨b, hb⟩) *
        mS (gv v (𝓕.cls (𝓕.cl L) v.1)) * ⟨_, hk.1⟩ := Subtype.ext <| by
      rw [gc.projLocalComponent, hl, e, ← spMap_siegelUnipotent, ← spMap_siegelLevi, Matrix.map_mul, Matrix.map_mul]; rfl
    have e2 := sec_frame ((hf.1 v).1.1 s hs') e1 (gv v a)
    obtain ⟨k1, k2⟩ := h2 v s hs ((M v).lift ⟨_, hk.1⟩) (by rw [Mp.proj_lift₂]; exact inLocalMaxCompactSp_iff.1 hk) _ _ _ _
      (upper_map _ hν) m1 m2
    rw [gv, map_mul] at k1 k2
    have e3 : ((sg : ℂ) * s).re = ς := by rw [← hs]; simp
    rw [e3] at e2
    refine ⟨fun h i j hij => ?_, ?_⟩
    · rw [finitePlaceNormalisedAbs, map_div₀]
      exact k1 (fun h' => h (norm_eq_zero.1 (by rw [e2, h']; simp))) i j hij
    · rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have evf := eventually_localFactor_eq_one gc hf hs' (lift L) a
  refine ⟨fun h v hv i j hij => ?_, ?_⟩
  · beta_reduce at h ⊢
    rw [dif_neg hv]
    exact (key ⟨v, hv⟩).1 (fun h' => h (by
      exact mul_eq_zero_of_right _ (finprod_eq_zero _ ⟨v, hv⟩ h' (hfs evf)))) i j hij
  have evt : ∀ᶠ v : Pf F S0 in cofinite,
      ∏ i, max (finitePlaceNormalisedAbs v.1 (t v.1 i)) (finitePlaceNormalisedAbs v.1 (t v.1 i))⁻¹ ^ (b0 + n ^ 2) = 1 := by
    filter_upwards [evc (𝓕.cl L), eventually_gv_mem_integralGL a] with v h ha
    obtain ⟨ν, k', hν, hk', e'⟩ := H v.1 v.2
    rw [h, mul_one] at e'
    obtain ⟨m1, m2⟩ := iwasawa_decomposition_map v hk' e'
    obtain ⟨u, μ, k, hu, hk, e, ht⟩ := exists_iwasawa_decomposition₆ (upper_map _ hν) m1 m2
    have : μ = 0 := iwasawa_unique hu UniT.one hk ha (by rw [← e, tμ_zero]; simp)
    simp [finitePlaceNormalisedAbs, ht, this]
  rw [norm_mul, glW, fp_norm evf, mul_assoc]
  refine mul_le_mul (hB τ) ?_ (finprod_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans (hB τ))
  refine (finprod_le_finprod₀ (hfs (evf.mono fun v h => by simp [h])) (fun _ => norm_nonneg _)
    (hfs (((evE (𝓕.cl L)).and evt).mono fun v h => by rw [h.1, h.2, mul_one])) fun v => (key v).2).trans ?_
  rw [fp_mul (evE _) evt]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC ⟨_, rfl⟩)) (finprod_nonneg fun v =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {pk : LocalPack ψ m σ0 ℒ φ M} {ξ : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ}
def hA (pk : LocalPack ψ m σ0 ℒ φ M) (ς u τ : ℝ) : ℂ := Complex.exp ((ς + τ * Complex.I) ^ 2) *
  (u : ℂ) ^ (ς + τ * Complex.I : ℂ) * ∏' v, pk.ℓA v (ς + τ * Complex.I)
theorem integrable_hA {ς u : ℝ} (hς : b0 + 1 < ς) (hu : 0 < u) : Integrable (hA pk ς u) := by
  obtain ⟨h1, C, h2⟩ := continuous_and_bounded_tprod_on_line pk.hA (.inl rfl) hς
  simp only [Int.cast_one, one_mul] at h1 h2
  exact weight_int ς u hu h1 (C := C) (m := 0) (by simpa using h2)
theorem SD.wInt_siegelLevi (d : SD pk ξ) (t : TestVec σ0) {ς u : ℝ} (hς : b0 + 1 < ς) (hu : 0 < u)
    {r} {a : GL (Fin n) F} (h : lastBasisVector n F ᵥ* a.val = r) (g : SAdicSymplecticGroup F S0 n) :
    wInt t M (Φr r) d.fA 1 ς (hA pk ς u) (ιG S0 (mS a) * (g, 1)) = wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a) g *
      (finiteAbsAway S0 a.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * d.At * finiteAbsAway S0 a.val.det) *
      whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a) := by
  have hs : ∀ τ : ℝ, b0 + 1 < (ς + τ * Complex.I : ℂ).re := fun τ => by simpa using hς
  have hd := finiteAbs_pos (S0 := S0) (gl_det_isUnit a).ne_zero
  have hA' := d.At_pos
  simp only [wInt, Int.cast_one, one_mul, globalProduct_siegelLevi_mul d.gA t (hs _) h, d.fp1 (hs _), LocalPack.k]
  rw [mul_left_comm _ (2 * Real.pi : ℂ)⁻¹, mul_assoc (2 * Real.pi : ℂ)⁻¹]
  congr 1
  rw [← integral_const_mul, ← integral_mul_const]
  congr 1
  funext τ
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hd.le, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hu.le hA'.le, Complex.ofReal_cpow hd.le, add_assoc,
    Complex.cpow_add _ (1 + n / 2) (by exact_mod_cast hd.ne'), hA]
  push_cast; ring
theorem tConv : ConvergenceObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb _ h35 hκ t ς hς Rep hRep ξ hξ r u hu
  obtain ⟨d⟩ := nonempty_localSectionData hξ
  obtain ⟨Rp, hRp, hsub⟩ := exists_unipotentRepresentatives_containing hRep r
  have hς' : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hu' := div_pos hu d.At_pos
  have h := ((h35 hκ t _ 1 d.fA (Φr r) ς Rp (.inl rfl) hς d.gA (Φr_pure r) hRp).2 _
    (integrable_hA (pk := pk) hς' hu')).1
  refine LocallyUniformTails.lu ((LocallyUniformlySummable.lt h).comp (fun a : Rep r => ⟨mS a.1, hsub _ a.2⟩) (fun a b e => Subtype.ext
    (siegelLevi_injective (congrArg Subtype.val e))) (fun g => (g, 1)) (by fun_prop) fun a g => ?_)
    fun _ _ => norm_nonneg _
  rw [d.wInt_siegelLevi t hς' hu' ((hRep r).1 _ a.2), div_mul_cancel₀ _ d.At_pos.ne']
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ} {M : Mps ψ n}
theorem wequiv {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
    (h : ∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ g, semilocalProductFunction wre wS (x.1 * g) = ψ.N (x.1, 1) * semilocalProductFunction wre wS g) :
    IsWhittakerEquivariant ψ.toPsi wre wS := by
  intro ν b x hν hb
  have hu := upperUni_iff.1 hν
  have hγ : mS ν * nS ⟨b, hb⟩ ∈ unipotentRadicalSp (wtB n) F := mem_borelRadical_iff_levi_mul_unipotent.2 ⟨ν, _, hu, rfl⟩
  have h1 := h _ (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 hγ) x
  have e : wR wre wS 1 x = semilocalProductFunction wre wS x := by
    simp [wR, semilocalProductFunction]
  have ea : genericCharacterArg 2⁻¹ (mS ν * nS ⟨b, hb⟩) = superdiagSum ν.val + qf b (lastBasisVector n F) := by
    rw [genericCharacterArg_siegelLevi_mul_siegelUnipotent _ hu, superdiagSum_eq, qf, eVec_eq, div_eq_mul_inv]
  refine (wR_eq_wRR_toLocalProductGroup_mul wre wS (mS ν * nS ⟨b, hb⟩) x).trans (h1.trans ?_)
  rw [e, ← ea]
  congr 1
  simp only [GlobalAddCharacter.N, ιG, toLocalProductGroup, genericCharacterArg_spMap_half, spMap_one, genericCharacterArg_one, AddChar.map_zero_eq_one,
    Circle.coe_one, finprod_one, mul_one, Psi.R, GlobalAddCharacter.re, ← Complex.exp_sum, Complex.ofReal_sum,
    Finset.mul_sum]
theorem exists_unipotent_coset_representatives_cover (gc : GCover ψ M) {Rp : Set (Sp n F)} (h : IsRepsN Rp) : ∃ (RG : Set gc.C.G)
    (e : RG ≃ Rp), (∀ x, (e x).1 = γx gc x.1) ∧
      ∀ x : gc.C.G, ∃! r, r ∈ RG ∧ ∃ ν, MemMaximalUnipotent ν ∧ gc.C.pr x = ν * gc.C.pr r := by
  choose σ hσ using fun γ : Sp n F => gc.surj γ.1 γ.2
  have h1 : ∀ γ, γx gc (σ γ) = γ := fun γ => Subtype.ext (hσ γ)
  have inj : Function.Injective σ := fun a b e => by rw [← h1 a, e, h1]
  refine ⟨σ '' Rp, (Equiv.Set.image σ Rp inj).symm, ?_, fun x => ?_⟩
  · rintro ⟨_, γ, hγ, rfl⟩
    exact (congrArg Subtype.val (Equiv.Set.image_symm_apply σ Rp inj γ ⟨γ, hγ, rfl⟩)).trans (h1 γ).symm
  · obtain ⟨r, ⟨hr, y, hy, e⟩, hu⟩ := h (γx gc x)
    refine ⟨σ r, ⟨⟨r, hr, rfl⟩, y.1, inMaximalUnipotent_iff_mem_borelRadical.2 hy, by rw [hσ]; exact congrArg Subtype.val e⟩, ?_⟩
    rintro _ ⟨⟨r', hr', rfl⟩, ν, hν, e'⟩
    obtain ⟨y', hy', rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hν
    rw [hσ] at e'
    rw [hu r' ⟨hr', y', hy', Subtype.ext e'⟩]
variable (gc : GCover ψ M) {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {sg : ℤ}
  {f : LocalSectionFamilies M} (hf : GlobSec M P b0 sg f) (hsg : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς)
  (ℓ : ℝ → ℂ) (hℓ : Continuous ℓ) (Z : GL (Fin n) F → ℂ → Prop)
  (hZ : ∀ t c, Z t c → ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x a, glW gc f s x (t * a) = c * glW gc f s x a)
theorem mkSec_abs {m : SymplecticMeasureData F S0 n} (h35 : PoincareSeriesUniformBound ψ σ0 m M b0) (hκ : (n : ℝ) < κ) (hς' : b0 + n + 1 < ς)
    (t : TestVec σ0) {B : ℝ} (hB : ∀ τ, ‖ℓ τ‖ ≤ B) {Rp : Set (Sp n F)} (h : IsRepsN Rp) {RG : Set gc.C.G}
    (e : RG ≃ Rp) (he : ∀ x, (e x).1 = γx gc x.1) (Φ) (T g) (hT : IsPrimeToPlaces S0 T) :
    ∃ K : ℝ, ∀ τ (s : Finset RG), ∑ x ∈ s,
      ‖whittakerSectionProduct gc.ω (mkSec gc hf hsg hς ℓ hℓ Z hZ) (t.wre ψ) (t.wS ψ) Φ T g τ x‖ ≤ K := by
  obtain ⟨g', h1, h2⟩ := exists_scaled_semilocal_element hT g
  obtain ⟨U, hU, K, hK⟩ := (h35 hκ t P sg f (gc.Φ Φ) ς Rp hsg hς' hf (gc.pure Φ) h).1 (g', 1)
  refine ⟨B * K, fun τ s => ?_⟩
  have := hK τ _ (mem_of_mem_nhds hU) (s.map e.toEmbedding)
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, he] at this
  simp only [section_eq_globalProductFunction gc hf hsg hς ℓ hℓ Z hZ t Φ h1 h2, norm_mul, ← Finset.mul_sum]
  exact mul_le_mul (hB τ) this (Finset.sum_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hB τ))
theorem mkSec_poincareSeries (t : TestVec σ0) {Rp : Set (Sp n F)} {RG : Set gc.C.G}
    (e : RG ≃ Rp) (he : ∀ x, (e x).1 = γx gc x.1) (γ : ℝ → ℂ) (Φ) {T : ℕ} {g g' : SAdicSymplecticGroup F S0 n}
    (h1 : ∀ w, (g'.1 w).val = scalarLeviMatrix n ℝ T * (g.1 w).val) (h2 : ∀ v, (g'.2 v).val = scalarLeviMatrix n _ T * (g.2 v).val)
    (u : ℝ) : poincare gc.ω (mkSec gc hf hsg hς ℓ hℓ Z hZ) (t.wre ψ) (t.wS ψ) RG γ Φ T g u =
      poincareSeries Rp (wInt t M (gc.Φ Φ) f sg ς fun τ => Complex.exp ((sg * ς + τ * Complex.I) ^ 2) *
        ((u * (absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (sg * ς + τ * Complex.I : ℂ) * γ τ * ℓ τ) (g', 1) := by
  rw [poincareSeries, ← e.tsum_eq, poincare]
  simp only [section_eq_globalProductFunction gc hf hsg hς ℓ hℓ Z hZ t Φ h1 h2, he, wInt, mul_assoc]
end SymplecticTransfer.HeightsAndSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {pk : LocalPack ψ m σ0 ℒ φ M} {ξ : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ}
theorem auxMatrixMap_one (R : Type) [Field R] : scalarLeviMatrix n R 1 = 1 := by simp [scalarLeviMatrix]
theorem SD.coeff (d : SD pk ξ) (gc : GCover ψ M) (h35 : PoincareSeriesUniformBound ψ σ0 m M b0) (hκ : (n : ℝ) < κ) {ς : ℝ}
    (hς : b0 + n + 1 < ς) (t : TestVec σ0) {Rep : (Fin n → F) → Set (GL (Fin n) F)} (hRep : IsReps Rep)
    {W : ℝ → GL (Fin n) F → ℂ} (hW : ∀ (τ : ℝ) a, W τ a = (∏' v, pk.ℓA v (ς + τ * Complex.I)) *
      glW gc d.fA (ς + τ * Complex.I) 1 a) (r g) {u : ℝ} (hu : 0 < u) :
    representativeCoefficient Rep (t.wre ψ) (t.wS ψ) 1 W 1 1 ς 1 r g u = leviWhittakerSum Rep (t.wre ψ) (t.wS ψ) (pk.k ς)
      (fun a => whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) r 1 g (u * d.At) := by
  have hς' : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hs : ∀ τ : ℝ, b0 + 1 < (ς + τ * Complex.I : ℂ).re := fun τ => by simpa using hς'
  obtain ⟨Rp, hRp, hsub⟩ := exists_unipotentRepresentatives_containing hRep r
  obtain ⟨U, hU, K, hK⟩ := (h35 hκ t _ 1 d.fA (Φr r) ς Rp (.inl rfl) hς d.gA (Φr_pure r) hRp).1 (g, 1)
  have e : ∀ a : GL (Fin n) F, siegelLeviBlockMatrix a * siegelLeviBlockMatrix 1 = siegelLeviBlockMatrix a := fun a => by rw [mM_eq_siegelLevi_val, mM_eq_siegelLevi_val, siegelLevi_one₂]; simp
  have e1 : ∀ (τ : ℝ) (a : Rep r), globalProductFunction t M (Φr r) d.fA (ς + τ * Complex.I) (ιG S0 (mS a.1) * (g, 1)) =
      wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g * ((finiteAbsAway S0 a.1.val.det : ℂ) ^ (ς + τ * Complex.I + 1 + n / 2 : ℂ) *
        glW gc d.fA (ς + τ * Complex.I) 1 a.1) := fun τ a => by
    rw [globalProduct_siegelLevi_mul d.gA t (hs τ) ((hRep r).1 _ a.2), glW]; simp only [map_one]
  have e2 := exch (X := Rep r) (fun τ a => globalProductFunction t M (Φr r) d.fA (ς + τ * Complex.I) (ιG S0 (mS a.1) * (g, 1)))
    (fun a => by
      simp only [e1]
      refine continuous_const.mul (.mul (Continuous.const_cpow (by fun_prop) (.inl ?_)) ?_)
      · exact_mod_cast (finiteAbs_pos (gl_det_isUnit a.1).ne_zero).ne'
      · simpa using continuous_globalWhittaker gc d.gA (.inl rfl) hς' 1 a.1) (K := K)
    (fun τ s => by
      have := hK τ _ (mem_of_mem_nhds hU) (s.map ⟨fun a : Rep r => ⟨mS a.1, hsub _ a.2⟩,
        fun a b e => Subtype.ext (siegelLevi_injective (congrArg Subtype.val e))⟩)
      simp only [Finset.sum_map, Int.cast_one, one_mul] at this
      exact this)
    (integrable_hA (pk := pk) hς' hu) (2 * Real.pi : ℂ)⁻¹
  have e3 := fun a : Rep r => d.wInt_siegelLevi t hς' hu ((hRep r).1 _ a.2) g
  simp only [wInt, Int.cast_one, one_mul] at e3
  simp only [leviWhittakerSum, e, ← e3, e2, representativeCoefficient]
  congr 2
  funext τ
  have a1 : absR S0 ((1 : ℕ) : F) = 1 := by simp [absR, finitePlaceNormalisedAbs]
  simp only [hA, Int.cast_one, one_mul, a1, one_pow, inv_one, mul_one, Pi.one_apply, mul_assoc]
  congr 2
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [e1, term, hW, wR, auxMatrixMap_one, Matrix.mul_one, Int.cast_one, one_mul]
  ring
theorem tData : GlobalDataObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb hG h34 h35 h36 ⟨⟨gc⟩, hc⟩ hκ hL hN t ς hς Rep hRep 𝓕 ξ hξ
  classical
  obtain ⟨d⟩ := nonempty_localSectionData hξ
  have hς' : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  obtain ⟨w1, w2, -, -, w3⟩ := h34 hκ t
  obtain ⟨cA, BA, bA⟩ := continuous_and_bounded_tprod_on_line pk.hA (.inl rfl) hς'
  obtain ⟨cB, BB, bB⟩ := continuous_and_bounded_tprod_on_line pk.hB (.inr rfl) hς'
  choose ω hω using cen_glob I.schur ψ φ (d.sph.mono fun v h => ⟨_, h⟩)
  let Z : GL (Fin n) F → ℂ → Prop := fun t c => ∃ T, IsPrimeToPlaces S0 T ∧ t.val = (T : F) • 1 ∧ c = ∏ᶠ v, ω T v
  have hZ : ∀ t c, Z t c → ∀ s : ℂ, b0 + 1 < (1 : ℤ) * s.re → ∀ x a,
      glW gc d.fA s x (t * a) = c * glW gc d.fA s x a := by
    rintro t c ⟨T, hT, ht, rfl⟩ s hs x a
    refine globalWhittaker_central gc d.gA hs (hω T hT).1 (fun v W hW => (hω T hT).2.2 v W hW _ ?_) x a
    change t.val.map _ = _
    rw [ht]; ext i j; simp [one_apply, apply_ite (toV v.1)]
  choose σ hσ using fun L => gc.surj _ (𝓕.mem L)
  let lift : 𝓕.Lag → gc.C.G := fun L => if L = 𝓕.X then 1 else σ L
  have hl : ∀ L, gc.C.pr (lift L) = 𝓕.g L := fun L => by
    by_cases h : L = 𝓕.X
    · simp only [lift, h, if_true, gc.projMapOne, 𝓕.gX]
    · simp only [lift, h, if_false, hσ]
  obtain ⟨c0, A0, -, hA0, eR⟩ := φ.realEpsilonEqExponential
  have hγ := hG φ.LR φ.LRd c0 A0 ς (b0 + 1) hA0 hς'.le φ.reg.2.1 φ.reg.2.2 fun j => (φ.reg.1.2 j).1
  rw [← funext eR] at hγ
  obtain ⟨Rp, hRp⟩ := exists_isRepsN (F := F) (n := n)
  obtain ⟨RG, e, he, hRG⟩ := exists_unipotent_coset_representatives_cover gc hRp
  let sA := mkSec gc d.gA (.inl rfl) hς' _ cA Z hZ
  let sB := mkSec gc d.gB (.inr rfl) hς' _ cB (fun _ _ => False) fun _ _ h => h.elim
  have WA : ∀ x, sA.W x = _ := fun x => funext₂ (mkSec_W gc d.gA _ _ _ _ _ _ x)
  have WB : ∀ x, sB.W x = _ := fun x => funext₂ (mkSec_W gc d.gB _ _ _ _ _ _ x)
  refine ⟨{ ψ := ψ.toPsi, ψ_cond := hc, Rep := Rep, hRep := hRep, wre := t.wre ψ, wS := t.wS ψ
            wN := wequiv w3, C := gc.C, sA := sA, sB := sB, lift := lift, projLiftEqFrame := hl
            γ := fun τ => LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2)
            w1A := ?_, w1B := ?_, cellRealTorusDecay := w1, w2fin := w2, γ_cont := hγ.1, γ_growth := hγ.2
            ωf := fun T => ∏ᶠ v, ω T v, ωf_bd := fun T hT => (hω T hT).2.1
            cen := fun T hT t ht => mkSec_cen gc d.gA _ _ _ _ _ _ ⟨T, hT, ht, rfl⟩ (cen_comm ht)
            γ0 := gc.γ0, ω := gc.ω, liftX := if_pos rfl, l43 := gc.l43 𝓕 lift hl, RG := RG, hRG := hRG
            absA := mkSec_abs gc d.gA _ _ _ _ _ _ h35 hκ hς t bA hRp e he
            absB := mkSec_abs gc d.gB _ _ _ _ _ _ h35 hκ hς t bB hRp e he
            v2 := pk.v2.1, supp := fun τ x h => ?_, AB := fun Φ T g u hT hu => ?_ },
    d.At, d.At_pos, fun r g u hu => ?_⟩
  · simp only [WA]; exact glW_W1 hn gc d.gA (.inl rfl) hς' bA 𝓕 lift hl
  · simp only [WB]; exact glW_W1 hn gc d.gB (.inr rfl) hς' bB 𝓕 lift hl
  · obtain ⟨a, b, β, e⟩ := d.supp _ _ (by simpa using hς') (mkSec_ne gc d.gB _ _ _ _ _ _ h pk.v2)
    exact ⟨a, b.1, β.1, b.2, β.2, (gc.projLocalComponent pk.v2 x).symm.trans (congrArg Subtype.val e)⟩
  · obtain ⟨g', h1, h2⟩ := exists_scaled_semilocal_element hT g
    have hu' : 0 < u * (absR S0 (T : F) ^ n)⁻¹ := by have := absR_pos (S0 := S0) (goodT_ne hT); positivity
    have := congrFun (h36 hκ hL hN t d.fA d.fB (gc.Φ Φ) ς _ Rp hς hu' d.gA d.gB (gc.pure Φ) hRp d.T' d.zeta)
      (g', 1)
    rw [mkSec_poincareSeries gc d.gA _ _ _ _ _ _ t e he _ Φ h1 h2, mkSec_poincareSeries gc d.gB _ _ _ _ _ _ t e he _ Φ h1 h2]
    simpa only [Int.cast_one, one_mul, Pi.one_apply, mul_one, Int.cast_neg, neg_mul] using this
  · simp only [Base.c, cr]
    split_ifs
    · rfl
    refine d.coeff gc h35 hκ hς t hRep (fun τ a => ?_) r g hu
    simp only [WA, lift, if_true, Int.cast_one, one_mul]
end SymplecticTransfer.HeightsAndSections
namespace SymplecticTransfer
theorem tData : SymplecticTransfer.GlobalDataObligation := HeightsAndSections.tData
theorem tConv : SymplecticTransfer.ConvergenceObligation := HeightsAndSections.tConv
theorem tAsm1a : SymplecticTransfer.TAsm1a := HeightsAndSections.tAsm1a
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
open CellEstimates.MirabolicSeriesAndConstantTerms
attribute [local instance] algebraPlaceProduct
variable {m : ℕ} {ψ : GlobalAddCharacter F S0} {φ : Datum F S0 (m + 1) b0} (h : BasicIdentityHypotheses ψ φ)
theorem BasicIdentityHypotheses.generatingFamily_af_pos (x) : 0 < h.obj.af x := finiteAdelicAbs_pos x.isUnit
theorem BasicIdentityHypotheses.generatingFamily_aR_pos (x) : 0 < h.obj.aR x := semilocalAbs_pos x.isUnit
theorem BasicIdentityHypotheses.term_lin (a g u) (c : ℂ) (ξ ξ') :
    h.obj.term F a g (c • ξ + ξ') u = c * h.obj.term F a g ξ u + h.obj.term F a g ξ' u := by
  simp only [Obj.term, map_add, map_smul, smul_eq_mul]; ring
theorem BasicIdentityHypotheses.c_lin (r g u) (hu : 0 < u) (c : ℂ) (ξ ξ') :
    h.obj.c F r g (c • ξ + ξ') u = c * h.obj.c F r g ξ u + h.obj.c F r g ξ' u := by
  have he : ∀ g u, 0 < u → ∀ ξ ξ', h.obj.c F (ee m F) g (c • ξ + ξ') u =
      c * h.obj.c F (ee m F) g ξ u + h.obj.c F (ee m F) g ξ' u := fun g u hu ξ ξ' => by
    have sm : ∀ ξ, Summable fun y : Cos m F (ee m F) => h.obj.term F y.1.out g ξ u := fun ξ => by
      obtain ⟨S, hS⟩ := h.hS ξ u hu
      exact Summable.of_norm ⟨S g, hS.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ g)⟩
    simp only [Obj.c, h.term_lin]
    rw [((sm ξ).mul_left c).tsum_add (sm ξ'), tsum_mul_left]
  rcases isEmpty_or_nonempty (Cos m F r) with hr | ⟨⟨y⟩⟩
  · simp [Obj.c]
  · have e : r ᵥ* (y.1.out⁻¹).1 = ee m F := by
      have := congrArg (· ᵥ* (y.1.out⁻¹).1) y.2
      simpa [Matrix.vecMul_vecMul] using this.symm
    have q := fun ξ => CellEstimates.MirabolicSeriesAndConstantTerms.whittakerCoefficient_rational_translate h.obj h.generatingFamily_af_pos (isPsi_standard_character ψ).2.2.2 (V_equiv _ h.hL h.hw) r g ξ u y.1.out
    rw [q, q ξ, q ξ', e, map_add, map_smul, he _ (u * h.obj.detAbsAwayFromPlaces _) (mul_pos hu (h.generatingFamily_af_pos _))]; ring
theorem BasicIdentityHypotheses.C_lin (x g u) (hu : 0 < u) (c : ℂ) (ξ ξ') :
    h.obj.C x g (c • ξ + ξ') u = c * h.obj.C x g ξ u + h.obj.C x g ξ' u := by
  have ct : ∀ ξ, ContinuousOn (fun x => h.obj.C x g ξ u) Set.univ := fun ξ =>
    (h.cC ξ).comp (f := fun x => (x, g, u)) (by fun_prop) fun _ _ => ⟨trivial, trivial, hu⟩
  exact x1dense_ne h.dense _ (fun x => c * h.obj.C x g ξ u + h.obj.C x g ξ' u) (ct _)
    ((continuousOn_const.mul (ct _)).add (ct _))
    (fun r hr => by simp only [h.hC r hr _ _ u hu, h.c_lin r g u hu]) (Set.mem_univ x)
theorem BasicIdentityHypotheses.Psi_lin (g₀ u₀) (hu : 0 < u₀) (c : ℂ) (ξ ξ' a) :
    h.obj.Psi g₀ u₀ (c • ξ + ξ') a = c * h.obj.Psi g₀ u₀ ξ a + h.obj.Psi g₀ u₀ ξ' a := by
  simp only [Obj.Psi, map_add, map_smul]
  rw [h.C_lin _ _ (u₀ * (h.obj.detAbsPlaces _)⁻¹) (mul_pos hu (inv_pos.2 (h.generatingFamily_aR_pos _)))]; ring
theorem automorphicFamilyExists_of_whittakerSpaceProperties (e1 : E1Quot F S0 (m + 1)) (hP : FiniteWhittakerSpaceProperties F S0 (m + 1)) : AutomorphicFamilyExists F S0 (m + 1) := by
  intro b0 ψ φ h
  obtain ⟨ν, D, hQ⟩ := exists_isQuot e1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h.w_ne
  obtain ⟨u₀, hu₀, hk⟩ := h.k_ne
  obtain ⟨-, h1, h2, h3, -, h4⟩ := whittaker_aux_of_rational_points_dense F (RR F S0) (Af F S0) (SAdicSymplecticGroup F S0 (m + 1)) (φ.Pif ψ) m h.obj
    Set.univ trivial (fun _ _ _ => trivial) (x1dense_ne h.dense) (isPsi_standard_character ψ) siegelLeviHom_cont h.w_cont
    (semilocalAbs_cont.comp Units.continuous_val) h.generatingFamily_aR_pos h.generatingFamily_af_pos
    (fun x => eq_inv_of_mul_eq_one_right (prod_formula x.ne_zero))
    (fun ξ => by
      rw [show {g | h.obj.Pi g ξ = ξ} = {g | rt g ξ.1 = ξ.1} from Set.ext fun _ => Subtype.ext_iff]
      exact Datum.fsmooth_Pif ξ.2)
    h.hL h.hw h.cC h.hC h.hS ν D hQ g₀ u₀ hu₀ (mul_ne_zero hg₀ hk)
  have z : ∀ a, h.obj.Psi g₀ u₀ 0 a = 0 := fun a => by
    simpa using h.Psi_lin g₀ u₀ hu₀ 1 0 0 a
  let Ψ' : φ.Pif ψ →ₗ[ℂ] (AdelicGL F S0 (Fin (m + 1)) → ℂ) :=
    { toFun := fun ξ a => h.obj.Psi g₀ u₀ ξ (glPair a)
      map_add' := fun ξ ξ' => funext fun a => by simpa using h.Psi_lin g₀ u₀ hu₀ 1 ξ ξ' (glPair a)
      map_smul' := fun c ξ => funext fun a => by simpa [z] using h.Psi_lin g₀ u₀ hu₀ c ξ 0 (glPair a) }
  obtain ⟨Ψ, hΨ⟩ := Ψ'.exists_extend
  have e : ∀ ξ (hξ : ξ ∈ φ.Pif ψ), Ψ ξ = fun a => h.obj.Psi g₀ u₀ ⟨ξ, hξ⟩ (glPair a) := fun ξ hξ =>
    LinearMap.congr_fun hΨ ⟨ξ, hξ⟩
  refine ⟨Ψ, fun ξ hξ => ⟨?_, fun γ hγ a => ?_, fun g => ?_⟩, ?_⟩
  · rw [e ξ hξ]; exact (h1 _).comp glPair_cont
  · obtain ⟨γ, rfl⟩ := mem_ΓL.1 hγ
    simp only [e ξ hξ, map_mul, glPair_rat, h2]
  · rw [e ξ hξ, e _ (Datum.rightInvariant_finitePartSpace g ξ hξ)]
    funext a
    have := h3 ⟨ξ, hξ⟩ (glPair a) (glPair (1, g)) (fstComponent_glPair _)
    rw [sndComponent_glPair, ← map_mul] at this
    exact this
  · obtain ⟨ξ, hξ, h0⟩ := (hP b0 ψ φ).2.2
    refine ⟨ξ, hξ, fun hz => h4 ⟨ξ, hξ⟩ h0 (funext fun a => ?_)⟩
    have := congrFun hz (glPair.symm a)
    rw [e ξ hξ] at this
    simpa using this
theorem finiteWhittakerSpaceObligation_holds : FiniteWhittakerSpaceObligation := fun _ _ _ _ _ _ _ e7 => stPif e7
theorem t51 : AutomorphicFamilyObligation := fun _ _ _ _ _ n hn e1 hP => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact automorphicFamilyExists_of_whittakerSpaceProperties e1 hP
theorem localConclusionObligation_holds : LocalConclusionObligation := fun _ _ _ _ _ _ _ e5 e7 hI _ => localConclusionOfMain_of_flath_of_iwasawa e5 e7 hI
end SymplecticTransfer
end
end
section
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GrowthAndConstantTerms
open CellEstimates.ExpPolynomialsAndLatticeHeights CellEstimates.MirabolicSeriesAndConstantTerms Matrix Set Module
noncomputable section
variable {r : ℕ} {κ μ R : Type} [Fintype κ] [Fintype μ] [CommRing R]
def columnMinor₃ (M : Matrix (Fin r) κ R) (f : Fin r → κ) : R := (of fun j i => M i (f j)).det
theorem minor_mul_eq_sum_minor_mul_prod (M : Matrix (Fin r) κ R) (A : Matrix κ μ R) (f : Fin r → μ) :
    columnMinor₃ (M * A) f = ∑ g : Fin r → κ, columnMinor₃ M g * ∏ j, A (g j) (f j) := by
  classical
  have e : (of fun j i => (M * A) i (f j)) =
      (fun j => ∑ k, A k (f j) • fun i => M i k : Fin r → Fin r → R) := by
    ext j i; simp [mul_apply, mul_comm]
  have := (detRowAlternating (n := Fin r) (R := R)).toMultilinearMap.map_sum
    (fun j k => A k (f j) • fun i => M i k)
  unfold columnMinor₃
  rw [e]
  refine this.trans (Finset.sum_congr rfl fun g _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]; rfl
theorem cauchyBinet (M : Matrix (Fin r) κ R) :
    ∑ f : Fin r → κ, columnMinor₃ M f ^ 2 = r.factorial * (M * Mᵀ).det := by
  classical
  have h1 : (M * Mᵀ).det = ∑ g : Fin r → κ, columnMinor₃ M g * ∏ j, M j (g j) := by
    rw [← det_transpose]; exact minor_mul_eq_sum_minor_mul_prod M Mᵀ id
  have h2 : ∀ σ : Equiv.Perm (Fin r), ∑ f : Fin r → κ,
      columnMinor₃ M f * (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (f (σ i))) = (M * Mᵀ).det := fun σ => by
    rw [h1]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl κ)) _ _ fun f => ?_
    have : columnMinor₃ M (Equiv.arrowCongr σ.symm (Equiv.refl κ) f) = (Equiv.Perm.sign σ : ℤ) * columnMinor₃ M f :=
      det_permute σ (of fun j i => M i (f j))
    rw [this]; simp [mul_comm, mul_left_comm]
  have h3 : ∀ f, columnMinor₃ M f ^ 2 = ∑ σ : Equiv.Perm (Fin r),
      columnMinor₃ M f * (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (f (σ i))) := fun f => by
    rw [← Finset.mul_sum, sq]; congr 1; rw [columnMinor₃, det_apply']; rfl
  simp only [h3]
  rw [Finset.sum_comm]
  simp [h2, Fintype.card_perm]
theorem det_finite [DecidableEq κ] {G : Matrix κ κ ℝ} (hG : G.PosDef) (r : ℕ) (C : ℝ) :
    {x : ℝ | x ≤ C ∧ ∃ B : Matrix (Fin r) κ ℤ, 
      x = (B.map (Int.cast : ℤ → ℝ) * G * (B.map (Int.cast : ℤ → ℝ))ᵀ).det}.Finite := by
  classical
  obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hG.posSemidef
  set A : Matrix κ (Fin m) ℝ := of fun k i => v i k
  have hA : G = A * Aᵀ := by ext k l; simp [hv, A, mul_apply, Matrix.sum_apply, vecMulVec_apply]
  set A' := Aᵀ * G⁻¹
  have hA' : A * A' = 1 := by
    rw [← Matrix.mul_assoc, ← hA, mul_nonsing_inv _ (Ne.isUnit hG.det_pos.ne')]
  set K : ℝ := ∑ f : Fin r → κ, ∑ g : Fin r → Fin m, √(r.factorial * C) * |∏ j, A' (g j) (f j)|
  have fin : (Set.univ.pi fun _ : Fin r → κ => Set.Icc (-⌈K⌉) ⌈K⌉).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (fin.image fun w : (Fin r → κ) → ℤ => (r.factorial : ℝ)⁻¹ *
    ∑ f : Fin r → Fin m, (∑ g : Fin r → κ, (w g : ℝ) * ∏ j, A (g j) (f j)) ^ 2).subset ?_
  rintro x ⟨hx, B, rfl⟩
  set Br : Matrix (Fin r) κ ℝ := B.map (↑)
  have f0 : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have e : Br * G * Brᵀ = (Br * A) * (Br * A)ᵀ := by
    rw [hA, transpose_mul]; simp only [Matrix.mul_assoc]
  have cb := cauchyBinet (Br * A)
  rw [← e] at cb
  have hc : ∀ g, ((columnMinor₃ B g : ℤ) : ℝ) = columnMinor₃ Br g := fun g =>
    (Int.castRingHom ℝ).map_det _
  refine ⟨columnMinor₃ B, fun f _ => ?_, ?_⟩
  · have b1 : ∀ g, |columnMinor₃ (Br * A) g| ≤ √(r.factorial * C) := fun g => Real.abs_le_sqrt <|
      (Finset.single_le_sum (f := fun g => columnMinor₃ (Br * A) g ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ g)).trans (cb ▸ mul_le_mul_of_nonneg_left hx f0.le)
    have b2 : |columnMinor₃ Br f| ≤ K := by
      have : Br = Br * A * A' := by rw [Matrix.mul_assoc, hA', Matrix.mul_one]
      rw [this, minor_mul_eq_sum_minor_mul_prod]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun g _ => ?_)
        (Finset.single_le_sum (f := fun f : Fin r → κ => ∑ g : Fin r → Fin m,
          √(r.factorial * C) * |∏ j, A' (g j) (f j)|) (fun _ _ => by positivity) (Finset.mem_univ f)))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (b1 g) (abs_nonneg _)
    rw [← hc, ← Int.cast_abs] at b2
    exact abs_le.1 (by exact_mod_cast b2.trans (Int.le_ceil K))
  · simp only [hc, ← minor_mul_eq_sum_minor_mul_prod, cb]; field_simp

variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]
theorem finite_setOf_le_deg_sublattice {V : Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V] {ι : V →+ 𝔼}
    (hι : IsMetric ι) {Λ : Submodule ℤ V} (hΛ : Λ.FG) (y : ℝ) :
    {x | y ≤ x ∧ ∃ E ≤ Λ, deg ι E = x}.Finite := by
  obtain ⟨l, hl, el⟩ := exists_int_basis_of_fg hΛ
  have hG := posDef_gram_of_linearIndependent (hι _ _ hl)
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 hΛ
  refine (((Set.finite_Iic (finrank ℤ Λ)).biUnion fun r _ =>
    det_finite hG r (Real.exp (-2 * y))).image fun x => -(1 / 2) * Real.log x).subset ?_
  rintro _ ⟨hy, E, hE, rfl⟩
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg (hΛ.of_le hE)
  have e1 := deg_span hι hb
  rw [eb] at e1
  have p := gram_pos (hι _ _ hb)
  refine ⟨_, Set.mem_biUnion (Submodule.finrank_mono hE) ⟨?_, ?_⟩, e1.symm⟩
  · rw [e1, gd] at hy
    rw [← Real.log_le_iff_le_exp p]; linarith
  · have : ∀ i, ∃ c : Fin (finrank ℤ Λ) → ℤ, ∑ k, c k • l k = b i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (el.symm ▸ hE (eb ▸ Submodule.subset_span ⟨i, rfl⟩))
    choose B hB using this
    refine ⟨of B, congrArg det ?_⟩
    ext i j
    simp only [gram_apply, ← hB, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, mul_apply, map_apply, of_apply, transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp; ring
theorem exists_greatest {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O]
    [Module.Finite ℤ O] {V : Type} [AddCommGroup V] [Module O V] [Module.IsTorsionFree ℤ V]
    {ι : V →+ 𝔼} (hι : IsMetric ι) {Λ : Submodule O V} (hΛ : Λ.FG) {j : ℕ} (hj : j ≤ finrank O Λ) :
    ∃ x, IsGreatest (degs ι Λ j) x := by
  obtain ⟨E, hE, rE⟩ := exists_le_finrank_eq hΛ j hj
  have fin : {x | deg ι E ≤ x ∧ x ∈ degs ι Λ j}.Finite :=
    (finite_setOf_le_deg_sublattice hι (fg_restrict hΛ) (deg ι E)).subset fun _ ⟨h, E', h1, _, h2⟩ =>
      ⟨h, E'.restrictScalars ℤ, h1, h2⟩
  obtain ⟨x, hx, hm⟩ := fin.exists_maximalFor id _ ⟨_, le_rfl, E, hE, rE, rfl⟩
  refine ⟨x, hx.2, fun z hz => ?_⟩
  by_contra! h
  exact h.not_ge (hm ⟨hx.1.trans h.le, hz⟩ h.le)
variable {V : Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V] {ι ι' : V →+ 𝔼}
theorem deg_cmp' (hι : IsMetric ι) (hι' : IsMetric ι') (φ : V →ₗ[ℤ] V) (hφ : Function.Injective φ)
    (S : 𝔼 →ₗ[ℝ] 𝔼) {c : ℝ} (hc : 0 < c) (hS : ∀ x, ‖S x‖ ≤ c * ‖x‖) {A : Submodule ℤ V}
    (h : ∀ x ∈ A, ι' (φ x) = S (ι x)) (hA : A.FG) :
    deg ι A ≤ deg ι' (A.map φ) + finrank ℤ A * Real.log c := by
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg hA
  have hb' := hb.map' φ (LinearMap.ker_eq_bot.mpr hφ)
  have e' : A.map φ = Submodule.span ℤ (range (φ ∘ b)) := by
    rw [range_comp, ← Submodule.map_span, eb]
  have e1 := deg_span hι hb
  rw [eb] at e1
  rw [e', deg_span hι' hb', e1, gd, gd]
  have p := gram_pos (hι' _ _ hb')
  have l := gram_le S hS _ fun i => ι (b i)
  have h' := fun i => h (b i) (eb ▸ Submodule.subset_span ⟨i, rfl⟩)
  simp only [Function.comp, h'] at p ⊢
  have := Real.log_le_log p l
  rw [Real.log_mul (by positivity) (gram_pos (hι _ _ hb)).ne', Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith
theorem deg_det [FiniteDimensional ℝ 𝔼] (hι : IsMetric ι) (hι' : IsMetric ι') (φ : V →ₗ[ℤ] V)
    (hφ : Function.Injective φ) (S : 𝔼 →ₗ[ℝ] 𝔼) {A : Submodule ℤ V}
    (h : ∀ x, ι' (φ x) = S (ι x)) (hA : A.FG) (hr : finrank ℤ A = finrank ℝ 𝔼) :
    deg ι' (A.map φ) = deg ι A - Real.log |LinearMap.det S| := by
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg hA
  have hb' := hb.map' φ (LinearMap.ker_eq_bot.mpr hφ)
  have e' : A.map φ = Submodule.span ℤ (range (φ ∘ b)) := by
    rw [range_comp, ← Submodule.map_span, eb]
  have e1 := deg_span hι hb
  rw [eb] at e1
  rw [e', deg_span hι' hb', e1, gd, gd]
  have p := gram_pos (hι' _ _ hb')
  have p0 := gram_pos (hι _ _ hb)
  let B := basisOfLinearIndependentOfCardEqFinrank' _ (hι _ _ hb) (by simpa using hr)
  have hB : ∀ i, B i = ι (b i) := fun i => by simp [B]
  have := gram_change (fun i => ι (b i)) (fun i => S (ι (b i))) (LinearMap.toMatrix B B S)
    fun j => by simp only [← hB, LinearMap.toMatrix_apply, B.sum_repr]
  rw [LinearMap.det_toMatrix] at this
  simp only [Function.comp, h, this] at p ⊢
  have d0 : LinearMap.det S ≠ 0 := by rintro h; simp [h] at p
  rw [Real.log_mul (pow_ne_zero _ d0) p0.ne', Real.log_pow, Real.log_abs]
  push_cast; ring
end
end SymplecticTransfer.GrowthAndConstantTerms
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Module
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics CellEstimates.ExpPolynomialsAndLatticeHeights
theorem isMetric_of_basis {V κ 𝔼 : Type} [AddCommGroup V] [Module ℚ V] [Fintype κ]
    [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] (ι : V →+ 𝔼) (β : Basis κ ℚ V)
    (h : LinearIndependent ℝ fun k => ι (β k)) : IsMetric ι := fun r b hb => by
  have h1 := ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hb).map' β.equivFun.toLinearMap
    β.equivFun.ker
  have h2 := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 h1
  have h3 := h2.map' (Fintype.linearCombination ℝ fun k => ι (β k))
    (LinearMap.ker_eq_bot.2 (h.fintypeLinearCombination_injective))
  refine (funext fun i => ?_ : _ = fun i => ι (b i)) ▸ h3
  symm
  conv_lhs => rw [← β.sum_equivFun (b i), map_sum]
  simp only [Function.comp, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun k _ => map_ratCast_smul ι ℚ ℝ _ _
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}
abbrev ArchimedeanEuclidean (F : Type) [Field F] [NumberField F] (n : ℕ) := EuclideanSpace ℝ (Fin n × InfinitePlace F)
abbrev ArchimedeanGLFamily (F : Type) [Field F] (n : ℕ) := InfinitePlace F → GL (Fin n) ℝ
open Classical in
def Tm (g : ArchimedeanGLFamily F n) : ArchimedeanEuclidean F n →ₗ[ℝ] ArchimedeanEuclidean F n := toLpLin 2 2 (blockDiagonal fun w => (g w).valᵀ)
theorem archimedeanRightAction_apply (g : ArchimedeanGLFamily F n) (u : ArchimedeanEuclidean F n) (j w) :
    Tm g u (j, w) = ∑ i, u (i, w) * (g w).val i j := by
  classical
  change (_ *ᵥ _) (j, w) = _
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
theorem archimedeanRightAction_mul (g h : ArchimedeanGLFamily F n) (u : ArchimedeanEuclidean F n) : Tm (g * h) u = Tm h (Tm g u) := by
  ext ⟨j, w⟩
  simp only [archimedeanRightAction_apply, Pi.mul_apply, Units.val_mul, mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm
theorem archimedeanRightAction_one (u : ArchimedeanEuclidean F n) : Tm 1 u = u := by
  ext ⟨j, w⟩; simp [archimedeanRightAction_apply, one_apply]
theorem det_Tm_eq_prod_det (g : ArchimedeanGLFamily F n) : LinearMap.det (Tm g) = ∏ w, (g w).val.det := by
  classical
  rw [Tm, LinearMap.det_toLpLin, det_blockDiagonal]; simp
def FamilyLinearEquiv (g : ArchimedeanGLFamily F n) : ArchimedeanEuclidean F n ≃ₗ[ℝ] ArchimedeanEuclidean F n := LinearEquiv.ofLinearMap (Tm g) (Tm g⁻¹)
  (LinearMap.ext fun u => by simp [← archimedeanRightAction_mul, archimedeanRightAction_one]) (LinearMap.ext fun u => by simp [← archimedeanRightAction_mul, archimedeanRightAction_one])
def cE (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  √(Fintype.card (Fin n × InfinitePlace F)) * n + 1
theorem one_le_auxConstant : 1 ≤ cE F n := le_add_of_nonneg_left (by positivity)
theorem norm_Tm_apply_le {g : ArchimedeanGLFamily F n} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w, matrixEntrySupNorm (g w).val ≤ B) (u : ArchimedeanEuclidean F n) :
    ‖Tm g u‖ ≤ cE F n * B * ‖u‖ := by
  have h1 : ∀ p, ‖Tm g u p‖ ≤ n * B * ‖u‖ := fun ⟨j, w⟩ => by
    rw [archimedeanRightAction_apply]
    refine (norm_sum_le_of_le _ fun i _ => (?_ : _ ≤ ‖u‖ * B)).trans_eq (by simp; ring)
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le u _) ((le_mnorm _ _ _).trans (h w)) (norm_nonneg _)
      (norm_nonneg _)
  have h2 : ‖Tm g u‖ ≤ √(Fintype.card (Fin n × InfinitePlace F)) * (n * B * ‖u‖) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (show 0 ≤ n * B * ‖u‖ by positivity),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h1 p) 2).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
  unfold cE
  nlinarith [mul_nonneg hB (norm_nonneg u)]
def ι0 (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) : (Fin n → F) →+ ArchimedeanEuclidean F n where
  toFun x := WithLp.toLp 2 fun p => re p.2 (x p.1)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
theorem ι0_apply (x : Fin n → F) (j w) : ι0 F n x (j, w) = re w (x j) := rfl
theorem ι0_rat (γ : GL (Fin n) F) (x : Fin n → F) :
    ι0 F n (x ᵥ* γ.val) = Tm (fun w => GeneralLinearGroup.map (re w) γ) (ι0 F n x) := by
  ext ⟨j, w⟩; simp [archimedeanRightAction_apply, ι0_apply, vecMul, dotProduct]
theorem isMetric_ι0 : IsMetric (ι0 F n) := by
  classical
  refine isMetric_of_basis _ (Pi.basis fun _ : Fin n => integralBasis F)
    (Fintype.linearIndependent_iff.2 fun c hc ⟨i, k⟩ => ?_)
  refine Fintype.linearIndependent_iff.1 (CellEstimates.linearIndependent_realPlace_integralBasis (F := F))
    (fun k => c ⟨i, k⟩) (funext fun σ => ?_) k
  obtain ⟨w, rfl⟩ := re_bij.2 σ
  have := congrArg (fun u : ArchimedeanEuclidean F n => u (i, w)) hc
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ι0_apply,
    Fintype.sum_sigma, Pi.basis_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne' hj]) (by simp)] at this
  simpa using this
def ιg (g : ArchimedeanGLFamily F n) : (Fin n → F) →+ ArchimedeanEuclidean F n := (Tm g).toAddMonoidHom.comp (ι0 F n)
theorem ιg_apply (g : ArchimedeanGLFamily F n) (x) : ιg g x = Tm g (ι0 F n x) := rfl
theorem isMetric_ιg (g : ArchimedeanGLFamily F n) : IsMetric (ιg g) := fun r b hb =>
  (isMetric_ι0 r b hb).map' (FamilyLinearEquiv g).toLinearMap (FamilyLinearEquiv g).ker
theorem mem_standardLattice_iff_norm_le_one {x : Fin n → F} : x ∈ Lat (1 : LocalGLFamily F n) ↔ ∀ v i, ‖toV v (x i)‖ ≤ 1 :=
  forall_congr' fun v => by
    change ‖(toV v ∘ x) ᵥ* (1 : Matrix _ _ _)‖ ≤ 1 ↔ _
    rw [vecMul_one]; exact pi_norm_le_iff_of_nonneg zero_le_one
def latE (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    (Fin n → 𝓞 F) ≃ₗ[𝓞 F] Lat (1 : LocalGLFamily F n) :=
  LinearEquiv.ofBijective (LinearMap.codRestrict _ ((Algebra.linearMap (𝓞 F) F).compLeft (Fin n))
    fun x => mem_standardLattice_iff_norm_le_one.2 fun _ i => norm_toCompletion_integer_le_one (x i)) ⟨fun x y h => funext fun i =>
      RingOfIntegers.coe_injective (congrFun (congrArg Subtype.val h) i), fun x => by
    have : ∀ i, ∃ a : 𝓞 F, algebraMap _ F a = x.1 i := fun i =>
      HeightOneSpectrum.mem_integers_of_valuation_le_one F _ fun v => by
        have := mem_standardLattice_iff_norm_le_one.1 x.2 v i
        rw [← mem_int_iff, HeightOneSpectrum.mem_adicCompletionIntegers] at this
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact this
    choose a ha using this
    exact ⟨a, Subtype.ext (funext ha)⟩⟩
theorem standardLattice_fg : (Lat (1 : LocalGLFamily F n)).FG := Module.Finite.iff_fg.1 (Module.Finite.equiv (latE F n))
theorem finrank_standardLattice : finrank (𝓞 F) (Lat (1 : LocalGLFamily F n)) = n := by
  rw [← (latE F n).finrank_eq]; simp
theorem finrank_int_standardLattice : finrank ℤ ((Lat (1 : LocalGLFamily F n)).restrictScalars ℤ) = finrank ℝ (ArchimedeanEuclidean F n) := by
  have e : finrank ℤ (Fin n → 𝓞 F) = finrank ℤ (Lat (1 : LocalGLFamily F n)) :=
    ((latE F n).restrictScalars ℤ).finrank_eq
  refine e.symm.trans ?_
  rw [finrank_pi_fintype, RingOfIntegers.rank, IsTotallyReal.finrank]
  simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
theorem Bd.fg {b : LocalGLFamily F n} {M : ℕ} (h : Bd b M) : (Lat b).FG ∧ finrank (𝓞 F) (Lat b) = n := by
  have M0 : (M : 𝓞 F) ≠ 0 := by exact_mod_cast h.1.ne'
  have h1 := rk_le_of_smul M0 (M := Lat b)
    (fun x hx => by rw [Nat.cast_smul_eq_nsmul]; exact h.to_one hx) standardLattice_fg
  have h2 := rk_le_of_smul M0 (M := Lat 1)
    (fun x hx => by rw [Nat.cast_smul_eq_nsmul]; exact h.of_one hx) h1.1
  rw [finrank_standardLattice] at h1 h2
  exact ⟨h1.1, le_antisymm h1.2 h2.2⟩
end SymplecticTransfer.GrowthAndConstantTerms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Module
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics CellEstimates.ExpPolynomialsAndLatticeHeights
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
open Classical in
def loc (a : AdelicGL F S0 (Fin n)) : LocalGLFamily F n := fun v =>
  if h : v ∈ S0 then GeneralLinearGroup.map (prS ⟨v, h⟩) a.1
  else GeneralLinearGroup.map (finiteAdeleEval ⟨v, h⟩) a.2
theorem loc_S (a : AdelicGL F S0 (Fin n)) (v : S0) : loc a v.1 = GeneralLinearGroup.map (prS v) a.1 :=
  dif_pos v.2
theorem loc_P (a : AdelicGL F S0 (Fin n)) (v : Pf F S0) : loc a v.1 = GeneralLinearGroup.map (finiteAdeleEval v) a.2 :=
  dif_neg v.2
theorem finitePlace_cases_on_mem {P : Pl F → Prop} (S0 : Finset (Pl F)) (h1 : ∀ v : S0, P v.1)
    (h2 : ∀ v : Pf F S0, P v.1) (v) : P v := (em (v ∈ S0)).elim (fun h => h1 ⟨v, h⟩) fun h => h2 ⟨v, h⟩
theorem loc_mul (a b : AdelicGL F S0 (Fin n)) : loc (a * b) = loc a * loc b := funext <|
  finitePlace_cases_on_mem (P := fun v => loc (a * b) v = loc a v * loc b v) S0
    (fun v => by simp only [loc_S, Prod.fst_mul, map_mul])
    (fun v => by simp only [loc_P, Prod.snd_mul, map_mul])
theorem loc_rat (γ : GL (Fin n) F) (v : Pl F) :
    loc (rationalToAdelicGL₃ γ : AdelicGL F S0 (Fin n)) v = GeneralLinearGroup.map (toV v) γ :=
  finitePlace_cases_on_mem (P := fun v => loc (rationalToAdelicGL₃ γ : AdelicGL F S0 (Fin n)) v = GeneralLinearGroup.map (toV v) γ) S0
    (fun v => by rw [loc_S]; rfl) (fun v => by rw [loc_P]; rfl) v
theorem loc_emb (a : AdelicGL F S0 (Fin n)) (v : Pf F S0) (g) :
    loc (a * (1, localToFiniteAdelicGL₂ v g)) = upd (loc a) v.1 g := by
  classical
  rw [loc_mul, upd, eq_comm, Function.update_eq_iff]
  refine ⟨by rw [Pi.mul_apply, loc_P (1, _), (finitePlaceEmbeddingGL_spec v g).1], finitePlace_cases_on_mem S0 (fun w _ => ?_) fun w h => ?_⟩
  · rw [Pi.mul_apply, loc_S (1, _), map_one, mul_one]
  · rw [Pi.mul_apply, loc_P (1, _), (finitePlaceEmbeddingGL_spec v g).2 w fun e => h (congrArg _ e), mul_one]
theorem loc_AD {t} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) : loc a = 1 := funext <|
  finitePlace_cases_on_mem (P := fun v => loc a v = 1) S0 (fun v => by
    rw [loc_S]; ext1; change a.1.val.map (prS v) = 1
    rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one) fun v => by rw [loc_P, h.1, map_one]
def rl (a : AdelicGL F S0 (Fin n)) : ArchimedeanGLFamily F n := fun w => GeneralLinearGroup.map (prW w) a.1
theorem realComponent_mul (a b : AdelicGL F S0 (Fin n)) : rl (a * b) = rl a * rl b := funext fun _ => map_mul _ _ _
theorem rl_mul_one_prod (a : AdelicGL F S0 (Fin n)) (h) : rl (a * (1, h)) = rl a := by
  funext w; simp [rl]
theorem rl_eq_diagonal_exp_of_isArchimedeanDiagonal {t} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) (w) :
    (rl a w).val = diagonal fun i => Real.exp (t i) := by
  change a.1.val.map (prW w) = _
  rw [h.2, diagonal_map (map_zero _)]; rfl
theorem mem_lat_rat (γ : GL (Fin n) F) (a : AdelicGL F S0 (Fin n)) (y) :
    y ᵥ* γ.val ∈ Lat (loc a) ↔ y ∈ Lat (loc (rationalToAdelicGL₃ γ * a)) :=
  forall_congr' fun v => by rw [loc_mul, Pi.mul_apply, loc_rat, ev_rat]
theorem ιg_rat (γ : GL (Fin n) F) (a : AdelicGL F S0 (Fin n)) (y) :
    ιg (rl a) (y ᵥ* γ.val) = Tm (rl (rationalToAdelicGL₃ γ * a)) (ι0 F n y) := by
  rw [ιg_apply, ι0_rat, realComponent_mul, archimedeanRightAction_mul]; rfl
def ld (a : AdelicGL F S0 (Fin n)) : ℝ := Real.log |∏ w, (rl a w).val.det|
theorem prod_det_rl_ne_zero (a : AdelicGL F S0 (Fin n)) : ∏ w, (rl a w).val.det ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => (gl_det_isUnit _).ne_zero
theorem logAbsDet_mul (a b : AdelicGL F S0 (Fin n)) : ld (a * b) = ld a + ld b := by
  simp only [ld, realComponent_mul, Pi.mul_apply, Units.val_mul, det_mul, Finset.prod_mul_distrib, Real.log_abs]
  exact Real.log_mul (prod_det_rl_ne_zero a) (prod_det_rl_ne_zero b)
theorem continuous_logAbsDet₂ : Continuous (ld : AdelicGL F S0 (Fin n) → ℝ) := by
  refine Continuous.log (Continuous.abs (continuous_finsetProd _ fun w _ => ?_))
    fun a => abs_ne_zero.2 (prod_det_rl_ne_zero a)
  exact gl_det_cont.comp ((glMap_cont ((continuous_apply w).comp continuous_fst)).comp continuous_fst)
theorem ld_eq_card_mul_sum_of_isArchimedeanDiagonal {t} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) :
    ld a = Fintype.card (InfinitePlace F) * ∑ i, t i := by
  simp [ld, rl_eq_diagonal_exp_of_isArchimedeanDiagonal h, ← Real.exp_sum]
def ExponentialDiagonal (S0 : Finset (Pl F)) (t : Fin n → ℝ) : AdelicGL F S0 (Fin n) :=
  (⟨diagonal fun i => ((fun _ => Real.exp (t i)), 1), diagonal fun i => ((fun _ => Real.exp (-t i)), 1),
    by simp [← Real.exp_add, Pi.mul_def]; rfl,
    by simp [← Real.exp_add, Pi.mul_def]; rfl⟩, 1)
theorem eq_AD {t} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) : a = ExponentialDiagonal S0 t :=
  Prod.ext (Units.ext h.2) h.1
theorem AD_cont : Continuous (ExponentialDiagonal S0 : (Fin n → ℝ) → _) := by
  refine Continuous.prodMk (Units.continuous_iff.2 ⟨Continuous.matrix_diagonal ?_,
    Continuous.matrix_diagonal ?_⟩) continuous_const <;> fun_prop
variable [NeZero n]
theorem exists_bound_eq_prod_localHeight (a : AdelicGL F S0 (Fin n)) : ∃ M : ℕ, Bd (loc a) M ∧
    (M : ℝ) = (∏ v, hl (R := Fv F v.1) (GeneralLinearGroup.map (prS v) a.1)) * htf a.2 := by
  classical
  choose m m0 m1 m2 using fun v => exists_nat_eq_localHeight (loc a v)
  have key : ∀ v (M : ℕ), m v ∣ M → ‖(M : Fv F v)‖ * hl (loc a v) ≤ 1 := by
    rintro v _ ⟨k, rfl⟩
    rw [Nat.cast_mul, norm_mul, mul_right_comm]
    exact mul_le_one₀ (m2 v) (norm_nonneg _) (norm_nat_le _ _)
  have fin := finite_mulSupport_localHeightGL a.2
  refine ⟨(∏ v : S0, m v.1) * ∏ v ∈ fin.toFinset, m v.1, ⟨mul_pos (Finset.prod_pos fun _ _ => m0 _)
    (Finset.prod_pos fun _ _ => m0 _), finitePlace_cases_on_mem S0 (fun v => key _ _ ?_) fun v => key _ _ ?_⟩, ?_⟩
  · exact (Finset.dvd_prod_of_mem (fun v : S0 => m v.1) (Finset.mem_univ v)).mul_right _
  · by_cases h : v ∈ fin.toFinset
    · exact (Finset.dvd_prod_of_mem (fun v : Pf F S0 => m v.1) h).mul_left _
    · have : (m v.1 : ℝ) = 1 := by rw [m1, loc_P]; exact not_not.1 (mt (Set.Finite.mem_toFinset fin).2 h)
      rw [show m v.1 = 1 by exact_mod_cast this]; exact one_dvd _
  · rw [htf, finprod_eq_prod _ fin]
    simp only [Nat.cast_mul, Nat.cast_prod, m1, loc_S, loc_P]
theorem exists_Bd (a : AdelicGL F S0 (Fin n)) : ∃ (M : ℕ) (t : ℝ), Bd (loc a) M ∧ 1 ≤ t ∧
    (∀ w, hl (rl a w) ≤ t) ∧ t * M = n ^ Fintype.card (InfinitePlace F) * adelicHeightGL a := by
  classical
  obtain ⟨M, h, e⟩ := exists_bound_eq_prod_localHeight a
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have l : ∀ w, 1 ≤ n * hl (rl a w) := fun w => by
    have := inv_card_le_glHeight (rl a w)
    rw [Fintype.card_fin] at this
    exact (inv_le_iff_one_le_mul₀' (by linarith)).1 this
  refine ⟨M, ∏ w, n * hl (rl a w), h, Finset.one_le_prod₀ fun w _ => l w, fun w => ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact (le_mul_of_one_le_left (glHeight_nonneg _) n1).trans (le_mul_of_one_le_right
      (zero_le_one.trans (l w)) (Finset.one_le_prod₀ fun w _ => l w))
  · rw [e, adelicHeightGL_eq_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simp only [rl, mul_assoc]
theorem cpt_Bd {K : Set (AdelicGL F S0 (Fin n))} (hK : IsCompact K) : ∃ (M : ℕ) (B : ℝ), 0 < M ∧ 1 ≤ B ∧
    ∀ a ∈ K, Bd (loc a) M ∧ ∀ w, hl (rl a w) ≤ B := by
  obtain ⟨C, hC⟩ := adelicHeightGL_bounded_of_isCompact hK
  set B : ℝ := max 1 (n ^ Fintype.card (InfinitePlace F) * C)
  refine ⟨⌈B⌉₊.factorial, B, Nat.factorial_pos _, le_max_left _ _, fun a ha => ?_⟩
  obtain ⟨M, t, h, t1, h2, e⟩ := exists_Bd a
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast h.1
  have l : t * M ≤ B := e.trans_le ((mul_le_mul_of_nonneg_left (hC a ha) (by positivity)).trans
    (le_max_right _ _))
  refine ⟨⟨Nat.factorial_pos _, fun v => ?_⟩, fun w => (h2 w).trans (by nlinarith)⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial h.1
    (show M ≤ ⌈B⌉₊ by exact_mod_cast (show (M : ℝ) ≤ B by nlinarith).trans (Nat.le_ceil B))
  rw [hk, Nat.cast_mul, norm_mul, mul_right_comm]
  exact mul_le_one₀ (h.2 v) (norm_nonneg _) (norm_nat_le _ _)
theorem lat_fg (a : AdelicGL F S0 (Fin n)) : (Lat (loc a)).FG ∧ finrank (𝓞 F) (Lat (loc a)) = n :=
  let ⟨_, h, _⟩ := exists_bound_eq_prod_localHeight a; h.fg
end SymplecticTransfer.GrowthAndConstantTerms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Module
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics CellEstimates.ExpPolynomialsAndLatticeHeights
theorem deg_one_le {O : Type} [CommRing O] [Nontrivial O] {V : Type} [AddCommGroup V] [Module O V]
    {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼} {p : Ideal O} {q n : ℕ}
    (ax : DegreeRankProperties (deg ι) p q) {Λ E : Submodule O V} (hΛ : Λ.FG) (hn : finrank O Λ = n) (h1 : 1 ≤ n)
    (hg : ∃ x, IsGreatest (degs ι Λ 1) x) (hE : E ≤ Λ) (rE : finrank O E = 1) :
    deg ι E ≤ height ι n Λ + |deg ι Λ| := by
  obtain ⟨x, hx⟩ := hg
  have l : deg ι E ≤ Pol ι n Λ 1 := (le_csSup hx.bddAbove ⟨E, hE, rE, rfl⟩).trans
    (le_hull (d := fun j => sSup (degs ι Λ j)) h1)
  have top := pol_top ax hΛ hn
  rcases h1.eq_or_lt with rfl | h1
  · rw [top] at l; simpa [height, show Finset.Ioo 0 1 = ∅ from rfl] using l.trans (le_abs_self _)
  have := Finset.single_le_sum (f := fun j => Pol ι n Λ j - j * Pol ι n Λ n / n)
    (fun j hj => term_nonneg concave_hull (pol_zero ax hΛ) (Finset.mem_Ioo.1 hj).2)
    (Finset.mem_Ioo.2 ⟨one_pos, h1⟩)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1.le
  have : Pol ι n Λ n / n ≤ |deg ι Λ| := top ▸ (div_le_div_of_nonneg_right (le_abs_self _)
    (by linarith)).trans (div_le_self (abs_nonneg _) n1)
  unfold height
  simp only [Nat.cast_one, one_mul] at *
  linarith
theorem chain_bd {m : ℕ} {t : Fin (m + 1) → ℝ} {c T T' : ℝ} (h : ∀ i j, i ⋖ j → -c ≤ t i - t j)
    (h1 : -T ≤ t (Fin.last m)) (h2 : ∑ i, t i ≤ T') (i) :
    |t i| ≤ |T'| + (m + 1) * (|T| + m * |c|) := by
  have k : ∀ i : Fin (m + 1), t (Fin.last m) - ((m : ℝ) - i) * |c| ≤ t i := fun i => by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      have := h i.castSucc i.succ ⟨Fin.castSucc_lt_succ, fun k h1 h2 => by
        rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega⟩
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith [le_abs_self c]
  have l : ∀ i, 0 ≤ t i + (|T| + m * |c|) := fun i => by
    have := k i
    have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    nlinarith [le_abs_self T, abs_nonneg c]
  have := Finset.single_le_sum (fun i _ => l i) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have p : 0 ≤ |T| + m * |c| := by positivity
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  push_cast at this
  rw [abs_le]
  constructor <;> nlinarith [l i, le_abs_self T', abs_nonneg T']
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def rmul (γ : GL (Fin n) F) : (Fin n → F) →ₗ[𝓞 F] (Fin n → F) :=
  (vecMulLinear γ.val).restrictScalars _
theorem rmul_inj (γ : GL (Fin n) F) : Function.Injective (rmul γ) :=
  vecMul_injective_iff_isUnit.2 γ.isUnit
theorem rk_rmul (γ : GL (Fin n) F) (A : Submodule (𝓞 F) (Fin n → F)) :
    finrank (𝓞 F) (A.map (rmul γ)) = finrank (𝓞 F) A :=
  (Submodule.equivMapOfInjective _ (rmul_inj γ) A).finrank_eq.symm
theorem deg_rmul (γ : GL (Fin n) F) (a : AdelicGL F S0 (Fin n)) :
    deg (ιg (rl a)) ((Lat (1 : LocalGLFamily F n)).map (rmul γ)) =
      deg (ι0 F n) (Lat (1 : LocalGLFamily F n)) - ld (rationalToAdelicGL₃ γ * a) := by
  rw [ld, ← det_Tm_eq_prod_det]
  exact deg_det isMetric_ι0 (isMetric_ιg _) ((rmul γ).restrictScalars ℤ) (rmul_inj γ) _
    (ιg_rat γ a) (fg_restrict standardLattice_fg) finrank_int_standardLattice
def scM (n : ℕ) {M : ℕ} (h : 0 < M) : GL (Fin n) F :=
  GeneralLinearGroup.scalar _ (Units.mk0 (M : F) (by exact_mod_cast h.ne'))
theorem vecMul_scalarMatrix {M : ℕ} (h : 0 < M) (x : Fin n → F) : x ᵥ* (scM n h).val = M • x := by
  funext i; simp [scM, mul_comm]
theorem upper {M : ℕ} (γ : GL (Fin n) F) (a : AdelicGL F S0 (Fin n)) [NeZero n]
    (h : Bd (loc (rationalToAdelicGL₃ γ * a)) M) : deg (ιg (rl a)) (Lat (loc a)) ≤ deg (ι0 F n) (Lat (1 : LocalGLFamily F n)) -
      ld (rationalToAdelicGL₃ (scM n h.1)⁻¹ : AdelicGL F S0 (Fin n)) - ld (rationalToAdelicGL₃ γ * a) := by
  rw [sub_sub, ← logAbsDet_mul, ← mul_assoc, ← rationalGL_mul, ← deg_rmul]
  have le : Lat (loc a) ≤ (Lat (1 : LocalGLFamily F n)).map (rmul ((scM n h.1)⁻¹ * γ)) := fun x hx => by
    refine ⟨M • (x ᵥ* (γ⁻¹).val), h.to_one ((mem_lat_rat _ _ _).1 (by simpa using hx)), ?_⟩
    rw [← vecMul_scalarMatrix h.1]; simp [rmul, ← mul_assoc]
  have := (deg_idx F (isMetric_ιg (rl a)) _ _ (standardLattice_fg.map _) le
    (by rw [rk_rmul, finrank_standardLattice, (lat_fg a).2])).2
  linarith [Real.log_natCast_nonneg (ri (Lat (loc a)) ((Lat (1 : LocalGLFamily F n)).map
    (rmul ((scM n h.1)⁻¹ * γ))))]
variable {m : ℕ}
def lastCoordinateLine (F : Type) [Field F] [NumberField F] (m : ℕ) : Submodule (𝓞 F) (Fin (m + 1) → F) :=
  Submodule.span _ {Pi.single (Fin.last m) 1}
theorem lastCoordinateLine_fg : (lastCoordinateLine F m).FG := Submodule.fg_span_singleton _
theorem finrank_lastCoordinateLine : finrank (𝓞 F) (lastCoordinateLine F m) = 1 := by
  rw [lastCoordinateLine, ← (LinearEquiv.toSpanNonzeroSingleton (𝓞 F) _ _ (by simp)).finrank_eq, finrank_self]
theorem lastCoordinateLine_le_standardLattice : lastCoordinateLine F m ≤ Lat 1 := Submodule.span_le.2 (Set.singleton_subset_iff.2
  (mem_standardLattice_iff_norm_le_one.2 fun v i => by by_cases h : i = Fin.last m <;> simp [h]))
theorem finrank_int_lastCoordinateLine_pos : 0 < finrank ℤ ((lastCoordinateLine F m).restrictScalars ℤ) := by
  have : Module.Finite ℤ ((lastCoordinateLine F m).restrictScalars ℤ) := Module.Finite.iff_fg.2 (fg_restrict lastCoordinateLine_fg)
  have : Nontrivial ((lastCoordinateLine F m).restrictScalars ℤ) :=
    ⟨⟨_, Submodule.subset_span rfl⟩, 0, fun h => by simpa using congrArg Subtype.val h⟩
  exact finrank_pos
theorem apply_eq_zero_of_mem_lastCoordinateLine {x} (hx : x ∈ lastCoordinateLine F m) {i} (hi : i ≠ Fin.last m) : x i = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp [hi]
theorem Tm_apply_eq_smul_of_mem_lineE {g : ArchimedeanGLFamily F (m + 1)} {s : ℝ}
    (hg : ∀ w j, (g w).val (Fin.last m) j = s * (1 : Matrix _ _ ℝ) (Fin.last m) j) {x}
    (hx : x ∈ lastCoordinateLine F m) : Tm g (ι0 F _ x) = s • ι0 F _ x := by
  ext ⟨j, w⟩
  rw [archimedeanRightAction_apply, Finset.sum_eq_single (Fin.last m)
    (fun i _ hi => by simp [ι0_apply, apply_eq_zero_of_mem_lastCoordinateLine hx hi]) (by simp), hg]
  by_cases h : j = Fin.last m
  · subst h; simp [mul_comm]
  · simp [ι0_apply, apply_eq_zero_of_mem_lastCoordinateLine hx h, one_apply, Ne.symm h]
theorem lower {M : ℕ} {B : ℝ} (γ : GL (Fin (m + 1)) F) {a υ a0 k : AdelicGL F S0 (Fin (m + 1))} {t}
    (e : rationalToAdelicGL₃ γ * a = υ * a0 * k) (h : Bd (loc (rationalToAdelicGL₃ γ * a)) M) (h0 : IsArchimedeanDiagonal t a0) (B1 : 1 ≤ B)
    (hυ : ∀ j, υ.1.val (Fin.last m) j = (1 : Matrix _ _ _) (Fin.last m) j)
    (hk : ∀ w, hl (rl k w) ≤ B) (v : Pl F) :
    deg (ι0 F _) (lastCoordinateLine F m) ≤ height (ιg (rl a)) (m + 1) (Lat (loc a)) +
      |deg (ιg (rl a)) (Lat (loc a))| + finrank ℤ ((lastCoordinateLine F m).restrictScalars ℤ) *
      (t (Fin.last m) + Real.log (M * (cE F (m + 1) * B))) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast h.1
  have c0 : 0 < cE F (m + 1) * B := mul_pos (one_pos.trans_le one_le_auxConstant) (by linarith)
  have l1 := deg_one_le (ax_deg F (isMetric_ιg (rl a)) v.isMaximal v.ne_bot) (lat_fg a).1
    (lat_fg a).2 (by omega) (exists_greatest (isMetric_ιg _) (lat_fg a).1
      (by rw [(lat_fg a).2]; omega)) (E := (lastCoordinateLine F m).map (rmul (scM _ h.1 * γ))) (by
      rintro _ ⟨x, hx, rfl⟩
      change x ᵥ* ((scM _ h.1).val * γ.val) ∈ _
      rw [← vecMul_vecMul, vecMul_scalarMatrix, mem_lat_rat]; exact h.of_one (lastCoordinateLine_le_standardLattice hx))
    (by rw [rk_rmul, finrank_lastCoordinateLine])
  have l2 := deg_cmp' isMetric_ι0 (isMetric_ιg (rl a)) ((rmul (scM _ h.1 * γ)).restrictScalars ℤ)
    (rmul_inj _) ((Real.exp (t (Fin.last m)) * M) • Tm (rl k))
    (c := Real.exp (t (Fin.last m)) * (M * (cE F (m + 1) * B))) (by positivity) (fun x => by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc,
        mul_assoc]
      gcongr
      exact norm_Tm_apply_le (by linarith) (fun w => (le_max_left _ _).trans (hk w)) x)
    (A := (lastCoordinateLine F m).restrictScalars ℤ) (fun x hx => by
      change ιg _ (x ᵥ* ((scM _ h.1).val * γ.val)) = _
      have hx' : M • x ∈ lastCoordinateLine F m := nsmul_mem hx _
      rw [← vecMul_vecMul, vecMul_scalarMatrix, ιg_rat, e, realComponent_mul, realComponent_mul, archimedeanRightAction_mul, archimedeanRightAction_mul,
        Tm_apply_eq_smul_of_mem_lineE (s := 1) (fun w j => ?_) hx', one_smul,
        Tm_apply_eq_smul_of_mem_lineE (s := Real.exp (t (Fin.last m))) (fun w j => ?_) hx', map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul, LinearMap.smul_apply]
      · rw [rl_eq_diagonal_exp_of_isArchimedeanDiagonal h0]; by_cases h : Fin.last m = j <;> simp [one_apply, h]
      · change prW w (υ.1.val _ _) = _
        rw [hυ]; by_cases h : Fin.last m = j <;> simp [one_apply, h]) (fg_restrict lastCoordinateLine_fg)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at l2
  exact le_trans l2 (add_le_add l1 le_rfl)
theorem bdd_of_siegel (e2 : E2Siegel F S0) (hn : 1 ≤ n) {f : AdelicGL F S0 (Fin n) → ℂ} (hf : Continuous f)
    (hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, f (γ * a) = f a) (v : Pl F) (H D : ℝ) : ∃ B : ℝ, ∀ a,
    height (ιg (rl a)) n (Lat (loc a)) ≤ H → |deg (ιg (rl a)) (Lat (loc a))| ≤ D → ‖f a‖ ≤ B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ω, Ω, c, hω, hΩ, hu, hS⟩ := e2 (Fin (m + 1))
  obtain ⟨M, _, M0, -, hM⟩ := cpt_Bd (hω.mul hΩ)
  obtain ⟨_, B, -, B1, hB⟩ := cpt_Bd hΩ
  obtain ⟨C1, hC1⟩ := hω.exists_bound_of_continuousOn continuous_logAbsDet₂.continuousOn
  obtain ⟨C2, hC2⟩ := hΩ.exists_bound_of_continuousOn continuous_logAbsDet₂.continuousOn
  set r : ℝ := Nat.cast (finrank ℤ ((lastCoordinateLine F m).restrictScalars ℤ))
  have r0 : 0 < r := Nat.cast_pos.2 finrank_int_lastCoordinateLine_pos
  set d : ℝ := Nat.cast (Fintype.card (InfinitePlace F))
  have d0 : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set T : ℝ := (H + D - deg (ι0 F _) (lastCoordinateLine F m)) / r + Real.log (M * (cE F (m + 1) * B))
  set T' : ℝ := (deg (ι0 F _) (Lat (1 : LocalGLFamily F (m + 1))) -
    ld (rationalToAdelicGL₃ (scM (m + 1) M0)⁻¹ : AdelicGL F S0 _) + D + C1 + C2) / d
  set R : ℝ := |T'| + (m + 1) * (|T| + m * |c|)
  obtain ⟨B', hB'⟩ := ((hω.mul ((isCompact_closedBall (0 : Fin (m + 1) → ℝ) R).image AD_cont)).mul
    hΩ).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B', fun a hH hD => ?_⟩
  obtain ⟨γ, υ, hυ, t, a0, k, hk, h0, ht, e⟩ := hS a
  have bd : Bd (loc (rationalToAdelicGL₃ γ * a)) M := by
    rw [e, loc_mul, loc_mul, loc_AD h0, mul_one, ← loc_mul]
    exact (hM _ (Set.mul_mem_mul hυ hk)).1
  have l := lower γ e bd h0 B1 (fun j => (hu υ hυ _ j (Fin.le_last j)).1) (hB k hk).2 v
  have u : _ ≤ _ - ld (rationalToAdelicGL₃ (scM (m + 1) M0)⁻¹ : AdelicGL F S0 _) - ld (rationalToAdelicGL₃ γ * a) := upper γ a bd
  rw [e, logAbsDet_mul, logAbsDet_mul, ld_eq_card_mul_sum_of_isArchimedeanDiagonal h0] at u
  have h1 : -T ≤ t (Fin.last m) := by
    have : -(t (Fin.last m) + Real.log (M * (cE F (m + 1) * B))) ≤
        (H + D - deg (ι0 F _) (lastCoordinateLine F m)) / r := by rw [le_div_iff₀ r0]; linarith
    linarith
  have h2 : ∑ i, t i ≤ T' := by
    rw [le_div_iff₀ d0]
    linarith [(abs_le.1 hD).1, (abs_le.1 (hC1 υ hυ)).1, (abs_le.1 (hC2 k hk)).1]
  rw [← hΓ _ (mem_ΓL.2 ⟨γ, rfl⟩) a, e]
  refine hB' _ (Set.mul_mem_mul (Set.mul_mem_mul hυ ⟨t, ?_, (eq_AD h0).symm⟩) hk)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  exact chain_bd ht h1 h2
end SymplecticTransfer.GrowthAndConstantTerms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Module MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics CellEstimates.ExpPolynomialsAndLatticeHeights
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def adm (v : Pf F S0) (a : AdelicGL F S0 (Fin n)) : Set (Submodule (𝓞 F) (Fin n → F)) :=
  Set.range fun g => Lat (upd (loc a) v.1 g)
open Classical in
def fL (v : Pf F S0) (f : AdelicGL F S0 (Fin n) → ℂ) (a : AdelicGL F S0 (Fin n))
    (Λ : Submodule (𝓞 F) (Fin n → F)) : ℂ :=
  if h : Λ ∈ adm v a then f (a * (1, localToFiniteAdelicGL₂ v h.choose)) else 0
theorem emb_mul (v : Pf F S0) (a : AdelicGL F S0 (Fin n)) (g y) :
    a * (1, localToFiniteAdelicGL₂ v g) * (1, localToFiniteAdelicGL₂ v y) = a * (1, localToFiniteAdelicGL₂ v (g * y)) := by
  rw [mul_assoc, finitePlaceEmbeddingGL_mul]; simp
variable [NeZero n] {v : Pf F S0} {f : AdelicGL F S0 (Fin n) → ℂ}
theorem fL_lat_upd_eq_apply_mul_embP (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt (1, localToFiniteAdelicGL₂ v k) f = f) (a : AdelicGL F S0 (Fin n)) (g) :
    fL v f a (Lat (upd (loc a) v.1 g)) = f (a * (1, localToFiniteAdelicGL₂ v g)) := by
  have h : Lat (upd (loc a) v.1 g) ∈ adm v a := ⟨g, rfl⟩
  obtain ⟨M, hM, -⟩ := exists_bound_eq_prod_localHeight a
  have := congrFun (hK _ (hM.lattice_update_eq_update_iff.1 h.choose_spec)) (a * (1, localToFiniteAdelicGL₂ v h.choose))
  rw [rt, emb_mul, mul_inv_cancel_left] at this
  rw [fL, dif_pos h, this]
theorem adm_iff (a : AdelicGL F S0 (Fin n)) (Λ Λ' : Submodule (𝓞 F) (Fin n → F))
    (h1 : v.1.asIdeal • Λ' ≤ Λ) (h2 : Λ ≤ Λ') : Λ ∈ adm v a ↔ Λ' ∈ adm v a := by
  constructor
  · rintro ⟨g, rfl⟩
    have e : v.1.asIdeal • Lat (upd (loc a) v.1 (g * sc n v.1)) = Lat (upd (loc a) v.1 g) := by
      rw [smul_Lat, update_update_mul, mul_inv_cancel_right]
    have l : Λ' ≤ Lat (upd (loc a) v.1 (g * sc n v.1)) := by
      intro x hx
      have hx' : x ∈ idealInverseSubmodule v.1.asIdeal (Lat (upd (loc a) v.1 g)) := fun y hy =>
        h1 (Submodule.smul_mem_smul hy hx)
      exact idealInv_smul_lattice_le (e.symm ▸ hx')
    obtain ⟨y, hy⟩ := between (e.trans_le h2) l
    exact ⟨_, by rw [hy, update_update_mul]⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨y, hy⟩ := between h1 h2
    exact ⟨_, by rw [hy, update_update_mul]⟩
theorem hecke_lat (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt (1, localToFiniteAdelicGL₂ v k) f = f) {m : ℕ} {lam : ℂ}
    (h : ∀ a, ∫ g, (HS n v.1 m).indicator (1 : GL (Fin n) (Fv F v.1) → ℂ) g * f (a * (1, localToFiniteAdelicGL₂ v g))
      ∂normalizedHaar _ (IntegralGLSubgroup v.1 (Fin n) : Set (GL (Fin n) (Fv F v.1))) = lam * f a)
    (a : AdelicGL F S0 (Fin n)) : ∀ Λ' ∈ adm v a, lam * fL v f a Λ' =
      ∑ᶠ Λ'' ∈ heckeTerms v.1.asIdeal (Ideal.absNorm v.1.asIdeal) m Λ', fL v f a Λ'' := by
  classical
  rintro _ ⟨g, rfl⟩
  obtain ⟨T, h1, h2, h3⟩ := hecke_sum (isHecke_HS (n := n) (v := v.1) m)
  obtain ⟨M0, hM0, -⟩ := exists_bound_eq_prod_localHeight a
  obtain ⟨M, hM⟩ := hM0.upd (v := v.1) g
  rw [fL_lat_upd_eq_apply_mul_embP hK, ← h, h3 _ fun y k hk => by rw [← emb_mul]; exact congrFun (hK k hk) _]
  rw [← finsum_mem_eq_of_bijOn (s := (T.filter (· ∈ HS n v.1 m) : Set _))
    (f := fun y => f (a * (1, localToFiniteAdelicGL₂ v g) * (1, localToFiniteAdelicGL₂ v y)))
    (fun y => Lat (upd (upd (loc a) v.1 g) v.1 y)) ⟨fun y hy => ?_, fun y hy y' hy' e => ?_,
      fun Λ hΛ => ?_⟩ fun y _ => by rw [update_update_mul, fL_lat_upd_eq_apply_mul_embP hK, emb_mul], finsum_mem_coe_finset,
    Finset.sum_filter]
  · exact Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ HS n v.1 m <;> simp [hy]
  · exact hM.mem_terms.2 (Finset.mem_filter.1 hy).2
  · exact h2 _ (Finset.mem_filter.1 hy).1 _ (Finset.mem_filter.1 hy').1 (hM.lattice_update_eq_update_iff.1 e)
  · obtain ⟨y, rfl⟩ := between hΛ.1 hΛ.2.1
    obtain ⟨t, ht, hk⟩ := h1 y (by simp [hM.mem_terms.1 hΛ])
    have e := hM.lattice_update_eq_update_iff.2 hk
    exact ⟨t, Finset.mem_filter.2 ⟨ht, hM.mem_terms.1 (e ▸ hΛ)⟩, e⟩
theorem sphericalModerateGrowth_of_siegel (hn : 1 ≤ n) (e2 : E2Siegel F S0) : SphericalModerateGrowth F S0 n := by
  intro v f hf hΓ hK hH
  choose lam hlam using fun m => hH _ (isHecke_HS (n := n) (v := v.1) m)
  have fg : ∀ a : AdelicGL F S0 (Fin n), ∀ Λ ∈ adm v a, Λ.FG ∧ finrank (𝓞 F) Λ = n := by
    rintro a _ ⟨g, rfl⟩
    have := lat_fg (a * (1, localToFiniteAdelicGL₂ v g))
    rw [loc_emb] at this
    exact this
  obtain ⟨A, B, h⟩ := lemma52growth (𝓞 F) F (Fin n → F) (ArchimedeanEuclidean F n) n v.1.asIdeal hn v.1.isMaximal
    v.1.ne_bot _ (fun a => ιg (rl a)) (adm v) (fL v f) lam (fun a => isMetric_ιg _)
    (fun a Λ hΛ => ⟨(fg a Λ hΛ).1, (fg a Λ hΛ).2, fun j hj =>
      exists_greatest (isMetric_ιg _) (fg a Λ hΛ).1 (by rwa [(fg a Λ hΛ).2])⟩)
    (fun a Λ Λ' _ => adm_iff a Λ Λ') (fun a Λ hΛ m _ => hecke_lat hK (hlam m) a Λ hΛ) fun H D => by
      obtain ⟨B, hB⟩ := bdd_of_siegel e2 hn hf hΓ v.1 H D
      refine ⟨B, ?_⟩
      rintro a _ ⟨g, rfl⟩ h1 h2
      rw [fL_lat_upd_eq_apply_mul_embP hK]
      exact hB _ (by rwa [rl_mul_one_prod, loc_emb]) (by rwa [rl_mul_one_prod, loc_emb])
  obtain ⟨c, hc⟩ := CellEstimates.MirabolicSeriesAndConstantTerms.lemma52last (𝓞 F) F (Fin n → F) (ArchimedeanEuclidean F n) (ι0 F n) isMetric_ι0 n (Lat 1)
    standardLattice_fg finrank_standardLattice fun j hj => exists_greatest isMetric_ι0 standardLattice_fg (by rwa [finrank_standardLattice])
  set C : ℝ := cE F n * n ^ Fintype.card (InfinitePlace F)
  set A' : ℝ := |A| * (2 * c)
  refine ⟨|B| * Real.exp A' * C ^ A', A', fun a => ?_⟩
  obtain ⟨M, t, hM, t1, ht, e⟩ := exists_Bd a
  have c1 : 1 ≤ cE F n := one_le_auxConstant
  obtain ⟨h1, -, h2⟩ := hc (ιg (rl a)) (FamilyLinearEquiv (rl a)) (cE F n * t) M (Lat (loc a)) (fun _ => rfl)
    (by nlinarith) (norm_Tm_apply_le (by linarith) fun w => (le_max_left _ _).trans (ht w))
    (norm_Tm_apply_le (g := (rl a)⁻¹) (by linarith) fun w => (le_max_right _ _).trans (ht w)) hM.1 (lat_fg a).1
    (lat_fg a).2 (fun _ => hM.of_one) fun _ => hM.to_one
  have h0 := (lemma52lattice (𝓞 F) F (Fin n → F) (ArchimedeanEuclidean F n) _ (isMetric_ιg (rl a)) n _ v.1.isMaximal
    v.1.ne_bot _ (lat_fg a).1 (lat_fg a).2 fun j hj =>
      exists_greatest (isMetric_ιg _) (lat_fg a).1 (by rwa [(lat_fg a).2])).1
  have h3 := h a _ ⟨1, rfl⟩
  beta_reduce at h3
  rw [fL_lat_upd_eq_apply_mul_embP hK, finitePlaceEmbeddingGL_one, familyUpdate_one] at h3
  rw [mul_assoc, e, ← mul_assoc] at h1 h2
  have C0 : 0 < C := mul_pos (by linarith) (pow_pos (by exact_mod_cast hn) _)
  have h4 : A * (height (ιg (rl a)) n (Lat (loc a)) + |deg (ιg (rl a)) (Lat (loc a))|) ≤
      A' + Real.log (C * adelicHeightGL a) * A' :=
    calc _ ≤ |A| * (c * (1 + Real.log (C * adelicHeightGL a)) + c * (1 + Real.log (C * adelicHeightGL a))) :=
          mul_le_mul (le_abs_self _) (add_le_add h1 h2) (add_nonneg h0 (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  calc ‖f a‖ = ‖f (a * (1, 1))‖ := by rw [show ((1, 1) : AdelicGL F S0 (Fin n)) = 1 from rfl, mul_one]
    _ ≤ |B| * Real.exp (A' + Real.log (C * adelicHeightGL a) * A') := h3.trans
        (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (abs_nonneg _))
    _ = _ := by
        rw [Real.exp_add, ← Real.rpow_def_of_pos (mul_pos C0 (adelicHeightGL_pos a)),
          Real.mul_rpow C0.le (adelicHeightGL_pos a).le]; ring
end SymplecticTransfer.GrowthAndConstantTerms
namespace SymplecticTransfer
theorem t52 : SphericalGrowthObligation := fun _ _ _ _ _ n hn e2 => haveI : NeZero n := ⟨by omega⟩; GrowthAndConstantTerms.sphericalModerateGrowth_of_siegel hn e2
theorem familyModerateGrowthObligation_holds : FamilyModerateGrowthObligation := fun _ _ _ _ _ _ hn e7 _ h => GrowthAndConstantTerms.familyModerateGrowth_of_sphericalModerateGrowth hn e7 h
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
theorem tSec : SymplecticTransfer.SectionObligation := fun _ _ _ _ _ _ M hn hc hψ iw =>
  ⟨LA.sectionIntegrandEquivariance_holds M, LA.stSph M iw.2.1, fun 𝔣 => ⟨LA.stFlat iw.2.1 M 𝔣, LA.stOpen M iw.2.1 hc hψ 𝔣,
    LA.localZetaConstantNonzero_holds M iw.2.1 hn hc hψ 𝔣⟩⟩
end SymplecticTransfer
end
end
section
namespace SymplecticTransfer
theorem localZetaObligation_holds : SymplecticTransfer.LocalZetaObligation := fun _ _ _ _ _ _ _ hn hc _ _ hS hM 𝔣 =>
  ⟨LC.stCSd 𝔣, LC.unramifiedIntertwiningFormula_of_gindikinKarpelevich hc hS 𝔣, fun 𝒲 => ⟨LC.localZetaRationality_holds hn hS hM 𝔣 𝒲, LC.zetaIntegralSphericalSection_holds hn hS hM 𝔣 𝒲, LC.unramifiedZetaComputation_of_secAll hn hS 𝒲⟩⟩
end SymplecticTransfer
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ} {D : 𝔣.Z → ℂ}
theorem flat_sum {du} {κ : Type} (s : Finset κ) {f : κ → 𝔣.Z → M.G → 𝔣.Fn} (h : ∀ l, FlatSec M 𝔣 du (f l)) :
    FlatSec M 𝔣 du (∑ l ∈ s, f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact flat_zero _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact flat_add (h i) ih
theorem exL (C : Ctx M 𝒲 Λ θ) (hD : ∀ f, FlatSec M 𝔣 false f →
      ∃ m, ∃ (ρ : Fin m → 𝔣.Z → ℂ), ∃ f', IsIntertwiningExpansion M 𝔣 Λ false f D ρ f') {z} (hz : z ∈ strip _ (1 / 2 - θ)) :
    ∃ L : SectionSpace M 𝔣 false z →ₗ[ℂ] ZetaConvergentSections C.h21 C.wm,
      (∀ x φ φ', φ'.1 = rt x φ.1 → (L φ').1 = rt x (L φ).1) ∧
      ∀ φ f m (ρ : Fin m → 𝔣.Z → ℂ) g, FlatSec M 𝔣 false f → f z = φ.1 → IsIntertwiningExpansion M 𝔣 Λ false f D ρ g →
        (L φ).1 = ∑ l, ρ l z • wh M 𝔣 Λ true z (g l z) := by
  choose E hE hE' using fun φ : SectionSpace M 𝔣 false z => (C.fl.2.2.2.1 false z φ.1 (mem_sectionSpace.1 φ.2)).2
  have ex : ∀ f, FlatSec M 𝔣 false f → ∃ G, IsNormalizedIntertwinedWhittaker M Λ false f D G ∧
      (fun x a => G z x (signedDualTwist true a)) ∈ ZetaConvergentSections C.h21 C.wm := fun f hf => by
    obtain ⟨m, ρ, g, hM⟩ := hD f hf
    refine ⟨_, C.isG hM, ?_⟩
    rw [whittakerLinearCombination_eq_sum]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (C.ns (du := true) (hM.2.2.1 l).2 hz)
  choose G hG hN using fun φ => ex _ (hE φ)
  have key : ∀ φ f G', FlatSec M 𝔣 false f → f z = φ.1 → IsNormalizedIntertwinedWhittaker M Λ false f D G' → G φ = G' :=
    fun φ f G' hf e h => by
      rw [C.fl.2.2.2.2.1 false f (E φ) z hf (hE φ) (e.trans (hE' φ).symm)] at h
      exact (hG φ).uniq h
  refine ⟨{ toFun := fun φ => ⟨fun x a => G φ z x (signedDualTwist true a), hN φ⟩
            map_add' := fun φ φ' => Subtype.ext ?_
            map_smul' := fun c φ => Subtype.ext ?_ }, fun x φ φ' e => ?_, fun φ f m ρ g hf e h => ?_⟩
  · simp only [key (φ + φ') _ _ (flat_add (hE φ) (hE φ')) (by simp [hE']) ((hG φ).add (hG φ'))]; rfl
  · simp only [key (c • φ) _ _ (flat_smul (hE φ) c) (by simp [hE']) ((hG φ).smul (Laurent.const c))]; rfl
  · obtain ⟨k, r, f', h1, h2⟩ := (C.fl.2.2.2.2.2.1 false _ (hE φ)).2 x
    choose G' hl _ using fun l => ex _ (h1 l).2
    have a1 := IsNormalizedIntertwinedWhittaker.sum Finset.univ (f := fun l z => r l z • f' l z) (G := fun l z => r l z • G' l z) fun l => (hl l).smul (h1 l).1
    have a2 := IsNormalizedIntertwinedWhittaker.sum Finset.univ (f := fun l => r l z • f' l) (G := fun l w => r l z • G' l w) fun l => (hl l).smul (Laurent.const (r l z))
    have e1 : (∑ l, fun z => r l z • f' l z) = fun z => rt x (E φ z) := by
      funext w; rw [h2, Finset.sum_apply]
    rw [e1] at a1
    have b1 := congrFun (((hG φ).rt x).uniq a1) z
    have b2 := congrFun (key φ' _ _ (flat_sum _ fun l => flat_smul (h1 l).2 (r l z))
      (by rw [e, ← hE' φ, h2, Finset.sum_apply]; rfl) a2) z
    rw [Finset.sum_apply] at b1 b2
    change (fun y a => G φ' z y (signedDualTwist true a)) = fun y a => rt x (G φ z) y (signedDualTwist true a)
    rw [b1, b2]
  · change (fun y a => G φ z y (signedDualTwist true a)) = _
    rw [key φ f _ hf e (C.isG h), whittakerLinearCombination_eq_sum]
theorem cross_pt (C : Ctx M 𝒲 Λ θ) (hI : IwasawaDecompositionMeasure n v) (hD : ∀ f, FlatSec M 𝔣 false f →
      ∃ m, ∃ (ρ : Fin m → 𝔣.Z → ℂ), ∃ f', IsIntertwiningExpansion M 𝔣 Λ false f D ρ f') {z} (hz : z ∈ strip _ (1 / 2 - θ))
    (hS : ∀ T : Fin 2 → (𝒲 →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] SectionSpace M 𝔣 false z →ₗ[ℂ] ℂ),
      (∀ j (x : M.G) W W' Φ f f', W'.1 = rt (M.pr x) W.1 → f'.1 = rt x f.1 →
        T j W' (M.ω x Φ) f' = T j W Φ f) → ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • T j = 0) {W W'} (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) (Φ Φ') {f f' m m'} {ρ : Fin m → 𝔣.Z → ℂ}
    {ρ' : Fin m' → 𝔣.Z → ℂ} {g g'} (hf : FlatSec M 𝔣 false f) (hf' : FlatSec M 𝔣 false f')
    (h : IsIntertwiningExpansion M 𝔣 Λ false f D ρ g) (h' : IsIntertwiningExpansion M 𝔣 Λ false f' D ρ' g') :
    VectorSectionZeta M 𝔣 Λ false W Φ f z * ∑ l, ρ' l z * VectorSectionZeta M 𝔣 Λ true W' Φ' (g' l) z =
      VectorSectionZeta M 𝔣 Λ false W' Φ' f' z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z := by
  obtain ⟨L1, l1, l2⟩ := exL C hD hz
  let L0 : SectionSpace M 𝔣 false z →ₗ[ℂ] ZetaConvergentSections C.h21 C.wm :=
    { toFun := fun φ => ⟨wh M 𝔣 Λ false z φ.1, by
        obtain ⟨f, hf, e⟩ := (C.fl.2.2.2.1 false z φ.1 (mem_sectionSpace.1 φ.2)).2
        rw [← e]; exact C.ns hf hz⟩
      map_add' := fun φ φ' => Subtype.ext (by funext x a; simp [wh, rightTranslate_add])
      map_smul' := fun c φ => Subtype.ext (by funext x a; simp [wh, rightTranslate_smul]) }
  let L : Fin 2 → SectionSpace M 𝔣 false z →ₗ[ℂ] ZetaConvergentSections C.h21 C.wm := ![L0, L1]
  have hL : ∀ j x φ φ', φ'.1 = rt x φ.1 → (L j φ').1 = rt x (L j φ).1 := by
    refine Fin.forall_fin_two.2 ⟨fun x φ φ' e => ?_, l1⟩
    change wh M 𝔣 Λ false z φ'.1 = _
    rw [e]; rfl
  obtain ⟨c, hc, e⟩ := hS
    (fun j => (ZetaTrilinearForm C.h21 C.wm).compr₂ (LinearMap.lcomp ℂ ℂ (L j))) fun j x W W' Φ φ φ' e1 e2 => by
      change Zeta M W'.1 _ (L j φ').1 = Zeta M W.1 _ (L j φ).1
      rw [e1, hL j x φ φ' e2, Zeta_inv C.h21 C.wm hI W.2 Φ (L j φ).2]
  have ev : ∀ {W} (_ : W ∈ 𝒲) Φ {f m} {ρ : Fin m → 𝔣.Z → ℂ} {g}, FlatSec M 𝔣 false f →
      IsIntertwiningExpansion M 𝔣 Λ false f D ρ g → c 0 * VectorSectionZeta M 𝔣 Λ false W Φ f z +
        c 1 * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z = 0 := fun {W} hW Φ {f m ρ g} hf h => by
    have := congrArg (fun T => T ⟨W, hW⟩ Φ ⟨f z, mem_sectionSpace.2 (hf.1 z)⟩) e
    rw [Fin.sum_univ_two] at this
    change c 0 * VectorSectionZeta M 𝔣 Λ false W Φ f z + c 1 * Zeta M W Φ (L1 _).1 = 0 at this
    rwa [l2 _ f m ρ g hf rfl h, C.zeta_sum_smul_whittaker (du := true) (fun l => (h.2.2.1 l).2) hW Φ hz] at this
  have e1 := ev hW Φ hf h
  have e2 := ev hW' Φ' hf' h'
  by_cases h0 : c 0 = 0
  · have h1 : c 1 ≠ 0 := fun h1 => hc (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    refine mul_left_cancel₀ h1 ?_
    linear_combination VectorSectionZeta M 𝔣 Λ false W Φ f z * e2 - VectorSectionZeta M 𝔣 Λ false W' Φ' f' z * e1
  · refine mul_left_cancel₀ h0 ?_
    linear_combination (∑ l, ρ' l z * VectorSectionZeta M 𝔣 Λ true W' Φ' (g' l) z) * e1 -
      (∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z) * e2
theorem line_zero {σ : Type} [Fintype σ] {q η : ℝ} {G : (σ → ℂ) → ℂ} (hq : 1 < q) (hG : Laurent q G) (hη : 0 < η)
    {S : Set ℝ} (hS : S.Countable) {z : σ → ℂ} (h : ∀ s : ℝ, s ∉ S → |s| < η → G (fun i => z i + s) = 0) :
    G z = 0 := by
  have c : Continuous fun s : ℝ => G (fun i => z i + s) := (hG.cont hq).comp (by fun_prop)
  have := (isClosed_eq c continuous_const).closure_subset_iff.2 (fun s hs => h s hs.2 (by simpa using hs.1))
    ((hS.dense_compl ℝ).open_subset_closure_inter Metric.isOpen_ball (Metric.mem_ball_self (x := (0 : ℝ)) hη))
  simpa using this
theorem localGammaFactorStatement_of_iwasawa (hI : IwasawaDecompositionMeasure n v) (hS : SecAll M) (hZ : LocalZetaProperties M) (𝔣 : Fam n v) (𝒲) : LocalGammaFactorStatement M 𝔣 𝒲 := by
  intro θ h0 hθ hW hE hA hE' hK hR h2 hir hsun Λ hΛ
  have hq := one_lt_residueCard₇ v
  have C : Ctx M 𝒲 Λ θ := ⟨hS.1, (hS.2.2 𝔣).1, hW, hΛ, hθ, hR,
    ((hZ 𝔣).2.2 𝒲).1 θ h0 hW hE hA hE' Λ hΛ⟩
  have hb := (hS.2.2 𝔣).2.2 𝒲 hW hK Λ hΛ
  have hη : 0 < 1 / 2 - θ := by linarith
  obtain ⟨D, hD⟩ := hR Λ hΛ false
  obtain ⟨W₀, hW₀, Φ₀, f₀, c₀, hf₀, hc₀, e₀⟩ := hb false 0
  obtain ⟨m₀, ρ₀, g₀, hM₀⟩ := hD f₀ hf₀
  have lD := hM₀.1
  have nD := hM₀.2.1
  obtain ⟨P₀, Q₀, lP₀, lQ₀, nQ₀, E₀, N₀⟩ := C.pq hf₀ hW₀ Φ₀
  obtain ⟨R₀, S₀, lR₀, lS₀, nS₀, E₀'⟩ := C.pqS (du := true) Finset.univ hM₀.2.2.1 hW₀ Φ₀
  have nP : P₀ ≠ 0 := fun h => by obtain ⟨s, hs⟩ := N₀ 0 c₀ hc₀ e₀; exact hs (congrFun h _)
  obtain ⟨a, b, la, lb, eab, red⟩ := reduce hq (lR₀.mul lQ₀) ((lD.mul lP₀).mul lS₀)
    (lne hq (lD.mul lP₀) lS₀ (lne hq lD lP₀ (ne_zero_of_nonzeroOnDiagonalLines nD) nP) (ne_zero_of_nonzeroOnDiagonalLines nS₀))
  have fe1 : ∀ W ∈ 𝒲, ∀ Φ f m (ρ : Fin m → 𝔣.Z → ℂ) g, FlatSec M 𝔣 false f → IsIntertwiningExpansion M 𝔣 Λ false f D ρ g →
      ∀ z ∈ strip _ (1 / 2 - θ), b z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z =
        a z * D z * VectorSectionZeta M 𝔣 Λ false W Φ f z := by
    intro W hW Φ f m ρ g hf hM
    obtain ⟨P, Q, lP, lQ, -, E, -⟩ := C.pq hf hW Φ
    obtain ⟨R, S, lR, lS, -, E'⟩ := C.pqS (du := true) Finset.univ hM.2.2.1 hW Φ
    have lG := lsub ((lP₀.mul lR).mul (lQ.mul lS₀)) ((lP.mul lR₀).mul (lQ₀.mul lS))
    have := hir _ lG fun z hz _ => by
      obtain ⟨T, hT, hs⟩ := hsun 𝒲 C.wm z
      refine line_zero hq lG hη hT fun s h1 h2 => ?_
      have hz' : (fun i => z i + s) ∈ strip _ (1 / 2 - θ) := fun i => by simpa [hz i] using h2
      have := cross_pt C hI hD hz' (hs s h1) hW₀ hW Φ₀ Φ hf₀ hf hM₀ hM
      generalize (fun i => z i + s) = z at hz' this ⊢
      rw [← (E z hz').2, ← (E' z hz').2, ← (E₀ z hz').2, ← (E₀' z hz').2]
      linear_combination Q z * S z * Q₀ z * S₀ z * this
    refine cancel hq (lP₀.mul lS₀) (lne hq lP₀ lS₀ nP (ne_zero_of_nonzeroOnDiagonalLines nS₀)) (strip_open _)
      ((C.rcS (du := true) hM.2.2.1 hW Φ).mulL hq lb).1 ((C.rc hf hW Φ).mulL hq (la.mul lD)).1 fun z hz => ?_
    have t := congrFun this z
    simp only [Pi.zero_apply] at t
    rw [← (E z hz).2, ← (E' z hz).2] at t
    refine mul_left_cancel₀ (mul_ne_zero (E z hz).1 (E' z hz).1) ?_
    linear_combination b z * t - Q z * S z * VectorSectionZeta M 𝔣 Λ false W Φ f z * eab z
  have fe : GammaFunctionalEquation M 𝒲 Λ a b (1 / 2 - θ) := by
    intro W hW Φ f D' m' ρ' g' hf hM'
    obtain ⟨m, ρ, g, hM⟩ := hD f hf
    have u := ((C.isG hM).den hM'.1).uniq (by simpa only [mul_comm] using (C.isG hM').den lD)
    refine cancel hq lD (ne_zero_of_nonzeroOnDiagonalLines nD) (strip_open _) ((C.rcS (du := true) hM'.2.2.1 hW Φ).mulL hq lb).1
      ((C.rc hf hW Φ).mulL hq (la.mul hM'.1)).1 fun z hz => ?_
    have e : D' z • (fun x a => WhittakerLinearCombination Λ ρ g z x (signedDualTwist true a)) = D z • fun x a => WhittakerLinearCombination Λ ρ' g' z x (signedDualTwist true a) := by
      funext x y; exact congrFun (congrFun (congrFun u z) x) _
    have e2 := congrArg (Zeta M W Φ) e
    rw [Zeta_smul, Zeta_smul, whittakerLinearCombination_eq_sum, whittakerLinearCombination_eq_sum, C.zeta_sum_smul_whittaker (du := true) (fun l => (hM.2.2.1 l).2) hW Φ hz,
      C.zeta_sum_smul_whittaker (du := true) (fun l => (hM'.2.2.1 l).2) hW Φ hz] at e2
    linear_combination D' z * fe1 W hW Φ f m ρ g hf hM z hz - b z * e2
  refine ⟨a, b, la, lb, fun z₀ => ?_, fun z₀ => ?_, _, hη, fe⟩
  · obtain ⟨W, hW, Φ, f, c, hf, hc, e⟩ := hb true z₀
    obtain ⟨a₀, b₀, la₀, lb₀, na₀, -, hI2⟩ := h2 Λ hΛ true
    obtain ⟨D', hD'⟩ := hR Λ hΛ true
    obtain ⟨m, ρ, g, hM⟩ := hD' f hf
    obtain ⟨P, Q, lP, lQ, -, E, N⟩ := C.pq hf hW Φ
    obtain ⟨R, S, lR, lS, nS, E'⟩ := C.pqS (du := false) Finset.univ hM.2.2.1 hW Φ
    have lA := ((la₀.mul hM.1).mul lP).mul lS
    have lB := (lb₀.mul lR).mul lQ
    obtain ⟨s, hs⟩ := NonzeroOnDiagonalLineThrough.mul hq ((la₀.mul hM.1).mul lP) lS (NonzeroOnDiagonalLineThrough.mul hq (la₀.mul hM.1) lP
      (nonzeroOnDiagonalLines_mul hq la₀ hM.1 na₀ hM.2.1 z₀) (N z₀ c hc e)) (nS z₀)
    refine ⟨s, (red _ _ lA lB (laurent_eq_of_eqOn_open hq (la.mul lB) (lb.mul lA) (strip_open _) (strip_ne hη)
      fun z hz => ?_) _).1 hs⟩
    rw [← (E z hz).2, ← (E' z hz).2]
    linear_combination Q z * S z * dualFE C la lb la₀ lb₀ fe hI2 hW Φ hf hM z (by rwa [min_self])
  · obtain ⟨W, hW, Φ, f, c, hf, hc, e⟩ := hb false z₀
    obtain ⟨m, ρ, g, hM⟩ := hD f hf
    obtain ⟨P, Q, lP, lQ, -, E, N⟩ := C.pq hf hW Φ
    obtain ⟨R, S, lR, lS, nS, E'⟩ := C.pqS (du := true) Finset.univ hM.2.2.1 hW Φ
    have lB := (lD.mul lP).mul lS
    obtain ⟨s, hs⟩ := NonzeroOnDiagonalLineThrough.mul hq (lD.mul lP) lS (NonzeroOnDiagonalLineThrough.mul hq lD lP (nD z₀) (N z₀ c hc e)) (nS z₀)
    refine ⟨s, (red _ _ (lR.mul lQ) lB (laurent_eq_of_eqOn_open hq (la.mul lB) (lb.mul (lR.mul lQ)) (strip_open _)
      (strip_ne hη) fun z hz => ?_) _).2 hs⟩
    rw [← (E z hz).2, ← (E' z hz).2]
    linear_combination -Q z * S z * fe1 W hW Φ f m ρ g hf hM z hz
end SymplecticTransfer.LocalZetaIntegrals
theorem SymplecticTransfer.t24 : SymplecticTransfer.GammaFactorObligation := fun _ _ _ _ _ _ _ _ _ _ hI hS hZ 𝔣 𝒲 => SymplecticTransfer.LocalZetaIntegrals.localGammaFactorStatement_of_iwasawa hI hS hZ 𝔣 𝒲
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

theorem good_pack (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (h33 : UnramifiedSectionNormalisation ψ m σ0 ℒ M)
    (hΛ : 𝔣.Jac (ψ.loc v) Λ) (hG : 𝔣.Good (ψ.loc v)) {cn cd} (h31 : HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd)
    (hc : ∀ χ, 𝔣.IsSat χ → ∀ z, cn z = iSym (𝔣.y χ z) 1 ∧
      cd z = iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹) {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0)
    (ha : Antitone fun i => (z i).re) : ∃ (W0 : GL (Fin n) (Fv F v.1) → ℂ) (ℓA ℓB : ℂ → ℂ), IsNormalizedSphericalGL W0 ∧
      W0 ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z ∧ 𝔣.FamilyWhittakerModel (ψ.loc v) z ≤ Submodule.span ℂ (Set.range fun a => rt a W0) ∧
      (∀ W ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z, IsNormalizedSphericalGL W → W = W0) ∧ IsNormalisingFactor (qv v.1) b0 n 1 ℓA ∧ IsNormalisingFactor (qv v.1) b0 n (-1) ℓB ∧
      ∀ a, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
        IsLocalSectionData b0 m σ0 ℒ c z ℓA ℓB 1 (rt a W0) fA fB ‖a.val.det‖ (a = 1) ∧
        (a = 1 → SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB) := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have q := one_lt_residueCard₇ v.1
  have qc : (qv v.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v.1
  obtain ⟨sph, hS⟩ := (L v).1.2.1 hG.1
  obtain ⟨⟨χ, hχ, hχ1⟩, ξ, hξ, hK, h0, hl, hf⟩ := hS 𝔣 hG.2 J.2.1
  choose f hf hf1 using hf
  obtain ⟨⟨c0, e, hc0, hW⟩, hsp⟩ := J.2.2.2.2.1 hG χ hχ Λ hΛ ξ hξ hK h0
  choose W' hW' hΛW using hW
  obtain ⟨cs1, cs2⟩ := ((L v).2.2.1 𝔣).1 hG.1 I.2.2.1
  have sW := fun z => cs1 _ _ (y_ne hχ1 z) (hW' z)
  have sD : ∀ z, IsNormalizedSphericalGL (dualWhittaker₂ (W' z)) := fun z => (cs1 _ _ (fun i => inv_ne_zero (y_ne hχ1 z i)) (sW z).2).1
  have tw := (cs2 χ W' (fun i => norm_pos_iff.1 (by rw [hχ1]; exact one_pos)) hW').2
  obtain ⟨κ0, hκ, hk⟩ : ∃ κ0 : ℂ, κ0 ≠ 0 ∧ ∀ a, Λ z (rt a (ξ z)) = κ0 * W' z a :=
    ⟨_, mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun i _ => by
      simp [Complex.cpow_eq_zero_iff, qc])) (cs_ne hχ1 ha), hΛW z⟩
  have hks : ∀ (s : ℂ) a, Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)) =
      κ0 * W' (fun i => z i + s) a := fun s a => by rw [flat_line hF hΛ hξ, hk, tw]; ring
  have sT : ∀ du z, ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k (fun a => W' z (signedDualTwist du a)) = fun a => W' z (signedDualTwist du a) :=
    fun du z => by cases du; exacts [(sW z).1.2, (sD z).2]
  choose g hg hgu using fun du z => sph 0 _ (sT du z)
  have hwh : ∀ du (s : ℂ), wh (M v) 𝔣 Λ du (fun i => z i + s) (f du fun i => z i + s) =
      κ0 • g du fun i => z i + s := fun du s => by
    rw [← hgu du _ (κ0⁻¹ • wh (M v) 𝔣 Λ du (fun i => z i + s) (f du fun i => z i + s))
      ⟨((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hf du).1 _)).1.smul _, ?_, fun x k => ?_⟩,
      smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · funext a
      simp only [Pi.smul_apply, wh, (hf1 du _).1, hks, smul_eq_mul, inv_mul_cancel_left₀ hκ]
    · funext a
      simp only [Pi.smul_apply, wh, (hf1 du _).2]
  have m0 : W' z ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z := (mem_whittakerModel_iff hΛ).2 ⟨κ0⁻¹ • ξ z, Submodule.smul_mem _ _ (hξ.1 z),
    funext fun a => by rw [rightTranslate_smul, map_smul, hk, smul_eq_mul, inv_mul_cancel_left₀ hκ]⟩
  obtain rfl : cn = fun z => iSym (𝔣.y χ z) 1 := funext fun z => (hc χ hχ z).1
  obtain rfl : cd = fun z => iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ := funext fun z => (hc χ hχ z).2
  have H := h33 c v 𝔣 Λ χ hΛ hG hχ h31 W' (g false) (g true) fun z => ⟨hW' z, hg false z, hg true z⟩
  refine ⟨W' z, fun s => (iSym (𝔣.y χ fun i => z i + s) (qv v.1 : ℂ)⁻¹)⁻¹,
    fun s => (iSym (fun j => (𝔣.y χ (fun i => z i + s) j)⁻¹) (qv v.1 : ℂ)⁻¹)⁻¹, (sW z).1, m0,
    fun W hW => ?_, fun W hW hs => ?_, isNormalisingFactor_inv_iSym 1 (y_diff χ z) fun s hs i => ?_,
    isNormalisingFactor_inv_iSym (-1) (fun i => (y_diff χ z i).inv fun s => y_ne hχ1 _ i) fun s hs i => ?_, fun a => ?_⟩
  · obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 hW
    rw [← hsp z ha] at hη
    clear hW
    induction hη using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, rfl⟩ := h
      have : (fun a => Λ z (rt a (rt b (ξ z)))) = κ0 • rt b (W' z) := funext fun a => by
        rw [rightTranslate_rightTranslate, hk]; rfl
      exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    | zero => simp only [translate_eq_zero_iff.2 rfl, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => simp only [rightTranslate_add, map_add]; exact add_mem hx hy
    | smul c x _ hx => simp only [rightTranslate_smul, map_smul]; exact Submodule.smul_mem _ c hx
  · obtain ⟨d, hd⟩ := sph_line hΛ (hl z) hW hs
    have := hd 1
    rw [hs.1, hk, (sW z).1.1, mul_one] at this
    funext a
    rw [hd, hk, ← mul_assoc, ← this, one_mul]
  · rw [norm_y hχ1, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le q.le (neg_le_neg (one_lt_re_add_of_abs_re_le hz (by simpa using hs) _).le)
  · rw [norm_inv, norm_y hχ1, ← Real.rpow_neg_one (qv v.1), ← Real.rpow_neg (residueCard_pos₃ _).le, neg_neg]
    exact Real.rpow_le_rpow_of_exponent_le q.le (posB hz (by simpa using hs) _).le
  obtain ⟨x, d, hx, h1⟩ : ∃ (x : (M v).G) (d : ℂ), (∀ z, d • g false z x = rt a (W' z)) ∧
      (a = 1 → x = 1 ∧ d = 1) := by
    by_cases h : a = 1
    · exact ⟨1, 1, fun z => by rw [one_smul, (hg false z).2.1, h]; funext b; simp [rt, signedDualTwist], fun _ => ⟨rfl, rfl⟩⟩
    · refine ⟨(M v).mt a * (M v).nt 0 * 1, ((M v).γψ a.val.det * (‖a.val.det‖ : ℂ) ^ ((0 : ℂ) + (n + 1) / 2))⁻¹,
        fun z => ?_, fun h' => (h h').elim⟩
      rw [(hg false z).1.2.2.1, smul_smul, inv_mul_cancel₀, one_smul, (hg false z).2.1]; rfl
      exact mul_ne_zero (LA.γ_ne _ a) (by simp [Complex.cpow_eq_zero_iff, LA.det_ne])
  obtain ⟨hA, zA⟩ := transl I L hΛ hz false (hf false) hκ (hwh false) x d
  obtain ⟨hB, zB⟩ := transl I L hΛ hz true (hf true) hκ (hwh true) x d
  refine ⟨_, _, ⟨LA.norm_det_pos₂ a, hA, hB, fun s _ => ?_, fun σ 𝒲 t1 t2 W hW Φ => ?_⟩, fun h => ?_⟩
  · funext b
    have := congrFun (hx fun i => z i + s) b
    have n0 : ((‖b.val.det‖ : ℝ) : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, LA.det_ne]
    simp only [Pi.smul_apply, rt, tw, LA.cpow_det_mul] at this
    simp only [untwistByDetPower, Pi.smul_apply, rt, one_mul, this, sg, Bool.false_eq_true, if_false, Int.cast_one,
      Complex.cpow_neg, Pi.one_apply, smul_eq_mul]
    field_simp
  · obtain ⟨R, hR, HR⟩ := H σ 𝒲 t1 t2 _ ((t2.1 v).1.1 ((M v).pr x)⁻¹ W hW) ((M v).ω x⁻¹ Φ)
    refine ⟨fun s => d * R fun i => z i + s, line q ((LocalFactorsTheory.Laurent.const d).mul hR) z,
      fun h hs hΦ => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h1 h
      simp only [map_one, inv_one, rightTranslate_one₃, Module.End.one_apply] at HR
      simp only [one_mul]
      exact R_one I L hG hχ hχ1 (fun z => ⟨hW' z, hg false z⟩) t1 t2 hW hs hΦ hz (line_ent q hR z).1
        fun s hs => (HR _).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i]
    · rw [zA σ 𝒲 t1 t2 W hW Φ s (by simpa [sg] using hs), add_half_add_funext]
      linear_combination d * (HR fun i => z i + s).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i]
    · rw [zB σ 𝒲 t1 t2 W hW Φ s (by simpa [sg] using hs), add_half_add_funext, half_sub_sub_funext]
      have := (HR fun i => z i + s).2 fun i => by linarith [posB hz hs i]
      rw [gD] at this
      linear_combination d * this
  · obtain ⟨rfl, rfl⟩ := h1 h
    have val : ∀ du (s : ℂ) k, untwistByDetPower (sg du * s) ((1 : ℂ) • rt 1 (g du fun i => z i + s)) ((M v).s k) =
        fun a => W' z (signedDualTwist du a) := fun du s k => by
      funext b
      have := (hg du fun i => z i + s).2.2 1 k
      rw [one_mul, (hg du _).2.1] at this
      simp only [untwistByDetPower, one_smul, rightTranslate_one₃, this, tw, ← mul_assoc, norm_det_cpow_mul_norm_det_twd_cpow, one_mul]
    refine ⟨⟨_, (sW z).1, WBd_of_isCasselmanShalika I.2.1 (hW' z) _ (norm_y hχ1 z) fun i => hz _, fun s _ k => val false s k⟩,
      _, sD z, WBd_of_isCasselmanShalika I.2.1 (sW z).2 (fun i => -(z (𝔣.β.blk i)).re) (fun i => ?_) fun i => ?_,
      fun s _ k => val true s k⟩
    · rw [norm_inv, norm_y hχ1, ← Real.rpow_neg (residueCard_pos₃ _).le]
    · rw [abs_neg]; exact hz _
end SymplecticTransfer.LF
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

theorem ae_odd (ψ : GlobalAddCharacter F S0) : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 2 two_ne_zero))]
    with v h1 h2
  refine ⟨?_, h1⟩
  have : ‖toV v.1 (2 : F)‖ = 1 := h2
  rwa [map_ofNat] at this
def XX (φ : Datum F S0 n b0) (ψ : GlobalAddCharacter F S0) (T : Finset (Pf F S0)) (W0 : LocalFunctionFamily₅ S0 n) : Set (LocalFunctionFamily₅ S0 n) :=
  {ξ | (∀ v ∈ T, ξ v ∈ φ.P ψ v) ∧ ∃ a : ∀ v : Pf F S0, GL (Fin n) (Fv F v.1),
    (∀ v ∉ T, ξ v = rt (a v) (W0 v)) ∧ ∀ᶠ v in cofinite, a v = 1}
theorem span_pureTensors_eq_finitePart (φ : Datum F S0 n b0) (T : Finset (Pf F S0)) (W0 : LocalFunctionFamily₅ S0 n)
    (h : ∀ v ∉ T, IsNormalizedSphericalGL (W0 v) ∧ W0 v ∈ φ.P ψ v ∧
      φ.P ψ v ≤ Submodule.span ℂ (Set.range fun a => rt a (W0 v)) ∧ ∀ W ∈ φ.P ψ v, IsNormalizedSphericalGL W → W = W0 v) :
    Submodule.span ℂ (whittakerEulerProduct '' XX φ ψ T W0) = φ.Pif ψ := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨ξ, ⟨h1, a, h2, h3⟩, rfl⟩
    refine Datum.Pure.mem ⟨fun v => ?_, ?_⟩
    · by_cases hv : v ∈ T
      · exact h1 v hv
      · rw [h2 v hv]; exact Fam.rInv_whittakerModel _ _ _ _ (h v hv).2.1
    · filter_upwards [h3, T.eventually_cofinite_notMem] with v a1 hv
      rw [h2 v hv, a1, rightTranslate_one₃]; exact (h v hv).1
  have key : ∀ (E : Finset (Pf F S0)) (W : LocalFunctionFamily₅ S0 n), φ.Pure ψ W →
      (∀ v ∉ T, v ∉ E → ∃ a, W v = rt a (W0 v)) → whittakerEulerProduct W ∈ Submodule.span ℂ (whittakerEulerProduct '' XX φ ψ T W0) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro W hW ha
      have : ∀ v, ∃ a, (v ∉ T → W v = rt a (W0 v)) ∧ (v ∉ T → W v = W0 v → a = 1) := fun v => by
        by_cases hv : v ∈ T
        · exact ⟨1, fun h => (h hv).elim, fun _ _ => rfl⟩
        by_cases e : W v = W0 v
        · exact ⟨1, fun _ => by rw [rightTranslate_one₃, e], fun _ _ => rfl⟩
        · obtain ⟨a, h⟩ := ha v hv (by simp)
          exact ⟨a, fun _ => h, fun _ h => (e h).elim⟩
      choose a h1 h2 using this
      refine Submodule.subset_span ⟨W, ⟨fun v _ => hW.1 v, a, h1, ?_⟩, rfl⟩
      filter_upwards [hW.2, T.eventually_cofinite_notMem] with v s hv
      exact h2 v hv ((h v hv).2.2.2 _ (hW.1 v) s)
    | insert v E _ ih =>
      intro W hW ha
      by_cases hv : v ∈ T
      · exact ih W hW fun w hw hE => ha w hw (by
          rw [Finset.mem_insert, not_or]; exact ⟨fun e => hw (e ▸ hv), hE⟩)
      rw [← tensorExtendAtPlace_self hW.2 v]
      refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (tensorExtendAtPlace W v) _)).2 ?_
        ((h v hv).2.2.1 (hW.1 v)))
      rintro _ ⟨a, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [tensorExtendAtPlace_eq_pureTensor_update hW.2]
      refine ih _ (hW.update v (Fam.rInv_whittakerModel _ _ _ _ (h v hv).2.1)) fun w hw hE => ?_
      by_cases e : w = v
      · subst e; exact ⟨a, by simp⟩
      · rw [Function.update_of_ne e]
        exact ha w hw (by rw [Finset.mem_insert, not_or]; exact ⟨e, hE⟩)
  rw [Datum.Pif_eq, Submodule.span_le]
  rintro _ ⟨W, hW, rfl⟩
  refine key (eventually_cofinite.1 hW.2).toFinset W hW fun v hv hE => ⟨1, ?_⟩
  rw [rightTranslate_one₃]
  exact (h v hv).2.2.2 _ (hW.1 v) (by simpa using hE)
theorem symFac {T : Finset (Pf F S0)} {sg : ℤ} {ℓ : Pf F S0 → ℂ → ℂ} (h1 : ∀ v ∈ T, ℓ v = 1)
    (h2 : ∀ v ∉ T, IsNormalisingFactor (qv v.1) b0 n sg (ℓ v)) : SymFac T b0 sg ℓ := by
  refine ⟨h1, fun v => ?_, (1 + (1 + 1) ^ n) ^ n, fun v s hs => ?_⟩ <;> by_cases hv : v ∈ T
  · rw [h1 v hv]; exact differentiableOn_const 1
  · exact (h2 v hv).1
  · have := residueCard_pos₃ v.1
    rw [h1 v hv]; exact ⟨one_ne_zero, by simp only [Pi.one_apply, sub_self, norm_zero]; positivity⟩
  · exact (h2 v hv).2 s hs
end SymplecticTransfer.LF
namespace SymplecticTransfer
open LF AdelicSymplecticBasics
theorem tAdm : AdmissibleSectionObligation := by
  classical
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M _ I _ L h31 ha hd he b0 φ
  obtain ⟨c, S, hc, H⟩ := h31 he
  have gd : ∀ᶠ v in cofinite, (φ.fam v).Good (ψ.loc v) := (ae_odd ψ).and φ.unr
  obtain ⟨v2, -⟩ := exists_two_places_distinct_residue_char gd
  let T : Finset (Pf F S0) := insert v2 (S ∪ (eventually_cofinite.1 gd).toFinset)
  have hT : ∀ v ∉ T, v ≠ v2 ∧ v ∉ S ∧ (φ.fam v).Good (ψ.loc v) := fun v hv => by simpa [T] using hv
  have loc : ∀ v, ∃ (p ℓA ℓB : ℂ → ℂ) (W0 : GL (Fin n) (Fv F v.1) → ℂ),
      (LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ (v ∉ T → p = 1)) ∧
      (v ∈ T → ℓA = 1 ∧ ℓB = 1 ∧ ∀ ξ ∈ φ.P ψ v, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
        IsLocalSectionData b0 m σ0 ℒ c (φ.z v) ℓA ℓB p ξ fA fB 1 False ∧
        ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β) ∧
      (v ∉ T → (IsNormalizedSphericalGL W0 ∧ W0 ∈ φ.P ψ v ∧ φ.P ψ v ≤ Submodule.span ℂ (Set.range fun a => rt a W0) ∧
        ∀ W ∈ φ.P ψ v, IsNormalizedSphericalGL W → W = W0) ∧ IsNormalisingFactor (qv v.1) b0 n 1 ℓA ∧ IsNormalisingFactor (qv v.1) b0 n (-1) ℓB ∧
        ∀ a, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
          IsLocalSectionData b0 m σ0 ℒ c (φ.z v) ℓA ℓB p (rt a W0) fA fB ‖a.val.det‖ (a = 1) ∧
          (a = 1 → SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB)) := fun v => by
    obtain ⟨Λ, hΛ⟩ := ((I.2.2.2.2.2 v).2 (φ.fam v)).1
    obtain ⟨cn, cd, h1, h2⟩ := H v _ Λ hΛ
    by_cases hv : v ∈ T
    · obtain ⟨p, p1, p2, p3⟩ := bad_pack I L hd hΛ h1 (φ.bd v)
      exact ⟨p, 1, 1, 0, ⟨p1, p2, fun h => (h hv).elim⟩, fun _ => ⟨rfl, rfl, p3⟩, fun h => (h hv).elim⟩
    · obtain ⟨W0, ℓA, ℓB, a1, a2, a3, a4, a5⟩ := good_pack I L ha hΛ (hT v hv).2.2 h1
        (h2 (hT v hv).2.1 (hT v hv).2.2) (φ.bd v) (φ.lang v)
      exact ⟨1, ℓA, ℓB, W0, ⟨⟨1, 0, by simp⟩, one_ne_zero, fun _ => rfl⟩, fun h => (hv h).elim,
        fun _ => ⟨⟨a1, a2, a3, a4⟩, a5⟩⟩
  choose p ℓA ℓB W0 hp hb hg using loc
  refine ⟨⟨T, v2, ℓA, ℓB, symFac (n := n) (fun v h => (hb v h).1) fun v h => (hg v h).2.1,
    symFac (n := n) (fun v h => (hb v h).2.1) fun v h => (hg v h).2.2.1, p, hp, c, hc, XX φ ψ T W0,
    span_pureTensors_eq_finitePart φ T W0 fun v h => (hg v h).1, ?_⟩⟩
  rintro ξ ⟨h1, a, h2, h3⟩
  let T' := T ∪ (eventually_cofinite.1 h3).toFinset
  have hT' : ∀ v ∉ T', v ∉ T ∧ a v = 1 := fun v hv => by simpa [T'] using hv
  have loc : ∀ v, ∃ (fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (A : ℝ) (g : Prop),
      IsLocalSectionData b0 m σ0 ℒ c (φ.z v) (ℓA v) (ℓB v) (p v) (ξ v) fA fB A g ∧
      (v ∉ T' → g ∧ A = 1 ∧ SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB) ∧
      (v ∈ T → ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β) := fun v => by
    by_cases hv : v ∈ T
    · obtain ⟨fA, fB, e1, e2⟩ := (hb v hv).2.2 _ (h1 v hv)
      exact ⟨fA, fB, 1, False, e1, fun h => ((hT' v h).1 hv).elim, fun _ => e2⟩
    · obtain ⟨fA, fB, e1, e2⟩ := (hg v hv).2.2.2 (a v)
      exact ⟨fA, fB, _, _, h2 v hv ▸ e1, fun h => ⟨(hT' v h).2, by simp [(hT' v h).2], e2 (hT' v h).2⟩,
        fun h => (hv h).elim⟩
  choose fA fB A g e1 e2 e3 using loc
  refine ⟨fA, fB, T', A, Finset.subset_union_left, fun v => (e1 v).1, fun v => ⟨(e1 v).2.1, (e1 v).2.2.1⟩,
    fun v h => ⟨(e2 v h).2.1, (hT v (hT' v h).1).2.2.1, (e2 v h).2.2⟩, fun v => (e1 v).2.2.2.1,
    fun s x _ => e3 v2 (Finset.mem_insert_self _ _) s x, fun σ 𝒲 t1 t2 v W hW Φ => ?_⟩
  obtain ⟨R, r1, r2, r3⟩ := (e1 v).2.2.2.2 σ 𝒲 t1 t2 W hW Φ
  exact ⟨R, r1, fun h => r2 (e2 v h).1, r3⟩
end SymplecticTransfer
end
end
section

namespace FontaineMazurTheory

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem example_hyp (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (h : Irreducible ϖ) (c : Oˣ) (e : ℕ) (he : 1 ≤ e) :
    Hyp (homogeneousSubmodule Unit O) ϖ (X ()) 1 c e ∧
      IsDomain (Fib ϖ (X () : MvPolynomial Unit O)) := by
  have hr : Set.range (X : Unit → MvPolynomial Unit O) = {X ()} := by
    exact Set.range_unique
  have H : Hyp (homogeneousSubmodule Unit O) ϖ (X ()) 1 c e := by
    refine ⟨h, ⟨{X ()}, ?_, ?_⟩, C_injective _ _, ?_, ?_, isHomogeneous_X _ _, le_rfl, he, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton.1 hg]
      exact ⟨1, le_rfl, isHomogeneous_X _ _⟩
    · rw [Finset.coe_singleton, ← hr]; exact adjoin_range_X
    · intro a ha
      rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
        totalDegree_eq_zero_iff_eq_C] at ha
      exact ⟨_, ha.symm⟩
    · exact mem_nonZeroDivisors_of_ne_zero (by simpa using h.ne_zero)
    · rw [mem_nonZeroDivisors_iff_left]
      intro a ha
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_mul] at ha
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, algebraMap_eq,
        C_dvd_iff_dvd_coeff] at ha ⊢
      intro i
      have h1 := ha (Finsupp.single () 1 + i)
      rwa [coeff_X_mul i () a] at h1
  refine ⟨H, ?_⟩
  have hnt := H.fib_nontrivial
  have hmax : (Ideal.span {algebraMap O (MvPolynomial Unit O) ϖ, X () - 1}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => Ideal.Quotient.nontrivial_iff.1 hnt ((Ideal.eq_top_iff_one _).2 h1),
      fun J x hJ hx hxJ => ?_⟩
    have hgen : Algebra.adjoin O {(X () - 1 : MvPolynomial Unit O)} = ⊤ := by
      rw [eq_top_iff, ← adjoin_range_X, hr, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      have := add_mem (Algebra.self_mem_adjoin_singleton O (X () - 1 : MvPolynomial Unit O))
        (one_mem _)
      simpa only [sub_add_cancel, SetLike.mem_coe] using this
    obtain ⟨r, hr⟩ := exists_add_span hgen x
    have hr' : x - algebraMap O _ r ∈
        Ideal.span {algebraMap O (MvPolynomial Unit O) ϖ, X () - 1} :=
      Ideal.span_mono (by simp) hr
    have hu : IsUnit r := by
      by_contra hu
      have h1 : r ∈ IsLocalRing.maximalIdeal O := hu
      rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
      obtain ⟨t, rfl⟩ := h1
      have h2 : algebraMap O (MvPolynomial Unit O) (ϖ * t) ∈
          Ideal.span {algebraMap O (MvPolynomial Unit O) ϖ, X () - 1} := by
        rw [map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
      exact hx (by simpa only [sub_add_cancel] using Ideal.add_mem _ hr' h2)
    have h3 : algebraMap O (MvPolynomial Unit O) r ∈ J := by
      simpa only [sub_sub_cancel] using J.sub_mem hxJ (hJ hr')
    exact (Ideal.eq_top_iff_one J).1 (J.eq_top_of_isUnit_mem h3 (hu.map _))
  exact Ideal.Quotient.isDomain _

end FontaineMazurTheory

end
section
namespace FunFinal
open SymplecticTransfer
theorem theoremA : SymplecticTransfer.TheoremA :=
  theoremA_of tSm testWhittakerDecay_holds tGam tK tCount tDense testOperatorCusp_holds testNonvanishing_holds whittakerBounded_holds localL1Norm_holds t35 tUnfold t36 tWeil tData
    tConv tAsm1a iwasawaGL_holds finiteWhittakerSpaceObligation_holds t51 t52 familyModerateGrowthObligation_holds tDecay minimalParabolicObligation_holds heckeRelationsObligation_holds localConclusionObligation_holds tSec tMat localZetaObligation_holds t24 t33 tAdm
end FunFinal
end
