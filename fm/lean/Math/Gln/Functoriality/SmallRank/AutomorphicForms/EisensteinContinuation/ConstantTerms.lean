import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CanonicalLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UniquenessOfSolutions
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Convolution
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspFormProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.DualWhittakerModels
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.SymplecticIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentOrbits
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ReductionTheory
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.GenuineBumpFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.KernelDifferences
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def heightWeightedFunction (b : ℝ → ℂ) (w : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ := b (Real.log (AdelicIwasawaHeight (prH C M x))) * w x
theorem heightWeightedFunction_rational_mul {b w} {p : AdelicMetaplecticGroup C M} {a c} (hp : prH C M p = ιG S0 (mS a * nS c))
    (h : ∀ x, w (p * x) = ε p * w x) (x) : heightWeightedFunction b w (p * x) = ε p * heightWeightedFunction b w x := by
  rw [heightWeightedFunction, heightWeightedFunction, h, metaplecticProjection_mul, hp, ιG_mul, mul_assoc (ιG S0 _), E6.adelicHeight_rational_levi_mul,
    E6.adelicHeight_siegelRadical_mul (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩))]
  ring
theorem eps_inv (hε : IsEps C M ε) {g : AdelicMetaplecticGroup C M} (hg : prH C M g ∈ ΓG S0 n) : ε g⁻¹ = ε g ∧ ε 1 = 1 := by
  have h1 : ε 1 = 1 := eps_Z hε (e := 1) ⟨metaplecticProjection_one, by simp⟩
  have := eps_mul hε hg (γ' := g⁻¹) (by rw [metaplecticProjection_inv]; exact inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact ⟨by linear_combination (-ε g⁻¹) * eps_sq hε hg - ε g * this, h1⟩
theorem adm_bd {X : Type} {d : Data X} (hS : d.Sections) {b} (hb : d.Adm b) {w} (hw : w ∈ d.𝒲) :
    ∃ B x₁ : ℝ, 0 ≤ B ∧ d.ρ < x₁ ∧ ∀ x, ‖d.mulHeightFunction b w x‖ ≤ B * Real.exp ((x₁ + d.ρ) * d.H x) := by
  obtain ⟨B, hB⟩ := hS.bd w hw
  obtain ⟨_, C, x₁, hx, hb⟩ := hb
  refine ⟨|C * B|, x₁, abs_nonneg _, hx, fun x => ?_⟩
  rw [Data.mulHeightFunction, norm_mul]
  refine (mul_le_mul (hb _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb _))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  simp only [add_mul, Real.exp_add]; ring
theorem constantTerm_eisenstein_mulB (hε : IsEps C M ε) (hρ : l.Cusp ρ) (S : Setup C M) (I : BruhatConstantTerm l)
    (hG : (dataOf m l ε ρ f S).GodementBound₂) (hB : (dataOf m l ε ρ f S).Basic) (hS : (dataOf m l ε ρ f S).Sections)
    {b} (hb : (dataOf m l ε ρ f S).Adm b) {w} (hw : w ∈ (dataOf m l ε ρ f S).𝒲) (j : MaximalParabolicIndex n) (x) :
    (j.1 < n → (dataOf m l ε ρ f S).constantTerm₂ j ((dataOf m l ε ρ f S).EisensteinSum (heightWeightedFunction b w)) x = 0) ∧
    (j.1 = n → (dataOf m l ε ρ f S).constantTerm₂ j ((dataOf m l ε ρ f S).EisensteinSum (heightWeightedFunction b w)) x =
      heightWeightedFunction b w x + ε (longWeylElementLift C M) * ∫ u, heightWeightedFunction b w ((longWeylElementLift C M)⁻¹ * κ C M u.1 * x) ∂S.ν j) := by
  have hn := S.hn
  have hj := j.2.2
  obtain ⟨w1, w2, w3, w4⟩ := W_props hn hε hρ hw
  have gF : GenFn C M (heightWeightedFunction b w) := genuine_mul_heightFunction hb.1 w1.1
  have g1 := E4.GenFn.gen gF
  set Φ := heightWeightedFunction b w with hΦ
  set lf : Sp n F → AdelicMetaplecticGroup C M := fun γ => liftH C M (ιG S0 γ) with hlf
  have lΓ : ∀ γ, prH C M (lf γ) ∈ ΓG S0 n := GlobalIntertwining.lift_Γ
  have plf : ∀ γ, prH C M (lf γ) = ιG S0 γ := fun γ => metaplecticProjection_lift _
  have mm : ∀ {p q : AdelicMetaplecticGroup C M}, prH C M p ∈ ΓG S0 n → prH C M q ∈ ΓG S0 n → prH C M (p * q) ∈ ΓG S0 n :=
    fun a b => by rw [metaplecticProjection_mul]; exact mul_mem a b
  obtain ⟨B, x₁, B0, hx₁, hbd⟩ := adm_bd hS hb hw
  obtain ⟨B', r, hg⟩ := hG x₁ hx₁
  obtain ⟨K, hK⟩ := hB.norm_ae_bounded j x
  have key := I j.1 j.2.1 hj S.Rp S.hR (S.ν j) (S.E j) (S.q j)
    (fun γ u => ε (lf γ) * Φ (lf γ * κ C M u.1 * x))
    (fun γ => continuous_const.mul (cont_κ hn hj gF _ _)) (fun a c γ => funext fun u => ?_)
    (fun γ η u u' e hη => ?_) ?_ (fun γ u => ?_)
  · have e0 : (dataOf m l ε ρ f S).constantTerm₂ j ((dataOf m l ε ρ f S).EisensteinSum Φ) x =
        ∫ u in S.E j, ∑' γ : S.Rp, ε (lf γ.1) * Φ (lf γ.1 * κ C M u.1 * x) ∂S.ν j := by
      refine integral_congr_ae (.of_forall fun u => ?_)
      show (γH C M (lev u.1))⁻¹ * ∑' γ : S.Rp, ε (lf γ.1) * Φ (lf γ.1 * (uH C M u.1 * x)) = _
      rw [← tsum_mul_left]
      refine tsum_congr fun γ => ?_
      rw [mul_left_comm, gen_κ hj u.2 (E4.GenFn.gen (GlobalIntertwining.gen_left gF (lf γ.1))), mul_assoc]
    rw [e0]
    refine ⟨key.1, fun h => (key.2 h).trans (congrArg₂ (· + ·) ?_ ?_)⟩
    · rw [mul_assoc, lift_indep hε g1 (g' := 1) (by rw [plf, metaplecticProjection_one, ιG_one]) (by rw [metaplecticProjection_one]; exact one_mem _),
        (eps_inv hε (lΓ 1)).2, one_mul]
      simpa using (R_κ1 hj).ev gF.1 1 x
    · rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      rw [mul_assoc, lift_indep hε g1 (g' := (longWeylElementLift C M)⁻¹) (by rw [plf, metaplecticProjection_inv, longWeylElementLift, metaplecticProjection_lift, ιG_inv])
        (by rw [metaplecticProjection_inv]; exact inv_mem (lΓ _)), (eps_inv hε (g := longWeylElementLift C M) (lΓ _)).1, mul_assoc]
  · rw [mul_assoc (lf _), lift_indep hε g1 (g' := lf (mS a * nS c) * lf γ)
      (by rw [metaplecticProjection_mul, plf, plf, plf, ← ιG_mul]) (mm (lΓ _) (lΓ _)), eps_mul hε (lΓ _) (lΓ _), mul_assoc (lf _),
      hΦ, heightWeightedFunction_rational_mul (plf _) (w4 _ a c (plf _)), mul_assoc (lf _)]
    linear_combination (ε (lf γ) * heightWeightedFunction b w (lf γ * (κ C M u.1 * x))) * eps_sq hε (lΓ (mS a * nS c))
  · have hη' := (rationalEmbedding_mem_adelicUnipotentRadicalSp (S0 := S0)).2 hη
    have pΓ : prH C M (κ C M (ιG S0 η)) ∈ ΓG S0 n := by rw [adelicProj_canonicalLift hj hη']; exact mem_ΓG.2 ⟨_, rfl⟩
    rw [mul_assoc (lf _), lift_indep hε g1 (g' := lf γ * κ C M (ιG S0 η))
      (by rw [metaplecticProjection_mul, plf, plf, adelicProj_canonicalLift hj hη', ← ιG_mul]) (mm (lΓ _) pΓ), eps_mul hε (lΓ _) pΓ, eps_κ hε hj hη,
      mul_one, e, (R_κκ hj hη' u.2).ev gF.1]
    simp only [mul_assoc]
  · have := (S.q j).prob
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in S.E j, ENNReal.ofReal (B * (|B'| * K ^ |r|)) ∂S.ν j) (by simp)
      (lintegral_mono_ae ?_)
    filter_upwards [hK] with u hu
    refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    have n1 := hB.nrm_ge (uH C M u.1 * x)
    have h2 := (hg (uH C M u.1 * x) s).trans (mul_le_mul (le_abs_self B')
      ((Real.rpow_le_rpow_of_exponent_le n1 (le_abs_self r)).trans
        (Real.rpow_le_rpow (zero_le_one.trans n1) hu (abs_nonneg r))) (hB.npos _ _).le (abs_nonneg _))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 B0))
    refine le_trans ?_ (le_of_eq ((ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      mul_nonneg B0 (Real.exp_pos _).le).symm.trans (congrArg ENNReal.ofReal (Finset.mul_sum _ _ _).symm)))
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [← ofReal_norm, norm_mul, GlobalIntertwining.eps_norm hε (lΓ _), one_mul,
      g1.norm_eq (y := lf γ.1 * (uH C M u.1 * x)) (by simp only [metaplecticProjection_mul, adelicProj_canonicalLift hj u.2, prH_uH_eq_of_mem_radA hj u.2, mul_assoc])]
    exact ENNReal.ofReal_le_ofReal (hbd _)
  · set y := lf γ * κ C M u.1 * x with hy
    refine ⟨_, C2_smul (w3 y) (ε (lf γ) * b (Real.log (AdelicIwasawaHeight (prH C M y)))), fun v a u' hu' e => ?_⟩
    have e1 : lf γ * (κ C M v.1 * κ C M u.1) * x = lf γ * κ C M v.1 * (lf γ)⁻¹ * y := by rw [hy]; group
    have pp : prH C M (lf γ * κ C M v.1 * (lf γ)⁻¹) = mA a.1 * u' := by
      rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_inv, adelicProj_canonicalLift hj v.2, plf, e]
    have a1 : abDet a.1 = 1 := mem_normOneAdelicGL_iff.1 a.2
    have gw := E4.GenFn.gen w1.1
    have := congrFun (E4.Psi_P (g := 1) gw w2 hu' pp (by
      rw [Θ_conj hj v.2 _ hu' (by rw [plf, e])]; simp [E4.ad, a1]) y) 1
    rw [E4.Psi_one gw] at this
    show ε (lf γ) * Φ (lf γ * κ C M (v.1 * u.1) * x) = _
    rw [(R_κκ hj v.2 u.2).ev gF.1, e1, hΦ, heightWeightedFunction, this, metaplecticProjection_mul, pp, adelicHeight_siegelParabolic_mul _ hu', a1, res_Psi]
    simp [E4.ad, a1, rt, mul_assoc]
theorem bruhat_constantTerm_eisenstein_eq_zero_of_ne (hε : IsEps C M ε) (hρ : l.Cusp ρ) (S : Setup C M) (I : BruhatConstantTerm l)
    (hG : (dataOf m l ε ρ f S).GodementBound₂) (hB : (dataOf m l ε ρ f S).Basic) (hS : (dataOf m l ε ρ f S).Sections)
    (b) (hb : (dataOf m l ε ρ f S).Adm b) (w) (hw : w ∈ (dataOf m l ε ρ f S).𝒲) (j : MaximalParabolicIndex n)
    (hj : j ≠ (dataOf m l ε ρ f S).p) :
    (dataOf m l ε ρ f S).constantTerm₂ j ((dataOf m l ε ρ f S).EisensteinSum ((dataOf m l ε ρ f S).mulHeightFunction b w)) = 0 :=
  funext fun x => (constantTerm_eisenstein_mulB hε hρ S I hG hB hS hb hw j x).1 (lt_of_le_of_ne j.2.2 fun h => hj (Subtype.ext h))
theorem bruhat_constantTerm_eisenstein_eq_add_Mop (hε : IsEps C M ε) (hρ : l.Cusp ρ) (S : Setup C M) (I : BruhatConstantTerm l)
    (hG : (dataOf m l ε ρ f S).GodementBound₂) (hB : (dataOf m l ε ρ f S).Basic) (hS : (dataOf m l ε ρ f S).Sections)
    (b) (hb : (dataOf m l ε ρ f S).Adm b) (w) (hw : w ∈ (dataOf m l ε ρ f S).𝒲) :
    (dataOf m l ε ρ f S).constantTerm₂ (dataOf m l ε ρ f S).p ((dataOf m l ε ρ f S).EisensteinSum ((dataOf m l ε ρ f S).mulHeightFunction b w)) =
      (dataOf m l ε ρ f S).mulHeightFunction b w + (dataOf m l ε ρ f S).IntertwiningOperator ((dataOf m l ε ρ f S).mulHeightFunction b w) :=
  funext fun x => ((constantTerm_eisenstein_mulB hε hρ S I hG hB hS hb hw ⟨n, S.hn, le_rfl⟩ x).2 rfl).trans (by
    refine congrArg (fun t => heightWeightedFunction b w x + ε (longWeylElementLift C M) * t) (integral_congr_ae (.of_forall fun u => ?_))
    exact (R_κn u.2).ev (genuine_mul_heightFunction hb.1 (W_props S.hn hε hρ hw).1.1).1 _ _)
theorem w0_triv (β a b) (h : (mS (Jn n F) * wSp n F)⁻¹ * nS β * (mS (Jn n F) * wSp n F)⁻¹⁻¹ = mS a * nS b) :
    nS β = 1 := by
  have h1 := GlobalIntertwining.low_triv (β := symCongruence (Jn n F)⁻¹.val β) (a := a) (b := b) (a' := 1) (by
    rw [← siegelLevi_conj_siegelUnipotent, ← h, siegelLevi_inv, siegelLevi_one₂]; group)
  rw [← siegelLevi_conj_siegelUnipotent, mul_inv_eq_one, mul_eq_left] at h1
  exact h1
theorem bruhat_integrable_heightWeighted_longWeylElement (hε : IsEps C M ε) (hρ : l.Cusp ρ) (hs : InSpecL l) (S : Setup C M)
    (hS : (dataOf m l ε ρ f S).Sections)
    (b) (hb : (dataOf m l ε ρ f S).Adm b) (w) (hw : w ∈ (dataOf m l ε ρ f S).𝒲) (x) :
    Integrable (fun u : adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) => heightWeightedFunction b w ((longWeylElementLift C M)⁻¹ * nH C M u.1 * x)) (S.ν ⟨n, S.hn, le_rfl⟩) := by
  have q := S.q ⟨n, S.hn, le_rfl⟩
  obtain ⟨B, x₁, B0, hx₁, hbd⟩ := adm_bd hS hb hw
  have hx : ((n : ℝ) + 1) / 2 < x₁ := hx₁
  refine ((GlobalIntertwining.integrable_height_siegelUnipotent S.hn (inGod S.hn l hs ⟨_, _, q⟩) q w0_triv (σ := x₁ + ((n : ℝ) + 1) / 2) (by linarith)
    (prH C M x)).const_mul B).mono' (GlobalIntertwining.cont_n (stTheta S.hn) (genuine_mul_heightFunction hb.1 (W_props S.hn hε hρ hw).1.1)
      _ _).aestronglyMeasurable (.of_forall fun u => (hbd _).trans (le_of_eq ?_))
  congr 1
  rw [Real.rpow_def_of_pos (adelicHeight_pos _), mul_comm (Real.log _), ιG_inv]
  show Real.exp (_ * Real.log (AdelicIwasawaHeight (prH C M _))) = _
  rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_unipotentLift u.2, longWeylElementLift, metaplecticProjection_lift]; rfl
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open scoped ENNReal NNReal
theorem firstCountableTopology_metaplecticCover {α : ℝ} (N : MpR n α) : FirstCountableTopology N.G := ⟨fun x => by
  obtain ⟨e, hx, he⟩ := N.cov.isLocalHomeomorph x
  rw [← e.symm_map_nhds_eq hx]; infer_instance⟩
theorem int_G [NeZero n] {du} (hf : Sec C M ρ du f) {U : Type} [MeasurableSpace U] {ν : Measure U} {g : U → AdelicMetaplecticGroup C M}
    {c : U → ℂ} (hc : ∀ u, ‖c u‖ ≤ 1) {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒢 f) {B σ : ℝ} (B0 : 0 ≤ B) (σ0 : 0 ≤ σ)
    (hb : ∀ x, ‖Φ x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ σ) (hi : ∀ y, Integrable (fun u => AdelicIwasawaHeight (prH C M (g u) * y) ^ σ) ν)
    (hm : ∀ x, AEStronglyMeasurable (fun u => c u * Φ (g u * x)) ν) :
    (fun x => ∫ u, c u * Φ (g u * x) ∂ν) ∈ 𝒢 f := by
  have bd : ∀ u x, ‖c u * Φ (g u * x)‖ ≤ B * AdelicIwasawaHeight (prH C M (g u) * prH C M x) ^ σ := fun u x => by
    rw [norm_mul, ← metaplecticProjection_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hc u)).trans (hb _)
  have it : ∀ x, Integrable (fun u => c u * Φ (g u * x)) ν := fun x =>
    ((hi _).const_mul B).mono' (hm x) (.of_forall fun u => bd u x)
  have gΦ := E4.GenFn.gen hΦ.1
  refine mem_G hf (fun z x hz => ?_) (fun x => continuous_iff_continuousAt.2 fun y₀ => ?_) fun x => ?_
  · rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [← mul_assoc (g u), ← (GlobalIntertwining.ker_comm hz _).1, mul_assoc z, gΦ z _ hz, smul_eq_mul]; ring
  · have cp : Continuous fun y : ∀ w, (C.re w).G => prH C M ((y, 1), 1) :=
      Continuous.prodMk (f := fun y : ∀ w, (C.re w).G => C.pr (y, 1)) (g := fun _ => (1 : Ghf M).1.1)
        (Continuous.prodMk (f := fun (y : ∀ w, (C.re w).G) w => (C.re w).pr (y w))
          (g := fun _ v => (C.fin v).pr 1)
          (continuous_pi fun w => (C.re w).cov.continuous.comp (continuous_apply w)) continuous_const)
        continuous_const
    have := fun w => firstCountableTopology_metaplecticCover (C.re w)
    obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (prH C M ((y₀, 1), 1))
    obtain ⟨k, k0, -, hk⟩ := GodementMeasure.exists_const_mul_HA_le_HA_mul_of_isCompact hK.inv
    refine continuousAt_of_dominated (bound := fun u => B * (k⁻¹ ^ σ * AdelicIwasawaHeight (prH C M (g u) * prH C M x) ^ σ))
      (.of_forall fun y => hm _) ?_ (((hi _).const_mul _).const_mul B) (.of_forall fun u => ?_)
    · filter_upwards [cp.continuousAt.preimage_mem_nhds hK1] with y hy
      refine .of_forall fun u => (bd u _).trans (mul_le_mul_of_nonneg_left ?_ B0)
      rw [← Real.mul_rpow (inv_nonneg.2 k0.le) (adelicHeight_pos _).le]
      refine Real.rpow_le_rpow (adelicHeight_pos _).le ?_ σ0
      have := hk (prH C M (g u) * prH C M (x * ((y, 1), 1))) (prH C M ((y, 1), 1))⁻¹ (Set.inv_mem_inv.2 hy)
      rw [metaplecticProjection_mul, mul_assoc, mul_inv_cancel_right] at this
      rw [le_inv_mul_iff₀ k0, metaplecticProjection_mul]; exact this
    · simp only [← mul_assoc]
      exact (continuous_const.mul (hΦ.1.2.1 _)).continuousAt
  · exact T_int hf (g := fun u k => c u * Φ (g u * (x * k.1))) (fun u => by
      have := Submodule.smul_mem _ (c u) (hΦ.2 (g u * x))
      convert this using 1
      funext k; simp [onK, mul_assoc]) fun k => it _
theorem exp_log (t : ℝ) (g : GA F S0 n) : Real.exp (t * Real.log (AdelicIwasawaHeight g)) = AdelicIwasawaHeight g ^ t := by
  rw [Real.rpow_def_of_pos (adelicHeight_pos _), mul_comm]
theorem bruhat_eisenstein_mulB_mem_functionSpace {du} (hf : Sec C M ρ du f) (hε : IsEps C M ε) (hρ : l.Cusp ρ) (S : Setup C M)
    (hG : (dataOf m l ε ρ f S).GodementBound₂) (hS : (dataOf m l ε ρ f S).Sections)
    (b) (hb : (dataOf m l ε ρ f S).Adm b) (w) (hw : w ∈ (dataOf m l ε ρ f S).𝒲) :
    (dataOf m l ε ρ f S).EisensteinSum (heightWeightedFunction b w) ∈ 𝒞 ε f := by
  have : NeZero n := ⟨by have := S.hn; omega⟩
  obtain ⟨w1, w2, w3, w4⟩ := W_props S.hn hε hρ hw
  obtain ⟨B, x₁, B0, hx₁, hbd⟩ := adm_bd hS hb hw
  have hx : ((n : ℝ) + 1) / 2 < x₁ := hx₁
  obtain ⟨B', r, hg⟩ := hG x₁ hx₁
  have gG : heightWeightedFunction b w ∈ 𝒢 f := mul_heightFunction_mem_ambientSpace hb.1 w1
  have g1 := E4.GenFn.gen gG.1
  refine ⟨?_, fun γ x hγ => ?_⟩
  · let _ : MeasurableSpace S.Rp := ⊤
    have : Countable S.Rp := inferInstance
    have sm : ∀ y, Summable fun γ : S.Rp => AdelicIwasawaHeight (prH C M (liftH C M (ιG S0 γ.1)) * y) ^ (x₁ + ((n : ℝ) + 1) / 2) :=
      fun y => summable_of_sum_le (fun _ => Real.rpow_nonneg (adelicHeight_pos _).le _) fun s => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun γ _ => ?_)) (hg (liftH C M y) s)
        rw [← exp_log]
        show _ = Real.exp (_ * Real.log (AdelicIwasawaHeight (prH C M (_ * _))))
        rw [metaplecticProjection_mul, metaplecticProjection_lift y]; rfl
    have hb' : ∀ x, ‖heightWeightedFunction b w x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (x₁ + ((n : ℝ) + 1) / 2) := fun x => by
      rw [← exp_log]; exact hbd x
    have hc : ∀ γ : S.Rp, ‖ε (liftH C M (ιG S0 γ.1))‖ ≤ 1 := fun γ => (GlobalIntertwining.eps_norm hε (GlobalIntertwining.lift_Γ _)).le
    have := int_G hf (ν := Measure.count) (g := fun γ : S.Rp => liftH C M (ιG S0 γ.1))
      (c := fun γ => ε (liftH C M (ιG S0 γ.1))) hc gG B0 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hb'
      (fun y => integrable_count_iff.2 (sm y).norm) fun x => measurable_from_top.aestronglyMeasurable
    convert this using 1
    funext x
    rw [integral_countable (integrable_count_iff.2 (((sm (prH C M x)).mul_left B).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun γ => ?_))]
    · simp; rfl
    · rw [norm_mul, ← metaplecticProjection_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hc γ)).trans (hb' _)
  · obtain ⟨g, hg⟩ := mem_ΓG.1 hγ
    obtain ⟨e, he⟩ := GlobalIntertwining.exists_shift S.hR g
    show ∑' r : S.Rp, ε _ * heightWeightedFunction b w (_ * (γ * x)) = ε γ * ∑' r : S.Rp, ε _ * heightWeightedFunction b w (_ * x)
    rw [← e.tsum_eq fun r => ε (liftH C M (ιG S0 r.1)) * heightWeightedFunction b w (liftH C M (ιG S0 r.1) * x), ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    obtain ⟨a, c, h⟩ := he r
    set p := liftH C M (ιG S0 r.1) * γ * (liftH C M (ιG S0 (e r).1))⁻¹ with hp
    have h1 : prH C M p = ιG S0 (mS a * nS c) := by
      simp only [hp, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_lift, ← hg, ← h, ιG_mul, ιG_inv]
    have h2 : prH C M p ∈ ΓG S0 n := h1 ▸ mem_ΓG.2 ⟨_, rfl⟩
    have h3 : liftH C M (ιG S0 r.1) * γ = p * liftH C M (ιG S0 (e r).1) := by simp [hp]
    have h4 := congrArg ε h3
    rw [eps_mul hε (GlobalIntertwining.lift_Γ _) hγ, eps_mul hε h2 (GlobalIntertwining.lift_Γ _)] at h4
    rw [← mul_assoc (liftH C M _), h3, mul_assoc p, heightWeightedFunction_rational_mul h1 (w4 p a c h1)]
    have h5 := eps_sq hε hγ
    have h6 := eps_sq hε h2
    linear_combination (heightWeightedFunction b w (liftH C M (ιG S0 (e r).1) * x)) *
      (ε p * ε γ * h4 - ε (liftH C M (ιG S0 r.1)) * ε p * h5 + ε γ * ε (liftH C M (ιG S0 (e r).1)) * h6)
theorem mod_U [NeZero n] (hs : InSpecL l) {ν E} (hq : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)) ν E)
    (a : AdelicGL F S0 (Fin n)) (g : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → ℂ) :
    ∫ u, g (GodementMeasure.cU a⁻¹ u) ∂ν = E4.ad (n + 1) a * ∫ u, g u ∂ν := by
  have := hq.1
  obtain ⟨V, hV, v, v0, v1, hv⟩ := GodementMeasure.scale ν
  set t := E2.tA a
  have ea : a⁻¹ = E2.zA S0 n (-t) * (pj a)⁻¹.1 := by
    rw [Subgroup.coe_inv, E2.normOneProjection_val, _root_.mul_inv_rev, ← mul_assoc, E2.splitCenter_comm, mul_inv_cancel_right]
  have hH := (GodementMeasure.cU (E2.zA S0 n (-t))).isHaarMeasure_map ν
  obtain ⟨c, -, hc⟩ := haar_eq_smul (ν.map (GodementMeasure.cU (E2.zA S0 n (-t)))) ν
  have h0 := hv 0
  have z0 : ⇑(GodementMeasure.cU (E2.zA (F := F) S0 n (-0))) ⁻¹' V = V := by
    ext u; rw [Set.mem_preimage, show GodementMeasure.cU (E2.zA S0 n (-0)) u = u from Subtype.ext (by
      rw [GodementMeasure.leviConjugation_coe, neg_zero, E2.splitCenter_zero, adelicSiegelLevi_one]; simp)]
  rw [z0] at h0
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h0
  have h1 := congrArg (fun μ : Measure _ => μ V) hc
  simp only [Measure.smul_apply] at h1
  have mc : Measurable ⇑(GodementMeasure.cU (E2.zA (F := F) S0 n (-t))) := (GodementMeasure.cU _).continuous.measurable
  rw [Measure.map_apply mc hV.isClosed.measurableSet, hv, h0, ENNReal.smul_def,
    smul_eq_mul, ENNReal.mul_left_inj v0 v1] at h1
  have h2 : (c : ℝ) = abDet a ^ ((n : ℝ) + 1) := by
    have := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.coe_toReal] at this
    have e2 : abDet a = abDet (E2.zA (F := F) S0 n t) := by
      have := mem_normOneAdelicGL_iff.1 (E2.splitCentre_neg_tA_mul_mem_normOne a)
      have h3 := congrArg abDet (E2.splitCenter_add (F := F) (S0 := S0) (n := n) (-t) t)
      rw [neg_add_cancel, E2.splitCenter_zero, abDet_one, abDet_mul] at h3
      rw [abDet_mul] at this
      exact mul_left_cancel₀ (abDet_pos _).ne' (this.trans h3)
    rw [← this, e2, E2.absDet_splitCenter, ← Real.exp_mul]
    congr 1; simp only [Fintype.card_fin]; ring
  have m1 := fun (b : AdelicGL F S0 (Fin n)) (g : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → ℂ) =>
    (GodementMeasure.cU b).toHomeomorph.measurableEmbedding.integral_map (μ := ν) g
  calc _ = ∫ u, g (GodementMeasure.cU (E2.zA S0 n (-t)) (GodementMeasure.cU (pj a)⁻¹.1 u)) ∂ν := by
        refine integral_congr_ae (.of_forall fun u => congrArg g (Subtype.ext ?_))
        rw [GodementMeasure.leviConjugation_coe, GodementMeasure.leviConjugation_coe, GodementMeasure.leviConjugation_coe, ea, adelicSiegelLevi_mul]; group
    _ = ∫ u, g (GodementMeasure.cU (E2.zA S0 n (-t)) u) ∂ν := by
        refine (m1 _ fun u => g (GodementMeasure.cU (E2.zA S0 n (-t)) u)).symm.trans ?_
        exact congrArg (fun μ => ∫ u, g (GodementMeasure.cU (E2.zA S0 n (-t)) u) ∂μ) (GodementMeasure.map_leviConjugation_normOne l hs.1 hs.2.1 hq _)
    _ = _ := by
        refine (m1 _ g).symm.trans ((congrArg (fun μ => ∫ u, g u ∂μ) hc).trans ?_)
        rw [integral_smul_nnreal_measure, NNReal.smul_def, h2, E4.ad, Complex.real_smul]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def IntertwiningIntegralFamily (ε : AdelicMetaplecticGroup C M → ℂ) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n))) (s : ℂ) (w : AdelicMetaplecticGroup C M → ℂ) : AdelicMetaplecticGroup C M → ℂ :=
  heightWeightedFunction (fun t => Complex.exp (s * t)) fun x => ε (longWeylElementLift C M) *
    ∫ u, heightWeightedFunction (fun t => Complex.exp (s * t)) w ((longWeylElementLift C M)⁻¹ * nH C M u.1 * x) ∂ν
theorem ad_exp (r : ℝ) (a : AdelicGL F S0 (Fin n)) : E4.ad r a = Complex.exp (r * (Real.log (abDet a) : ℝ)) := by
  rw [E4.ad, Real.rpow_def_of_pos (abDet_pos a), Complex.ofReal_exp]; push_cast; ring_nf
theorem M_sec (hn : 1 ≤ n) {ρ₀ du} (hf : Sec C M ρ₀ du f) (hs : InSpecL l) (hb : InBddL l) (hρ : l.Cusp ρ) {ν E}
    (q : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)) ν E) {w} (hw : Sec C M ρ false w) (hw' : IsFixedByIdempotent f w)
    {s : ℂ} (hs' : ((n : ℝ) + 1) / 2 < s.re) :
    Sec C M (E6.starρ ρ) false (IntertwiningIntegralFamily ε ν s w) ∧ IsFixedByIdempotent f (IntertwiningIntegralFamily ε ν s w) := by
  have : NeZero n := ⟨by omega⟩
  have := q.1
  have := q.isRight
  have cb : Continuous fun t : ℝ => Complex.exp (s * t) := by fun_prop
  set Φ := heightWeightedFunction (fun t => Complex.exp (s * t)) w with hΦ
  set W := longWeylElementLift C M with hW
  have gG : Φ ∈ 𝒢 f := mul_heightFunction_mem_ambientSpace cb ⟨hw.1, hw'⟩
  have g1 := E4.GenFn.gen gG.1
  have gw := E4.GenFn.gen hw.1
  obtain ⟨B, hB⟩ := E4.sec_bd hb hρ hw
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB 1)) (Real.rpow_pos_of_pos (adelicHeight_pos _) _)
  set σ := s.re + ((n : ℝ) + 1) / 2 with hσ
  have bd : ∀ x, ‖Φ x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ σ := fun x => by
    rw [hΦ, heightWeightedFunction, norm_mul, Complex.norm_exp, hσ, Real.rpow_add (adelicHeight_pos _), mul_left_comm, ← exp_log s.re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hB x) (Real.exp_pos _).le
  have pg : ∀ u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), prH C M (W⁻¹ * nH C M u.1) =
      ιG S0 (mS (Jn n F) * wSp n F)⁻¹ * u.1 := fun u => by
    rw [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_unipotentLift u.2, hW, longWeylElementLift, metaplecticProjection_lift, ιG_inv]
  have hi : ∀ y, Integrable (fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => AdelicIwasawaHeight (prH C M (W⁻¹ * nH C M u.1) * y) ^ σ) ν :=
    fun y => by
      simp only [pg]
      exact GlobalIntertwining.integrable_height_siegelUnipotent hn (inGod hn l hs ⟨_, _, q⟩) q w0_triv (by linarith) y
  have hm := fun x => GlobalIntertwining.cont_n (stTheta hn) gG.1 W⁻¹ x
  have mG : IntertwiningIntegralFamily ε ν s w ∈ 𝒢 f := by
    have := int_G hf (ν := ν) (g := fun u => W⁻¹ * nH C M u.1) (c := fun _ => 1) (by simp) gG B0
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) bd hi fun x => by simpa using (hm x).aestronglyMeasurable
    simp only [one_mul] at this
    exact mul_heightFunction_mem_ambientSpace cb (Submodule.smul_mem _ (ε W) this)
  refine ⟨E4.sec_iff.2 ⟨mG.1, levelThetaFixedPoints_fd hf mG.2, fun u0 h0 x => ?_, fun x => ?_⟩, mG.2⟩
  · simp only [IntertwiningIntegralFamily, heightWeightedFunction]
    rw [metaplecticProjection_mul, metaplecticProjection_unipotentLift h0, E6.adelicHeight_siegelRadical_mul h0]
    congr 2
    refine Eq.trans ?_ (integral_mul_right_eq_self
      (fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) => Φ (W⁻¹ * nH C M u.1 * x)) ⟨u0, h0⟩)
    refine integral_congr_ae (.of_forall fun u => ?_)
    exact (congrArg Φ (by simp only [hW, mul_assoc])).trans ((GlobalIntertwining.R_nn u.2 h0).ev gG.1.1 W⁻¹ x).symm
  · set y : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → AdelicMetaplecticGroup C M := fun u => W⁻¹ * nH C M u.1 * x with hy
    set h : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) → ℂ := fun u => Complex.exp (s * (Real.log (AdelicIwasawaHeight (prH C M (y u))) : ℝ))
    choose φ hφ eφ using fun u => E6.sec_Psi hw (y u)
    have key : ∀ a t, Φ (mH C M a * t) = Complex.exp (s * (Real.log (abDet a) : ℝ)) * (γH C M a * E4.ad (E4.rh n) a) *
        (Complex.exp (s * (Real.log (AdelicIwasawaHeight (prH C M t)) : ℝ)) * E4.Psi w t a) := fun a t => by
      rw [hΦ, heightWeightedFunction, E4.apply_leviLift_mul w, metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul, Real.log_mul (abDet_pos a).ne' (adelicHeight_pos _).ne']
      push_cast; rw [mul_add, Complex.exp_add]; ring
    have eG : ∀ u (a : NormOneAdelicGL F S0 n), h u * φ u a = (γH C M a.1)⁻¹ * Φ (mH C M a.1 * y u) := fun u a => by
      rw [key, eφ, E2.ex_coe, E4.ad, mem_normOneAdelicGL_iff.1 a.2]
      simp [h, inv_mul_cancel_left₀ (γH_ne (C := C) (M := M) a.1)]
    obtain ⟨θ, hθ, θx⟩ := exists_th hn x
    have eD : ∀ u (a : NormOneAdelicGL F S0 n), h u * φ u a =
        dsc (fun t => Φ (W⁻¹ * t)) θ (mA (E6.adelicContragredient a.1) * u.1 * prH C M x) := fun u a => by
      have e1 := (w0_m (C := C) (M := M) (E6.adelicContragredient a.1)).2 g1 (nH C M u.1 * x)
      have e2 := (w0_m (C := C) (M := M) a.1).1
      rw [E6.adelicContragredient_involutive] at e1
      have e3 := descendedProduct_proj (GlobalIntertwining.gen_left gG.1 W⁻¹) hθ.1 (mH C M (E6.adelicContragredient a.1) * (nH C M u.1 * x))
      rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift u.2, ← mul_assoc, hθ.2.1, hθ.2.2 _ u.2, θx, E6.absDet_adelicContragredient,
        mem_normOneAdelicGL_iff.1 a.2, ← mul_assoc W⁻¹, e1] at e3
      rw [e3, eG, hy]
      have n1 := γH_ne (C := C) (M := M) a.1
      have n2 := γH_ne (C := C) (M := M) (E6.adelicContragredient a.1)
      simp only [mul_assoc, inv_one, Real.one_rpow, Complex.ofReal_one, mul_one]
      field_simp at e2 ⊢
      rw [e2]
    have mem := int_mem hs.2.1 hρ.1 (ν := ν) (G := fun u a => h u * φ u a) (by
        simp only [eD]
        exact ((continuous_dsc_of_genFn (GlobalIntertwining.gen_left gG.1 W⁻¹) hθ.1).comp (((E4.continuous_adelicSiegelLevi.comp (E6.continuous_adelicContragredient.comp
          (continuous_subtype_val.comp continuous_snd))).mul (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const)).measurable)
      (fun u => Submodule.smul_mem _ (h u) (hφ u)) ((hi (prH C M x)).const_mul B) (by
        simp only [pg]
        exact (continuous_const.mul ((continuous_adelicHeight.comp (by fun_prop)).rpow_const
          fun _ => .inl (adelicHeight_pos _).ne')).measurable) fun u a => by
        rw [eG, norm_mul, norm_inv, γH_norm, inv_one, one_mul, ← metaplecticProjection_mul]
        refine (bd _).trans (le_of_eq ?_)
        rw [metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul, mem_normOneAdelicGL_iff.1 a.2, one_mul]
    refine ⟨_, Submodule.smul_mem _ (Complex.exp (s * (Real.log (AdelicIwasawaHeight (prH C M x)) : ℝ)) * ε W)
      (E6.starφ_mem mem), funext fun a => ?_⟩
    have i1 : ∫ u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), Φ (W⁻¹ * nH C M u.1 * (mH C M a * x)) ∂ν = E4.ad (n + 1) a *
        ∫ u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), Φ (W⁻¹ * mH C M a * (nH C M u.1 * x)) ∂ν := by
      rw [← mod_U hs q]
      refine integral_congr_ae (.of_forall fun u => ?_)
      have := (GlobalIntertwining.coverRelation_leviLift_unipotentLift a (GodementMeasure.cU a⁻¹ u).2).ev gG.1.1 W⁻¹ x
      rw [GodementMeasure.leviConjugation_coe, adelicSiegelLevi_inv, show mA a * ((mA a)⁻¹ * u.1 * (mA a)⁻¹⁻¹) * (mA a)⁻¹ = u.1 by group] at this
      simpa only [GodementMeasure.leviConjugation_coe, adelicSiegelLevi_inv, mul_assoc] using this.symm
    have i2 : ∀ u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), Φ (W⁻¹ * mH C M a * (nH C M u.1 * x)) =
        γH C M (E6.adelicContragredient a) * (γH C M a)⁻¹ * (Complex.exp (s * (Real.log (abDet (E6.adelicContragredient a)) : ℝ)) *
          (γH C M (E6.adelicContragredient a) * E4.ad (E4.rh n) (E6.adelicContragredient a))) * (h u * φ u (pj (E6.adelicContragredient a))) := fun u => by
      rw [(w0_m a).2 g1, mul_assoc (mH C M _), ← mul_assoc W⁻¹, key, eφ]
      simp only [ex, h, hy]; ring
    show _ * (∫ u, h u * φ u (E6.normOneContragredient (pj a)) ∂ν) = _
    rw [← E6.normOneProjection_starA hn, E4.Psi, IntertwiningIntegralFamily, heightWeightedFunction, i1, metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul,
      Real.log_mul (abDet_pos a).ne' (adelicHeight_pos _).ne']
    simp only [i2, integral_const_mul, ad_exp, E6.absDet_adelicContragredient, Real.log_inv, E4.rh]
    have e2 := (w0_m (C := C) (M := M) a).1
    have n1 := γH_ne (C := C) (M := M) a
    generalize Real.log (abDet a) = L
    have e4 : Complex.exp ((((n : ℝ) + 1 : ℝ) : ℂ) * L) =
        Complex.exp (((((n : ℝ) + 1) / 2 : ℝ) : ℂ) * L) * Complex.exp (((((n : ℝ) + 1) / 2 : ℝ) : ℂ) * L) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [Complex.ofReal_add, Complex.ofReal_neg, mul_add, mul_neg, Complex.exp_add, Complex.exp_neg] at e4 ⊢
    rw [e4]
    field_simp at e2 ⊢
    rw [e2, hW]; ring
theorem bruhat_Mf_mem_sectionSpace_swap {du} (hf : Sec C M ρ du f) (hs : InSpecL l) (hb : InBddL l) (hρ : l.Cusp ρ) (S : Setup C M)
    {s : ℂ} (hs' : ((n : ℝ) + 1) / 2 < s.re) :
    (∀ w ∈ 𝒲 ρ f false, IntertwiningIntegralFamily ε (S.ν ⟨n, S.hn, le_rfl⟩) s w ∈ 𝒲 ρ f true) ∧
    ∀ w ∈ 𝒲 ρ f true, IntertwiningIntegralFamily ε (S.ν ⟨n, S.hn, le_rfl⟩) s w ∈ 𝒲 ρ f false := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨a, b⟩ := M_sec (ε := ε) S.hn hf hs hb hρ (S.q ⟨n, S.hn, le_rfl⟩) hw.1 hw.2 hs'
    exact ⟨(E6.sec_star_iff S.hn).2 a, b⟩
  · obtain ⟨a, b⟩ := M_sec (ε := ε) S.hn hf hs hb (E6.star_cusp hρ) (S.q ⟨n, S.hn, le_rfl⟩)
      (E6.sec_star S.hn hw.1) hw.2 hs'
    rw [E6.starρ_starρ] at a
    exact ⟨a, b⟩
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem genFn_conj {φ : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M φ) : GenFn C M fun x => starRingEnd ℂ (φ x) := by
  obtain ⟨h1, h2, J0, J, a, b, c, d⟩ := h
  refine ⟨fun z e x hz => ?_, fun x => Complex.continuous_conj.comp (h2 x), J0, J, a, b, c,
    fun k p q r => funext fun x => congrArg _ (congrFun (d k p q r) x)⟩
  dsimp only
  rw [h1 z e x hz, map_mul]
  rcases mul_self_eq_one_iff.1 (isKernelSign_mul_self hz) with h | h <;> simp [h]
theorem bruhat_ip_eisenstein_eq_zero_of_rCusp (hε : IsEps C M ε) (hρ : l.Cusp ρ) (S : Setup C M)
    (hG : (dataOf m l ε ρ f S).GodementBound₂) (hB : (dataOf m l ε ρ f S).Basic) (hS : (dataOf m l ε ρ f S).Sections)
    {b} (hb : (dataOf m l ε ρ f S).Adm b) {w} (hw : w ∈ (dataOf m l ε ρ f S).𝒲) {c}
    (hc : (dataOf m l ε ρ f S).IsRapidlyDecreasingCusp c) : (dataOf m l ε ρ f S).ip ((dataOf m l ε ρ f S).EisensteinSum (heightWeightedFunction b w)) c = 0 := by
  have hn := S.hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w1, w2, w3, w4⟩ := W_props hn hε hρ hw
  have gF : GenFn C M (heightWeightedFunction b w) := genuine_mul_heightFunction hb.1 w1.1
  have g1 := E4.GenFn.gen gF
  have gc := genFn_conj hc.1.1.1
  have g2 := E4.GenFn.gen gc
  set Φ := heightWeightedFunction b w with hΦ
  obtain ⟨B, x₁, B0, hx₁, hbd⟩ := adm_bd hS hb hw
  obtain ⟨B', r, hg⟩ := hG x₁ hx₁
  obtain ⟨B'', hc'⟩ := hc.2.2 (-r)
  have q := S.q ⟨n, hn, le_rfl⟩
  have := q.1
  have := m.haar
  set Ψ := dsc Φ fun x => starRingEnd ℂ (c x) with hΨ
  have eΨ : ∀ x, Ψ (prH C M x) = Φ x * starRingEnd ℂ (c x) := descendedProduct_proj gF gc
  have er : ∀ p, prH C M p ∈ ΓG S0 n → starRingEnd ℂ (ε p) = ε p := fun p hp => by
    rcases (hε p hp).1 with h | h <;> simp [h]
  have rat : ∀ a β g, Ψ (ιG S0 (mS a * nS β) * g) = Ψ g := fun a β g => by
    have p1 := metaplecticProjection_lift (C := C) (M := M) (ιG S0 (mS a * nS β))
    have p2 := GlobalIntertwining.lift_Γ (C := C) (M := M) (mS a * nS β)
    rw [← metaplecticProjection_lift (C := C) (M := M) g, ← p1, ← metaplecticProjection_mul, eΨ, eΨ, hΦ, heightWeightedFunction_rational_mul p1 (w4 _ a β p1), hc.1.2 _ _ p2,
      map_mul, er _ p2]
    linear_combination (heightWeightedFunction b w (liftH C M g) * starRingEnd ℂ (c (liftH C M g))) * eps_sq hε p2
  have term : ∀ (γ : S.Rp) x, ε (liftH C M (ιG S0 γ.1)) * Φ (liftH C M (ιG S0 γ.1) * x) * starRingEnd ℂ (c x) =
      Ψ (ιG S0 γ.1 * prH C M x) := fun γ x => by
    have p2 := GlobalIntertwining.lift_Γ (C := C) (M := M) γ.1
    conv_rhs => rw [← metaplecticProjection_lift (C := C) (M := M) (ιG S0 γ.1), ← metaplecticProjection_mul, eΨ, hc.1.2 _ _ p2, map_mul, er _ p2]
    ring
  have key := integral_tsum_eq_zero_of_constantTerm_eq_zero (μ := m.μ) (r := fun γ : S.Rp => ιG S0 γ.1) ((ιGH S0).comp siegelLeviHom₂) m.fd q.2.1 q.2.2.1
    (E6.representatives_siegelRadical S.hR) (fun j u hu => by
      have := mA_conj_mem_siegelRadical (rationalToAdelicGL₃ j) hu
      rwa [mA_ratGL_eq_siegelLevi] at this) (Ψ := Ψ) (continuous_dsc_of_genFn gF gc).measurable (fun u hu hΓ g => by
      obtain ⟨γ, rfl⟩ := mem_ΓG.1 hΓ
      obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 hu)
      simpa using rat 1 β g) (fun j g => by simpa using rat j 0 g) (fun g => ?_) ?_
  · refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) key
    show (∑' γ : S.Rp, ε _ * Φ (_ * S.σ y)) * starRingEnd ℂ (c (S.σ y)) = _
    rw [← tsum_mul_right]
    exact tsum_congr fun γ => (term γ _).trans (congrArg (fun t => Ψ (ιG S0 γ.1 * t)) (S.hσ.1 y))
  · have h0 : ∫ u in S.E ⟨n, hn, le_rfl⟩, (γH C M (lev u.1))⁻¹ * c (uH C M u.1 * liftH C M g)
        ∂S.ν ⟨n, hn, le_rfl⟩ = 0 := congrFun (hc.2.1 ⟨n, hn, le_rfl⟩) (liftH C M g)
    have h1 := congrArg (fun t => Φ (liftH C M g) * starRingEnd ℂ t) h0
    simp only [map_zero, mul_zero, ← integral_conj, ← integral_const_mul] at h1
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) h1
    dsimp only
    have e1 : u.1 * g = prH C M (κ C M u.1 * liftH C M g) := by rw [metaplecticProjection_mul, adelicProj_canonicalLift le_rfl u.2, metaplecticProjection_lift]
    have e2 := (R_κn u.2).ev gF.1 1 (liftH C M g)
    rw [one_mul, one_mul] at e2
    rw [gen_κ le_rfl u.2 (E4.GenFn.gen hc.1.1.1), e1, eΨ, e2, hΦ, heightWeightedFunction, heightWeightedFunction, w2 _ u.2, metaplecticProjection_mul, metaplecticProjection_unipotentLift u.2,
      E6.adelicHeight_siegelRadical_mul u.2]
  · have : IsFiniteMeasure (m.μ.restrict m.D) := hB.fin
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in m.D, ENNReal.ofReal (B * B' * B'') ∂m.μ) (by
      rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (lintegral_mono fun g => ENNReal.summable.tsum_le_of_sum_le fun s => ?_)
    set x := liftH C M g
    have np := hB.npos x r
    have h2 : ‖c x‖ * (B * ∑ γ ∈ s, Real.exp ((x₁ + (dataOf m l ε ρ f S).ρ) *
        (dataOf m l ε ρ f S).H (liftH C M (ιG S0 γ.1) * x))) ≤ B * B' * B'' := by
      refine (mul_le_mul (hc' x) (mul_le_mul_of_nonneg_left (hg x s) B0)
        (mul_nonneg B0 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
        ((norm_nonneg _).trans (hc' x))).trans (le_of_eq ?_)
      rw [Real.rpow_neg (zero_le_one.trans (hB.nrm_ge x))]
      field_simp
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h2)
    rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [← metaplecticProjection_lift (C := C) (M := M) g, ← term, ← ofReal_norm, norm_mul, norm_mul,
      GlobalIntertwining.eps_norm hε (GlobalIntertwining.lift_Γ _), one_mul, Complex.norm_conj, mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg _))
theorem bruhatConstantTerms_of (hε : IsEps C M ε) (hm : InMeas m) (hs : InSpecL l) (hb : InBddL l) (hr : InRoutine m l ε)
    (hd : AutomorphicSpaceFiniteDimensional m l ε) (I : BruhatConstantTerm l) : BruhatConstantTerms m l ε := by
  intro ρ hρ du f hf S
  obtain ⟨r1, r2, r3, -⟩ := hr ρ hρ du f hf S
  have hB := basic hε hm S r1 r2 r3
  have hS := sections hb hρ S (hd ρ hρ du f hf S)
  have hG : (dataOf m l ε ρ f S).GodementBound₂ := godement_metaplectic_data hs S
  exact ⟨bruhat_eisenstein_mulB_mem_functionSpace hf hε hρ S hG hS, bruhat_integrable_heightWeighted_longWeylElement hε hρ hs S hS, bruhat_constantTerm_eisenstein_eq_zero_of_ne hε hρ S I hG hB hS, bruhat_constantTerm_eisenstein_eq_add_Mop hε hρ S I hG hB hS,
    fun s h => (bruhat_Mf_mem_sectionSpace_swap hf hs hb hρ S h).1, fun s h => (bruhat_Mf_mem_sectionSpace_swap hf hs hb hρ S h).2,
    fun s h w hw c hc => bruhat_ip_eisenstein_eq_zero_of_rCusp hε hρ S hG hB hS (Data.adm_exp h) hw hc⟩
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover EisensteinContinuation.D
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem exists_isCompact_superset_preimage_mS {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {K : Set (Sp n A)}
    (hK : IsCompact K) : ∃ K' : Set (GL (Fin n) A), IsCompact K' ∧ ∀ a, mS a ∈ K → a ∈ K' := by
  have c1 : Continuous fun g : Sp n A => g.val.toBlocks₁₁ :=
    continuous_matrix fun i j => continuous_symplectic_entry _ _
  have c2 : Continuous fun g : Sp n A => g.val.toBlocks₂₂ᵀ :=
    continuous_matrix fun i j => continuous_symplectic_entry _ _
  exact ⟨_, gl_closedEmb.isCompact_preimage ((hK.image c1).prod (hK.image c2)),
    fun a ha => ⟨⟨_, ha, by simp [siegelLevi_val]⟩, ⟨_, ha, by simp [siegelLevi_val]⟩⟩⟩
theorem KL_cpt : CompactSpace (LeviMaximalCompact (F := F) S0 n) := by
  obtain ⟨K1, a1, a2⟩ := exists_isCompact_superset_preimage_mS ((E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)).image
    (E5.toR.symm.continuous.comp continuous_fst))
  obtain ⟨K2, b1, b2⟩ := exists_isCompact_superset_preimage_mS ((E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)).image continuous_snd)
  refine isCompact_iff_compactSpace.1 ((isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage
    (a1.prod b1)).of_isClosed_subset (E4.isCompact_adelicMaximalCompact.isClosed.preimage (E4.continuous_adelicSiegelLevi.comp continuous_subtype_val))
      fun a ha => ⟨a2 _ ⟨_, ha, ?_⟩, b2 _ ⟨_, ha, rfl⟩⟩)
  exact E5.toR.symm_apply_eq.2 (E5.symplecticSemilocalEquiv_siegelLevi a.1.1 a.1.2).symm
theorem D_props {Φ} (h : Φ ∈ 𝒟 l f) : Φ ∈ 𝒢 f ∧ E4.IsSiegelUnipotentInvariant Φ ∧ ∀ x, metaplecticLeviRestriction Φ x ∈ C2L l ∧ Rapid (metaplecticLeviRestriction Φ x) := by
  refine Submodule.span_induction (fun Φ h => h) ?_ ?_ ?_ h
  · have : ∀ x, metaplecticLeviRestriction (0 : AdelicMetaplecticGroup C M → ℂ) x = 0 := fun x => funext fun _ => mul_zero _
    exact ⟨zero_mem _, fun _ _ _ => rfl, fun x => this x ▸ ⟨⟨continuous_const, fun _ _ _ => rfl, MemLp.zero,
      fun _ _ _ _ _ _ => by simp⟩, fun r => ⟨0, by simp⟩⟩⟩
  · rintro a b - - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨add_mem a1 b1, fun u hu x => by simp [a2 u hu x, b2 u hu x], fun x => ?_⟩
    rw [metaplecticLeviRestriction_add]
    refine ⟨by simpa using AbstractUnfolding.C2_sub (a3 x).1 (C2_smul (b3 x).1 (-1)), fun r => ?_⟩
    obtain ⟨A, hA⟩ := (a3 x).2 r
    obtain ⟨B, hB⟩ := (b3 x).2 r
    exact ⟨A + B, fun t => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hA t) (hB t))⟩
  · rintro c a - ⟨a1, a2, a3⟩
    refine ⟨Submodule.smul_mem _ c a1, fun u hu x => by simp [a2 u hu x], fun x => ?_⟩
    rw [metaplecticLeviRestriction_smul]
    exact ⟨C2_smul (a3 x).1 c, (a3 x).2.smul c⟩
variable [NeZero n]
theorem Psi_ex {Φ : AdelicMetaplecticGroup C M → ℂ} (hg : E4.Gen Φ) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) (x) :
    ex (metaplecticLeviRestriction Φ x) = E4.Psi Φ x := funext fun a => by
  have z : ∀ t y, E4.Psi Φ y (E2.zA S0 n t) = E4.Psi Φ y 1 := fun t y => by
    have : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card (Fin n) := by positivity
    have e := h5 (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n))) (mH C M 1 * y)
    rw [splitCentreElement, mul_div_cancel_right₀ _ this.ne', mul_assoc, inv_mul_cancel_left] at e
    rw [E4.Psi, E4.Psi, e, γH_z, E4.ad_one, E4.ad, E2.absDet_splitCenter, ← Real.exp_mul, mul_comm _ t, mul_comm _ (E4.rh n)]
    have := γH_ne (C := C) (M := M) 1
    have := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero
      (E4.rh n * (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))))
    field_simp
  have e := z (-E2.tA a) (mH C M a * x)
  rw [E4.Psi_leviLift_mul hg h3] at e
  rw [res_Psi, ex, E2.normOneProjection_val]
  simpa [rt, γH_ne, E4.ad_ne] using e
theorem leviRestriction_levi_mul {Φ : AdelicMetaplecticGroup C M → ℂ} (hg : E4.Gen Φ) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) (a x) :
    metaplecticLeviRestriction Φ (mH C M a * x) = (γH C M a * E4.ad (E4.rh n) a) • rt (pj a) (metaplecticLeviRestriction Φ x) := funext fun b => by
  rw [res_Psi, E4.Psi_leviLift_mul hg h3, ← Psi_ex hg h3 h5, ← E2.extend_rightTranslate_normOneProjection]
  simp [E2.ex_coe]
theorem build {du} (hf : Sec C M ρ du f) {σ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} (hσ : ∀ φ ∈ σ, Continuous φ)
    {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒢 f) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x)
    (G : Submodule ℂ ((NormOneAdelicGL F S0 n → ℂ) × (NormOneAdelicGL F S0 n → ℂ))) (g0 : ∀ u, (0, u) ∈ G → u = 0)
    (gr : ∀ c u a, (c, u) ∈ G → (rt a c, rt a u) ∈ G) (gs : ∀ c u, (c, u) ∈ G → u ∈ σ)
    (ex' : ∀ k : MetaplecticMaximalCompact C M, ∃ u, (metaplecticLeviRestriction Φ k.1, u) ∈ G) : ∃ w ∈ 𝒲 σ f false, ∀ x, (metaplecticLeviRestriction Φ x, metaplecticLeviRestriction w x) ∈ G := by
  have hg := E4.GenFn.gen hΦ.1
  have rn : ∀ v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, metaplecticLeviRestriction Φ (nH C M v * x) = metaplecticLeviRestriction Φ x := fun v hv x => by
    rw [res_Psi, res_Psi, E4.Psi_unipotentLift_mul hg h3 hv]
  have all : ∀ x, ∃ u, (metaplecticLeviRestriction Φ x, u) ∈ G := fun x => by
    obtain ⟨a, v, hv, k, hk, rfl⟩ := cover_iwasawa_decomposition x
    obtain ⟨u, hu⟩ := ex' ⟨k, hk⟩
    rw [mul_assoc, leviRestriction_levi_mul hg h3 h5, rn v hv]
    exact ⟨_, G.smul_mem _ (gr _ _ _ hu)⟩
  choose u hu using all
  have uq : ∀ x v, (metaplecticLeviRestriction Φ x, v) ∈ G → u x = v := fun x v hv =>
    sub_eq_zero.1 (g0 _ (by simpa using G.sub_mem (hu x) hv))
  have lin : ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → AdelicMetaplecticGroup C M) x,
      metaplecticLeviRestriction Φ x = ∑ i ∈ s, c i • metaplecticLeviRestriction Φ (y i) → u x = ∑ i ∈ s, c i • u (y i) := fun s c y x e => uq _ _ (by
    have := G.sum_mem (t := s) fun i _ => G.smul_mem (c i) (hu (y i))
    convert this using 1
    exact Prod.ext (by simpa [Prod.fst_sum] using e) (by simp [Prod.snd_sum]))
  have um : ∀ a x, u (mH C M a * x) = (γH C M a * E4.ad (E4.rh n) a) • rt (pj a) (u x) := fun a x =>
    uq _ _ (by rw [leviRestriction_levi_mul hg h3 h5]; exact G.smul_mem _ (gr _ _ _ (hu x)))
  set w : AdelicMetaplecticGroup C M → ℂ := fun x => u x 1 with hw
  have wm : ∀ a x, w (mH C M a * x) = γH C M a * E4.ad (E4.rh n) a * ex (u x) a := fun a x => by
    simp [hw, um, rt, ex]
  have wP : ∀ x, E4.Psi w x = ex (u x) := fun x => funext fun a => by
    rw [E4.Psi, wm, inv_mul_cancel_left₀ (mul_ne_zero (γH_ne _) (E4.ad_ne _ _))]
  have wr : ∀ x, metaplecticLeviRestriction w x = u x := fun x => by
    rw [res_Psi, wP]; exact funext fun a => E2.ex_coe _ _
  have wg : E4.Gen w := fun z x hz => by
    have : u (z * x) = (E4.eR z.1 * E4.eF z.2) • u x := uq _ _ (by
      rw [res_Psi, E4.Psi_gen hg z x hz]
      have := G.smul_mem (E4.eR z.1 * E4.eF z.2) (hu x)
      rwa [res_Psi] at this)
    simp [hw, this]
  have wn : E4.IsSiegelUnipotentInvariant w := fun v hv x => by
    simp only [hw, uq (nH C M v * x) (u x) (by rw [rn v hv]; exact hu x)]
  have we : IsFixedByIdempotent f w := fun x => by
    classical
    obtain ⟨k, τ, c, h1, h2⟩ := exists_lagrange_interpolation_kType hf
    have : onK w x = ∑ j, ((c j).sum fun k' a => a * w (x * k'.1)) • τ j := funext fun κ => by
      have := lin (Finset.univ.sigma fun j => (c j).support) (fun p => c p.1 p.2 * τ p.1 κ)
        (fun p => x * p.2.1) (x * κ.1) (funext fun a => by
          have := congrFun (h2 _ (hΦ.2 (mH C M a.1 * x))) κ
          simp only [onK, mul_assoc] at this
          simp only [metaplecticLeviRestriction, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      simp only [onK, hw, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j)
  have wc : ∀ x : AdelicMetaplecticGroup C M, Continuous fun y => w (x * ((y, 1), 1)) := by
    have := levelThetaFixedPoints_fd hf hΦ.2
    obtain ⟨k, t, c, B, -, hc⟩ := E4.translate_expansion_bounded hΦ.1 (S := E4.CoverMaximalCompact C M) le_rfl
    refine E4.cont_of wg wn (fun x => wP x ▸ E2.ex_cont (hσ _ (gs _ _ (hu x)))) (t := fun j => (t j).1)
      (c := fun j y => (c j).sum fun x a => a * Φ (x * E4.realCoverInclusion y))
      (fun j => continuous_finsetSum _ fun x _ => continuous_const.mul (hΦ.1.2.1 x)) fun κ hκ => funext fun x => ?_
    have := lin Finset.univ (fun j => (c j).sum fun x a => a * Φ (x * E4.realCoverInclusion κ)) (fun j => x * (t j).1)
      (x * E4.realCoverInclusion κ) (funext fun a => by
        have := congrFun (hc _ hκ).1 (mH C M a.1 * x)
        simp only [rt, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp only [metaplecticLeviRestriction, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    simp [rt, hw, this]
  have wG := mem_G hf wg wc we
  exact ⟨w, ⟨E4.sec_iff.2 ⟨wG.1, levelThetaFixedPoints_fd hf we, wn, fun x => ⟨u x, gs _ _ (hu x), (wP x).symm⟩⟩, we⟩,
    fun x => wr x ▸ hu x⟩
abbrev LeviQuotientFunctionSpace (l : LeviMeasureData F S0 n) := ContinuousInvariantL2 ((ΓL F S0 _).subgroupOf (G1 F S0 (Fin n))) l.m.μ l.m.D
def Gr (l : LeviMeasureData F S0 n) [l.m.μ.IsMulRightInvariant] (σ σ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (h : σ ⊔ σ' ≤ LeviQuotientFunctionSpace l) :
    Submodule ℂ ((NormOneAdelicGL F S0 n → ℂ) × (NormOneAdelicGL F S0 n → ℂ)) where
  carrier := {p | p.1 ∈ LeviQuotientFunctionSpace l ∧ p.2 ∈ σ ∧ ∃ u' ∈ σ', ∀ χ ∈ σ ⊔ σ', innerProductOn l.m.μ l.m.D (p.1 - (p.2 + u')) χ = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, zero_mem _, fun χ _ => by simp [innerProductOn]⟩
  add_mem' := by
    rintro a b ⟨a1, a2, u, a3, a4⟩ ⟨b1, b2, v, b3, b4⟩
    have := l.m.haar
    refine ⟨add_mem a1 b1, add_mem a2 b2, u + v, add_mem a3 b3, fun χ hχ => ?_⟩
    have := innerProductOn_add_left (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))).2.2
      (sub_mem b1 (h (Submodule.add_mem_sup b2 b3))).2.2 (h hχ).2.2
    rw [a4 χ hχ, b4 χ hχ, add_zero] at this
    rw [← this]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; abel
  smul_mem' := by
    rintro c a ⟨a1, a2, u, a3, a4⟩
    have := l.m.haar
    refine ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, c • u, Submodule.smul_mem _ c a3, fun χ hχ => ?_⟩
    have := innerProductOn_smul_left (μ := l.m.μ) (D := l.m.D) c (a.1 - (a.2 + u)) χ
    rw [a4 χ hχ, mul_zero] at this
    rw [← this]; congr 1; simp [smul_sub]
theorem build_Gr [l.m.μ.IsMulRightInvariant] {du} (hf : Sec C M ρ du f) {σ σ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
    (h : σ ⊔ σ' ≤ LeviQuotientFunctionSpace l) (r : IsRightInvariantSpace σ) (r' : IsRightInvariantSpace σ') (hd : σ ⊓ σ' = ⊥) {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒢 f)
    (h3 : E4.IsSiegelUnipotentInvariant Φ) (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x)
    (hc : ∀ x, metaplecticLeviRestriction Φ x ∈ LeviQuotientFunctionSpace l)
    (pr : ∀ k : MetaplecticMaximalCompact C M, ∃ u ∈ σ ⊔ σ', ∀ χ ∈ σ ⊔ σ', innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ k.1 - u) χ = 0) :
    (∀ u, (0, u) ∈ Gr l σ σ' h → u = 0) ∧ ∃ w ∈ 𝒲 σ f false, ∀ x, (metaplecticLeviRestriction Φ x, metaplecticLeviRestriction w x) ∈ Gr l σ σ' h := by
  have := l.m.haar
  have g0 : ∀ u, (0, u) ∈ Gr l σ σ' h → u = 0 := by
    rintro u ⟨-, a2, v, a3, a4⟩
    have m := neg_mem (Submodule.add_mem_sup a2 a3)
    have := eq_zero_of_innerProductOn_self_eq_zero l.m.fd (h m) (by simpa using a4 _ m)
    have e : u = -v := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this)
    have : u ∈ σ ⊓ σ' := ⟨a2, e ▸ neg_mem a3⟩
    simpa [hd] using this
  refine ⟨g0, build hf (fun φ hφ => (h (Submodule.mem_sup_left hφ)).1) hΦ h3 h5 _ g0 ?_ (fun c u a => a.2.1)
    fun k => ?_⟩
  · rintro c u a ⟨a1, a2, v, a3, a4⟩
    refine ⟨rightTranslation_mem_continuousL2 l.m.fd a1 a, r a _ a2, rt a v, r' a _ a3, fun χ hχ => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hχ
    have m := Submodule.add_mem_sup (r a⁻¹ _ hx) (r' a⁻¹ _ hy)
    have := innerProductOn_rightTranslation l.m.fd (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))) (h m) a
    rw [a4 _ m] at this
    rw [← this]; congr 1; funext g; simp [rt]
  · obtain ⟨u, hu, e⟩ := pr k
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    exact ⟨x, hc _, hx, y, hy, e⟩
theorem proj (hs : InSpecL l) (hA : InAdmL l) (hr : CuspFormsRapidDecay l) (hρ : l.Cusp ρ) {du} (hf : Sec C M ρ du f)
    {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒟 l f)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) :
    ∃ w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true, ∀ x, metaplecticLeviRestriction (Φ - w) x ∈ 𝒵 l ρ := by
  have hn : 1 ≤ n := Nat.pos_of_neZero n
  have := l.m.haar
  have := hs.1
  have := KL_cpt (F := F) (S0 := S0) (n := n)
  have := T_fd hf
  have hρ' := E6.star_cusp hρ
  set ρ' := E6.starρ ρ
  obtain ⟨p1, p2, p3⟩ := D_props hΦ
  have le : ρ ⊔ ρ' ≤ LeviQuotientFunctionSpace l := sup_le (fun φ h => mem_continuousL2_of_mem_cuspidal (hρ.1.1 h)) fun φ h => mem_continuousL2_of_mem_cuspidal (hρ'.1.1 h)
  have pr : ∀ k : MetaplecticMaximalCompact C M, ∃ u ∈ ρ ⊔ ρ', ∀ χ ∈ ρ ⊔ ρ', innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ k.1 - u) χ = 0 := fun k => by
    obtain ⟨u, hu, e⟩ := proj_abs l.m.fd (LeviMaximalCompact S0 n) hρ.1 hρ'.1 (by
      rintro σ (rfl | rfl)
      exacts [hA _ hρ, hA _ hρ']) (mem_continuousL2_of_mem_cuspidal (p3 k.1).1) _ (res_type (E4.GenFn.gen p1.1) p2 p1.2 k)
    exact ⟨u, hu, fun χ hχ => by rw [innerProductOn_conj_symm, e χ hχ, map_zero]⟩
  have main : ∃ w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true, ∀ x, ∀ χ ∈ ρ ⊔ ρ',
      innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ x - metaplecticLeviRestriction w x) χ = 0 := by
    have ci : ClosedInv _ (𝒩L F S0 _) l.m.μ l.m.D (ρ ⊓ ρ') := ⟨fun φ h => hρ.1.1 h.1,
      fun g φ h => ⟨hρ.1.2.1 g φ h.1, hρ'.1.2.1 g φ h.2⟩, fun φ h a =>
        ⟨hρ.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.1, b.2⟩,
          hρ'.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.2, b.2⟩⟩⟩
    rcases hρ.2.2 _ inf_le_left ci with e | e
    · have le' : ρ' ⊔ ρ ≤ LeviQuotientFunctionSpace l := sup_comm ρ ρ' ▸ le
      obtain ⟨-, w1, a1, a2⟩ := build_Gr hf le hρ.1.2.1 hρ'.1.2.1 e p1 p2 h5 (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) pr
      obtain ⟨g0, w2, b1, b2⟩ := build_Gr hf le' hρ'.1.2.1 hρ.1.2.1 (inf_comm ρ ρ' ▸ e) p1 p2 h5
        (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (sup_comm ρ ρ' ▸ pr)
      refine ⟨w1 + w2, Submodule.add_mem_sup a1 (W_true (ρ := ρ) (f := f) hn ▸ b1), fun x => ?_⟩
      obtain ⟨c1, c2, v, c3, c4⟩ := a2 x
      have m : (metaplecticLeviRestriction Φ x, v) ∈ Gr l ρ' ρ le' := ⟨c1, c3, _, c2, fun χ hχ => by
        rw [add_comm]; exact c4 χ (sup_comm ρ' ρ ▸ hχ)⟩
      have : metaplecticLeviRestriction w2 x = v := sub_eq_zero.1 (g0 _ (by simpa using Submodule.sub_mem _ (b2 x) m))
      rw [metaplecticLeviRestriction_add, this]; exact c4
    · have e' : ρ ⊔ ρ' = ρ' ⊔ ⊥ := by rw [sup_bot_eq, sup_eq_right, ← e]; exact inf_le_right
      obtain ⟨-, w2, b1, b2⟩ := build_Gr hf (e' ▸ le) hρ'.1.2.1 (fun g φ h => by
        rw [Submodule.mem_bot] at h ⊢; rw [h]; rfl) (inf_bot_eq _) p1 p2 h5 (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (e' ▸ pr)
      refine ⟨w2, Submodule.mem_sup_right (W_true (ρ := ρ) (f := f) hn ▸ b1), fun x => ?_⟩
      obtain ⟨-, -, v, c3, c4⟩ := b2 x
      rw [(Submodule.mem_bot ℂ).1 c3, add_zero] at c4
      exact e' ▸ c4
  obtain ⟨w, hw, e⟩ := main
  have wD : w ∈ 𝒟 l f := (sup_le (fun _ => W_D hn hr hρ) fun _ => W_D hn hr hρ : _ ≤ 𝒟 l f) hw
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨q1, q2⟩ := (D_props (sub_mem hΦ wD)).2.2 x
  have e2 : metaplecticLeviRestriction (Φ - w) x = metaplecticLeviRestriction Φ x - metaplecticLeviRestriction w x := funext fun a => by simp [metaplecticLeviRestriction, mul_sub]
  refine ⟨q1, q2, fun φ hφ du => ?_⟩
  have k : ∀ χ ∈ ρ ⊔ ρ', innerProductOn l.m.μ l.m.D χ (metaplecticLeviRestriction (Φ - w) x) = 0 := fun χ hχ => by
    rw [innerProductOn_conj_symm, e2, e x χ hχ, map_zero]
  cases du
  · simpa [innerProductOn, E2.ex_coe] using k φ (Submodule.mem_sup_left hφ)
  · have := k _ (Submodule.mem_sup_right (E6.starφ_mem hφ))
    simpa [innerProductOn, ← E6.ex_starφ hn, E2.ex_coe] using this
omit [NeZero n] in
theorem inProj (hs : InSpecL l) (hA : InAdmL l) (hr : CuspFormsRapidDecay l) : All m l ε fun d =>
    ∀ Φ ∈ d.𝒟, (∀ t x, Φ (d.z t x) = Real.exp (d.ρ * t) * Φ x) → ∃ w ∈ d.𝒲, ∀ x, d.res (Φ - w) x ∈ d.𝒵 :=
  fun _ hρ _ _ hf S _ hΦ h5 =>
    have : NeZero n := ⟨by have := S.hn; omega⟩
    proj hs hA hr hρ hf hΦ h5
end EisensteinContinuation.C
end
end
section
open NumberField
namespace EisensteinContinuation
open SymplecticTransfer AdelicSymplecticBasics
theorem inEis_of_InH : EisensteinContinuation.C.StInEis := EisensteinContinuation.C.inEis_of stA eisensteinContinuation_holds
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
theorem inH_of (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) {ε : AdelicMetaplecticGroup C M → ℂ} (hn : 1 ≤ n) (hε : IsEps C M ε)
    (hm : InMeas m) (e2 : E2Siegel F S0) (hs : InSpecL l) (hb : InBddL l) (hA : D.InAdmL l) : EisensteinContinuation.C.MetaplecticHypotheses m l ε :=
  have hc := EisensteinContinuation.C.inConv (m := m) hε hs hb
  have hr := K.inRapL hn e2 hb
  have hd := D.inFd (m := m) (ε := ε) hA
  ⟨hm, hs, hb, EisensteinContinuation.C.inS e2 l hs, EisensteinContinuation.C.inQ, EisensteinContinuation.C.inI, hr, EisensteinContinuation.C.inSect hn, hd, EisensteinContinuation.C.inRoutine hε, hc, D.inApprox hd,
    D.inBound hε hm hc, K.inD hε hm hc, EisensteinContinuation.C.bruhatConstantTerms_of hε hm hs hb (EisensteinContinuation.C.inRoutine hε) hd (EisensteinContinuation.C.bruhatConstantTerm_holds l),
    fun ρ hρ du f hf S => ⟨K.constantTerm_mem_leviSpace e2 hε hm hs hc ρ hρ du f hf S, EisensteinContinuation.C.inProj hs hA hr ρ hρ du f hf S⟩⟩
theorem inEis_of (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) {ε : AdelicMetaplecticGroup C M → ℂ} (hn : 1 ≤ n) (hε : IsEps C M ε)
    (hm : InMeas m) (e2 : E2Siegel F S0) (hs : InSpecL l) (hb : InBddL l) (hA : D.InAdmL l) :
    InEis ψ M C l ε := inEis_of_InH m l ε hn hε (inH_of m l hn hε hm e2 hs hb hA)
end EisensteinContinuation
end
