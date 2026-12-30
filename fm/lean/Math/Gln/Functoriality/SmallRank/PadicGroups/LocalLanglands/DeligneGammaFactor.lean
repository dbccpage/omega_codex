import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Correspondence
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.mg
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl)
open LocalCoefficients.Loc (al)
open LocalCoefficients.BaseChangeRankOne (nmP)
variable {x y : Pt}

theorem gD_chQ_eq_g1 (A : GaloisWeilCharacterProperties) {ω : Chr x} (c : Continuous ω) (s : ℂ) :
    gD x (psi x) (chQ x ω) s = BaseChangeAndInduction.SupportCharacterSeparation.g1 x (ω * nu x s) := by
  have G := (WeilDeligneTheory.psi'.std x).2
  have dv1 : dv (chQ x ω) = chQ x ω⁻¹ := ((A x 0 0 0 0).2.2.2.2.1 ω ω c).2.2
  unfold gD
  rw [dv1, show parameterOfCharacter x (chQ x ω) = parameterOfQuasicharacter x ω from rfl, show parameterOfCharacter x (chQ x ω⁻¹) = parameterOfQuasicharacter x ω⁻¹ from rfl,
    LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 c G, LocalCoefficients.Loc.linv c, LocalCoefficients.Loc.linv (show Continuous ⇑ω⁻¹ from c.inv),
    BaseChangeAndInduction.SupportCharacterSeparation.g1, BaseChangeAndInduction.SupportCharacterSeparation.tt, E.tate_mul_normQuasicharacter, AutomorphicRepresentationsGL.Lc.zpow_cpow (ClassFieldsTheory.H.q_pos x), ClassFieldsTheory.H.residueCard_cast_eq, ← Complex.cpow_int_mul,
    BaseChangeAndInduction.SupportCharacterSeparation.al_mul_nu, BaseChangeAndInduction.SupportCharacterSeparation.inv_nu, BaseChangeAndInduction.SupportCharacterSeparation.al_mul_nu, mul_assoc (al ω⁻¹), ← Complex.cpow_neg_one,
    ← Complex.cpow_add _ _ (BaseChangeAndInduction.SupportCharacterSeparation.qne _)]
  congr 4
  · push_cast; ring
  · ring

theorem gam_ch_eq_deligneGamma (A : GaloisWeilCharacterProperties) {χ χ' : Chr x} (c : Continuous χ) (c' : Continuous χ') (s : ℂ) :
    gam (ch χ) (ch χ') (psi x) s = gD x (psi x) (chQ x (χ * χ')) s := by
  rw [BaseChangeAndInduction.SupportCharacterSeparation.gamma_charClass_charClass c c' s, gD_chQ_eq_g1 A (c.mul c') s]

def lambdaFactor (x y : Pt) (s : G) : ℂ :=
  standardEpsilon x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / standardEpsilon y (triv y.W)

theorem parC_resC_indC {s : G} (o : WeilDeligneTheory.Ov x y s) {b : Prop} {n : ℕ} {θ : G → ℂ} (h : IsSmoothCharacterBounded b y.k y.P n θ) :
    parameterOfCharacter x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)) = induceParameter₂ x y s (parameterOfCharacter y θ) :=
  Z_inj weil x (by
    funext t g
    obtain ⟨T, _, r, hr⟩ := o.reps weil
    rw [invariant_parameterOfCharacter weil x (o.ind weil h), Z_ind weil o hr, o.ind_eq weil hr h]
    exact Finset.sum_congr rfl fun τ _ => (invariant_parameterOfCharacter weil y h t _).symm)

theorem parC_dual (A : GaloisWeilCharacterProperties) {n : ℕ} {θ : G → ℂ} (h : IsCh x.k x.P n θ) : parameterOfCharacter x (dv θ) = dualP (parameterOfCharacter x θ) :=
  Z_inj weil x (by
    funext t g
    rw [invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((A x n 0 θ 0).1 h).2.2.1), Z_dual weil x, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 h)]
    rfl)

theorem gD_induced_character (A : GaloisWeilCharacterProperties) {s : G} (o : WeilDeligneTheory.Ov x y s) {θ : G → ℂ} (h : IsCh y.k y.P 1 θ) (z : ℂ) :
    gD x (psi x) (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)) z = lambdaFactor x y s * gD y (psi y) θ z := by
  have hi := (o.ind weil (isWeilCharacter_iff.1 h)).isWeilCharacter₂
  have d : parameterDim (parameterOfCharacter y θ) = 1 := Nat.cast_injective (R := ℂ) (by
    rw [Z_dim weil y, invariant_parameterOfCharacter weil y (isWeilCharacter_iff.1 h), (isWeilCharacter_iff.1 h).one])
  have e := E.epsilon_induceParameter ClassFieldsTheory.deligne41 WeilDeligneTheory.psi' o (parameterOfCharacter y θ) z
  rw [d, pow_one] at e
  unfold gD
  rw [parC_dual A hi, parC_dual A h, parC_resC_indC o (isWeilCharacter_iff.1 h), ← induceParameter_dual weil o, parameterLFactorInv_induceParameter weil o, parameterLFactorInv_induceParameter weil o]
  change parameterEpsilon _ z * _ / _ = _ * (parameterEpsilon _ z * _ / _)
  rw [e, lambdaFactor, mul_assoc, mul_div_assoc, mul_div_assoc]


theorem resC_chQ {s : G} (o : WeilDeligneTheory.Ov x y s) (μ : Chr x) :
    restrictConjCharacter y.W s (chQ x μ) = chQ y (μ.comp (nmP x y o.le)) := by
  funext g
  by_cases hg : g ∈ y.W
  · have h0 : g ∈ WW x.k y.P := o.leW weil hg
    have h1 : s⁻¹ * g * s ∈ x.W := (o.memW weil).1 h0
    rw [restrictConjCharacter_of_mem hg, chQ, chQ, subgroupExtendByZero_of_mem₂ _ h1, subgroupExtendByZero_of_mem₂ _ hg]
    have c1 := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).conj x y.P y.max o.mid.ov ⟨_, h1⟩ ⟨g, h0⟩ s o.mem o.eq (by simp [mul_assoc])
    have c2 := BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity o.mid_le ⟨g, hg⟩ h0
    rw [MonoidHom.comp_apply, ← c1]
    exact congrArg (fun a => ((μ a : ℂˣ) : ℂ)) c2.symm
  · rw [restrictConjCharacter_of_not_mem hg, chQ, subgroupExtendByZero_of_not_mem _ hg]

theorem chQ_conj_decomposition (μ : Chr x) (cμ : Continuous μ) {d : G} (hd : d ∈ x.D) (g : G) :
    chQ x μ (d⁻¹ * g * d) = chQ x μ g := by
  have hB : IsSmoothCharacterBounded False x.k x.P 1 (chQ x μ) := isWeilCharacter_iff.1 (((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).ch1 x _).2 ⟨μ, cμ, rfl⟩)
  rw [← invariant_parameterOfCharacter weil x hB 1, Z_cls weil _ 1 hd, invariant_parameterOfCharacter weil x hB]

theorem proj (A : GaloisWeilCharacterProperties) {s : G} (o : WeilDeligneTheory.Ov x y s) {ω : Chr y} (cω : Continuous ω) {μ : Chr x} (cμ : Continuous μ) :
    restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chQ y ω)) * chQ x μ =
      restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chQ y (ω * μ.comp (nmP x y o.le)))) := by
  have hR := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil
  have cN : Continuous (μ.comp (nmP x y o.le)) := cμ.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP o.mid_le)
  have h1 := isWeilCharacter_iff.1 ((hR.ch1 y _).2 ⟨ω, cω, rfl⟩)
  have h2 := isWeilCharacter_iff.1 ((hR.ch1 y _).2 ⟨ω * μ.comp (nmP x y o.le), cω.mul cN, rfl⟩)
  have hm : chQ y (ω * μ.comp (nmP x y o.le)) = chQ y ω * chQ y (μ.comp (nmP x y o.le)) :=
    ((A y 0 0 0 0).2.2.2.2.1 ω _ cω).2.1
  funext g
  obtain ⟨T, _, r, hr⟩ := o.reps weil
  by_cases hg : g ∈ x.W
  · rw [Pi.mul_apply, o.ind_eq weil hr h1, o.ind_eq weil hr h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hm, Pi.mul_apply]
    by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
    · have hd : s⁻¹ * r τ * s ∈ x.D := (weil.le x).2 ((o.memW weil).1 (hr.mem τ))
      rw [← resC_chQ o μ, restrictConjCharacter_of_mem e, ← chQ_conj_decomposition μ cμ hd g,
        show (s⁻¹ * r τ * s)⁻¹ * g * (s⁻¹ * r τ * s) = s⁻¹ * ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) * s by group]
    · rw [chQ, subgroupExtendByZero_of_not_mem _ e, zero_mul, zero_mul]
  · rw [Pi.mul_apply, restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg, zero_mul]


theorem key (A : GaloisWeilCharacterProperties) {s : G} (o : WeilDeligneTheory.Ov x y s) {ω : Chr y} (cω : Continuous ω) {μ : Chr x} (cμ : Continuous μ)
    (z : ℂ) : gD x (psi x) (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chQ y ω)) * chQ x μ) z =
      lambdaFactor x y s * gam (ch ω) (ch (μ.comp (nmP x y o.le))) (psi y) z := by
  have cN : Continuous (μ.comp (nmP x y o.le)) := cμ.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP o.mid_le)
  rw [proj A o cω cμ, gD_induced_character A o (((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).ch1 y _).2 ⟨ω * μ.comp (nmP x y o.le), cω.mul cN, rfl⟩) z,
    gam_ch_eq_deligneGamma A cω cN]

theorem lambdaFactor_ne_zero {s : G} (o : WeilDeligneTheory.Ov x y s) : lambdaFactor x y s ≠ 0 := by
  have t := isWeilCharacter_iff.1 (E.isCh_one_triv y)
  exact div_ne_zero (E.e_ne ClassFieldsTheory.deligne41 (WeilDeligneTheory.psi'.std x).2 (WeilDeligneTheory.psi'.sd x _ (WeilDeligneTheory.psi'.std x).2).1
    ⟨_, (o.ind weil t).isWeilCharacter₂⟩) (E.e_ne ClassFieldsTheory.deligne41 (WeilDeligneTheory.psi'.std y).2 (WeilDeligneTheory.psi'.sd y _ (WeilDeligneTheory.psi'.std y).2).1 ⟨1, t.isWeilCharacter₂⟩)

end mg
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.mg
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl)
open LocalCoefficients.BaseChangeRankOne (nmP)

theorem gam_tr {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : AutomorphicTensorProduct.Pl k) (χ : Hecke K)
    (Q : Ideal Zb) (hQ : Q.IsMaximal) (w : AutomorphicTensorProduct.Pl K) (hv : (PolarisedDeformation.pt K Q hQ).v = w) (μ : Chr (ptV k v)) (z : ℂ) :
    gam (ch (χ.loc (PolarisedDeformation.pt K Q hQ).v)) (ch (μ.comp (nmP (ptV k v) (PolarisedDeformation.pt K Q hQ) h))) (psi (PolarisedDeformation.pt K Q hQ)) z =
      gam (ch (lch χ w)) (ch (cN h w μ)) (ψv w) z := by
  subst hv
  rfl

def Dec : Prop := ∀ (k : Fld) [NumberField k] (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal), ∃ s : AutomorphicTensorProduct.Pl c.K → G,
    (∀ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ ∃ hw : (s w • P).IsMaximal, (PolarisedDeformation.pt c.K (s w • P) hw).v = w) ∧
    c.R P = ∑ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v,
      restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (hq c.χ (s w • P)))

theorem deligneGamma_sum (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (x : Pt) {ι : Type} (S : Finset ι) (θ : ι → G → ℂ)
    (h : ∀ i ∈ S, ∃ n, IC x n (θ i)) :
    (∃ n, IC x n (∑ i ∈ S, θ i)) ∧ gD x (psi x) (∑ i ∈ S, θ i) = ∏ i ∈ S, gD x (psi x) (θ i) := by
  have G := (WeilDeligneTheory.psi'.std x).2
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨0, (A x 0 0 0 0).2.2.1⟩, by simpa using (B x (psi x) 0 0 G (A x 0 0 0 0).2.2.1).2.1⟩
  | insert a S ha ih =>
    obtain ⟨⟨n, hn⟩, e⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self a S)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← e]
    exact ⟨⟨m + n, (((A x m n (θ a) _).1 hm).2.2.2.2.1 hn).1⟩, (B x (psi x) m (θ a) G hm).1 n _ hn⟩

theorem mGam_of (D : Dec) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) : TateDeligneGammaComparison := by
  intro k _ c P hP
  obtain ⟨s, hs, e⟩ := D k c P hP
  have hm : ∀ w, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul (s w) hP
  have o : ∀ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s w • P) (hm w)) (s w) :=
    fun w hw => ⟨c.le, (hs w hw).1, rfl⟩
  have hl : ∏ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, lambdaFactor (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s w • P) (hm w)) (s w) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w hw => lambdaFactor_ne_zero (o w hw)
  refine ⟨(∏ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, lambdaFactor (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s w • P) (hm w)) (s w))⁻¹,
    inv_ne_zero hl, fun μ cμ => Filter.Eventually.of_forall fun z => ?_⟩
  have hR := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil
  have hq' : ∀ w, hq c.χ (s w • P) = chQ (PolarisedDeformation.pt c.K (s w • P) (hm w)) (c.χ.loc _) := fun w => dif_pos (hm w)
  have hT : ∀ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, ∃ n, IC (PolarisedDeformation.pt k P hP) n
      (restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (hq c.χ (s w • P))) *
        chQ (PolarisedDeformation.pt k P hP) μ) := fun w hw => by
    rw [hq' w]
    have h1 := ((o w hw).ind weil (isWeilCharacter_iff.1 ((hR.ch1 _ _).2 ⟨_, AutomorphicRepresentationsGL.Hecke.loc_cont c.χ _, rfl⟩))).isWeilCharacter₂
    have h2 : IC (PolarisedDeformation.pt k P hP) 1 (chQ (PolarisedDeformation.pt k P hP) μ) := (hR.ch1 _ _).2 ⟨μ, cμ, rfl⟩
    exact ⟨_, (((A _ _ 1 _ _).1 h1).2.2.2.2.1 h2).2.1⟩
  have hw_eq : ∀ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v,
      gD (PolarisedDeformation.pt k P hP) (psi _) (restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P))
        (hq c.χ (s w • P))) * chQ (PolarisedDeformation.pt k P hP) μ) z =
      lambdaFactor (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s w • P) (hm w)) (s w) *
        gam (BaseChangeAndInduction.ch (lch c.χ w)) (BaseChangeAndInduction.ch (cN c.le w μ)) (ψv w) z := fun w hw => by
    obtain ⟨hw', hv⟩ := (hs w hw).2
    rw [hq' w]
    exact (key A (o w hw) (AutomorphicRepresentationsGL.Hecke.loc_cont c.χ _) cμ z).trans
      (congrArg _ (gam_tr c.le _ c.χ _ (hm w) w hv μ z))
  show _ = _ * gD (PolarisedDeformation.pt k P hP) (psi _) (c.R P * chQ (PolarisedDeformation.pt k P hP) μ) z
  rw [e, Finset.sum_mul, (deligneGamma_sum A B _ _ _ hT).2, Finset.prod_apply, Finset.prod_congr rfl hw_eq,
    Finset.prod_mul_distrib, inv_mul_cancel_left₀ hl]

end mg
end LocalLanglandsCorrespondence
end
end
section
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence

theorem mGam (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) : TateDeligneGammaComparison :=
  mg.mGam_of (fun k _ c P hP => by
    obtain ⟨s, hs, e⟩ := ml.decomp c P hP
    exact ⟨s, fun w hw => ⟨(hs w hw).1, WeilDeligneTheory.max_smul (s w) hP,
      IsDedekindDomain.HeightOneSpectrum.ext (hs w hw).2⟩, e⟩) A B

end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace continuous_galois_character_reciprocity
variable {x : Pt} {n m : ℕ} {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)}
theorem hy (h : IsSch x s) : AutomorphicRepresentationsGL.ZelevinskyClassification.SupercuspidalParamHypotheses x s := ⟨LocalCoefficients.wlf, h, LocalHarmonicAnalysis.badulescu_renard_langlands_classification, LocalHarmonicAnalysis.z91, LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂⟩
theorem rc' (h : IsSch x s) : IsRec' x (AutomorphicRepresentationsGL.ZelevinskyClassification.rc s) := AutomorphicRepresentationsGL.ZelevinskyClassification.isRec (hy h) LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂
theorem rr (S : SupercuspidalCorrespondenceExists) : IsRec x (AutomorphicRepresentationsGL.rec' x) := (LocalCoefficients.recs S).1 x
theorem ri {r : RecFun x} (R : IsRec x r) {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    r _ ρ = r _ ρ' :=
  R.iso _ _ (.refl _) ρ ρ' h (AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso _ _) e)
theorem gen {ψ : AddChar x.K Circle} (gp : GoodPsi x ψ) {ρ : Rp (GLv (Fin n) x.v)} (c : SC ρ) : Generic ρ ψ :=
  LocalHarmonicAnalysis.Ja.sc_gen gp.1 gp.2 c
theorem uniq (S : SupercuspidalCorrespondenceExists) (h : IsSch x s) (n : ℕ) : ∀ ρ : Rp (GLv (Fin n) x.v), SC ρ →
    AutomorphicRepresentationsGL.ZelevinskyClassification.rc s _ ρ = AutomorphicRepresentationsGL.rec' x _ ρ := by
  have R := rr (x := x) S
  have R' := rc' h
  induction n using Nat.strong_induction_on with | h n ih =>
  intro ρ c
  rcases (Nat.succ_le_of_lt c.1).eq_or_lt with rfl | hn
  · obtain ⟨χ, a, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one c.2.1
    rw [AutomorphicRepresentationsGL.Ld.r_iso R' c.2.1 (AutomorphicRepresentationsGL.Lc.RIso.symm i), ri R c.2.1 (AutomorphicRepresentationsGL.Lc.RIso.symm i), R'.gl1 χ a, R.gl1 χ a]
  obtain ⟨a, u, e⟩ := (R.sc _ ρ ⟨⟨0, c.1⟩⟩ c.2.1).1 c.2.2
  obtain ⟨ρ', g', e'⟩ := R'.surj (Fin n) (AutomorphicRepresentationsGL.rec' x _ ρ) (R.dim _ ρ c.2.1)
  have s' : SC ρ' := AutomorphicRepresentationsGL.Ld.sc_of R' (LocalCoefficients.wlf.laws x) g' (e'.trans e)
  have gp := (WeilDeligneTheory.psi'.std x).2
  rw [← e']
  refine AutomorphicRepresentationsGL.Ld.r_iso R' c.2.1 (LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31 x n ρ ρ' _ hn c s' gp fun m τ l k P Pd ε P' Pd' ε' a b => funext fun z => ?_)
  rw [R'.pairE _ _ _ _ _ _ _ _ s' k gp b, e', ih m l τ k]
  exact (R.pair n m ρ τ _ P Pd ε c.1 k.1 c.2.1 k.2.1 gp (gen gp c) (gen gp k) a z).2.2
theorem chP_rc_eq_ch (h : IsSch x s) {ρ : Rp (GLv (Fin n) x.v)} (c : SC ρ) : chP x (AutomorphicRepresentationsGL.ZelevinskyClassification.rc s _ ρ) = ch (s n ρ) := by
  obtain ⟨d, p⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_cuspidalParameter h c
  rw [p.rc (hy h), p.2]
  simp [chP, WeilDeligneTheory.seg]
end continuous_galois_character_reciprocity
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace continuous_galois_character_reciprocity
variable {x : Pt} {n m : ℕ} {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {a b : Cl x}
  {ψ : AddChar x.K Circle} {S T : Multiset (Cl x)}
theorem sc_out (h : Cu a) : SC a.out.2 := by
  have e := LocalHarmonicAnalysis.LinkedSegments.cl_out a
  obtain ⟨n, σ, c, e'⟩ := id h
  have g : a.out.2.Good := LocalHarmonicAnalysis.LinkedSegments.good_cl (e'.trans e.symm) c.2.1
  have p := h.pos
  rw [← e, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g] at p
  exact ⟨by simpa using p, g, LocalHarmonicAnalysis.LinkedSegments.Cu.sc (e.symm ▸ h)⟩
theorem wc_eq_ch_out (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (ha : Cu a) : wc x a = WeilDeligneTheory.ch (s _ a.out.2) := by
  rw [wc, ← uniq Z h _ _ (sc_out ha), chP_rc_eq_ch h (sc_out ha)]
theorem wc_cl_eq_ch (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) {ρ : Rp (GLv (Fin n) x.v)} (c : SC ρ) : wc x (cl ρ) = WeilDeligneTheory.ch (s n ρ) := by
  have ha : Cu (cl ρ) := ⟨_, _, c, rfl⟩
  obtain ⟨e, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl ρ))
  have := (rr (x := x) Z).iso _ _ e _ ρ (sc_out ha).2.1 i
  rw [wc, this, ← uniq Z h _ _ c, chP_rc_eq_ch h c]
theorem irC_wc (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (ha : Cu a) : IrC x (dm a) (wc x a) := by
  obtain ⟨n, σ, c, rfl⟩ := id ha
  rw [wc_cl_eq_ch Z h c, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card c.2.1, Fintype.card_fin]
  exact ⟨_, (h.irr _ _ c).1, (h.irr _ _ c).2, rfl⟩
theorem wc_twist (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (ha : Cu a) {μ : Chr x} (k : Continuous μ) :
    wc x (tw μ a) = wc x a * chQ x μ := by
  have c := sc_out ha
  rw [tw, wc_cl_eq_ch Z h (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist c k), h.tw _ _ _ c k, wc_eq_ch_out Z h ha]
theorem wc_thc_eq_dv (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (ha : Cu a) : wc x (mirrorClass a) = dv (wc x a) := by
  have c := sc_out ha
  have gp := (WeilDeligneTheory.psi'.std x).2
  have g' := AutomorphicRepresentationsGL.Red.good_dual₂ c.2.1
  have e : mirrorClass a = cl (AutomorphicRepresentationsGL.Red.th a.out.2) := (LocalHarmonicAnalysis.LinkedSegments.class_reindex _ g').symm
  have cu : Cu (mirrorClass a) := ha.dualClass_supercuspidal
  have c' : SC (AutomorphicRepresentationsGL.Red.th a.out.2) := ⟨c.1, AutomorphicRepresentationsGL.Lc.good_reidx _ g', LocalHarmonicAnalysis.LinkedSegments.Cu.sc (e ▸ cu)⟩
  rw [e, wc_cl_eq_ch Z h c', wc_eq_ch_out Z h ha]
  funext g
  exact h.dual _ _ _ c c' (AutomorphicRepresentationsGL.Ld.sc_unit c gp.1 gp.2).2 g
theorem wc_ch_eq_chQ (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) {χ : Chr x} (k : Continuous χ) : wc x (ch χ) = chQ x χ := by
  have c := LocalCoefficients.Loc.sc_chr k
  rw [BaseChangeAndInduction.ch, wc_cl_eq_ch Z h c]
  exact (congrArg subgroupExtendByZero₃ (funext fun w => by
    rw [← h.cc _ _ χ c (fun z => congrArg (fun u => (χ u : ℂ) • (1 : Module.End ℂ ℂ))
      (Units.ext (by simp [Matrix.GeneralLinearGroup.scalar]) : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) z) = z)) w,
      Matrix.det_fin_one, Matrix.trace_fin_one])).symm
theorem gam_eq_deligneGamma (A : GaloisWeilCharacterProperties) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (gp : GoodPsi x ψ) (ha : Cu a) (hb : Cu b) :
    gam a b ψ = gD x ψ (wc x a * wc x b) := by
  have c := sc_out ha
  have c' := sc_out hb
  have R := rr (x := x) Z
  have ge := gen gp c
  have ge' := gen gp c'
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE c.1 c'.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good gp.1 gp.2 c.2.1 ge) (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good gp.1 gp.2 c'.2.1 ge')
  have e : tenP (AutomorphicRepresentationsGL.rec' x _ a.out.2) (AutomorphicRepresentationsGL.rec' x _ b.out.2) = parameterOfCharacter x (wc x a * wc x b) := by
    rw [wc_eq_ch_out Z h ha, wc_eq_ch_out Z h hb, AutomorphicRepresentationsGL.ZelevinskyClassification.rc_pair (hy h) c c', uniq Z h _ _ c, uniq Z h _ _ c']
  have ic := iso.isWeilChar_mul_of_properties A (iso.ic_of_irC_of_galA A (irC_wc Z h ha)) (iso.ic_of_irC_of_galA A (irC_wc Z h hb))
  funext z
  have p := R.pair _ _ _ _ ψ P Pd ε c.1 c'.1 c.2.1 c'.2.1 gp ge ge' L
  have p1 := p z
  have p2 := p (1 - z)
  rw [e] at p1 p2
  show rankinSelbergGammaFactor a.out.2 b.out.2 ψ z = _
  rw [(BaseChangeAndInduction.gamLE x _ _ _ _ ψ c.1 c'.1 gp c.2.1 c'.2.1 ge ge').1 P Pd ε L z, gD, mg.parC_dual A ic, p1.2.2]
  exact congrArg₂ _ (congrArg _ p1.1) p2.2.1
def SupportCharacterSum (x : Pt) (S : Multiset (Cl x)) : G → ℂ := (S.map (wc x)).sum
theorem ic_rk_Wc (A : GaloisWeilCharacterProperties) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (c : AllCuspidal S) : IC x (rk S) (SupportCharacterSum x S) := by
  induction S using Multiset.induction_on with
  | empty => simpa [SupportCharacterSum, rk] using iso.isWeilChar_zero_of_properties A
  | cons a S ih =>
    have := iso.isWeilChar_add_of_properties A (iso.ic_of_irC_of_galA A (irC_wc Z h (c a (Multiset.mem_cons_self a S)))) (ih fun b m => c b (Multiset.mem_cons_of_mem m))
    simpa [SupportCharacterSum, rk] using this
theorem gm1 (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (gp : GoodPsi x ψ) (ha : Cu a) (c : AllCuspidal T) (z : ℂ) :
    (T.map fun b => gam a b ψ z).prod = gD x ψ (wc x a * SupportCharacterSum x T) z := by
  have ia := iso.ic_of_irC_of_galA A (irC_wc Z h ha)
  induction T using Multiset.induction_on with
  | empty =>
    simp [SupportCharacterSum, (B x ψ 0 0 gp (iso.isWeilChar_zero_of_properties A)).2.1]
  | cons b T ih =>
    have c' : AllCuspidal T := fun b m => c b (Multiset.mem_cons_of_mem m)
    have hb := c b (Multiset.mem_cons_self b T)
    have e : wc x a * SupportCharacterSum x (b ::ₘ T) = wc x a * wc x b + wc x a * SupportCharacterSum x T := by simp [SupportCharacterSum, mul_add]
    rw [e, iso.deligneGamma_add B gp (iso.isWeilChar_mul_of_properties A ia (iso.ic_of_irC_of_galA A (irC_wc Z h hb))) (iso.isWeilChar_mul_of_properties A ia (ic_rk_Wc A Z h c')),
      Multiset.map_cons, Multiset.prod_cons, ih c', gam_eq_deligneGamma A Z h gp ha hb]
    rfl
theorem gmM (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (gp : GoodPsi x ψ) (c : AllCuspidal S) (c' : AllCuspidal T) (z : ℂ) :
    multisetGammaFactor S T ψ z = gD x ψ (SupportCharacterSum x S * SupportCharacterSum x T) z := by
  induction S using Multiset.induction_on with
  | empty =>
    simp [SupportCharacterSum, multisetGammaFactor, (B x ψ 0 0 gp (iso.isWeilChar_zero_of_properties A)).2.1]
  | cons a S ih =>
    have c1 : AllCuspidal S := fun b m => c b (Multiset.mem_cons_of_mem m)
    have ha := c a (Multiset.mem_cons_self a S)
    have e : SupportCharacterSum x (a ::ₘ S) * SupportCharacterSum x T = wc x a * SupportCharacterSum x T + SupportCharacterSum x S * SupportCharacterSum x T := by simp [SupportCharacterSum, add_mul]
    have := ih c1
    rw [multisetGammaFactor] at this
    rw [e, iso.deligneGamma_add B gp (iso.isWeilChar_mul_of_properties A (iso.ic_of_irC_of_galA A (irC_wc Z h ha)) (ic_rk_Wc A Z h c')) (iso.isWeilChar_mul_of_properties A (ic_rk_Wc A Z h c1) (ic_rk_Wc A Z h c')),
      multisetGammaFactor, Multiset.map_cons, Multiset.prod_cons, this, gm1 A B Z h gp ha c']
    rfl
theorem W_tw (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (c : AllCuspidal S) {μ : Chr x} (k : Continuous μ) :
    SupportCharacterSum x (S.map (tw μ)) = SupportCharacterSum x S * chQ x μ := by
  induction S using Multiset.induction_on with
  | empty => simp [SupportCharacterSum]
  | cons a S ih =>
    have := ih fun b m => c b (Multiset.mem_cons_of_mem m)
    simp only [SupportCharacterSum, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_apply] at this ⊢
    rw [this, wc_twist Z h (c a (Multiset.mem_cons_self a S)) k, add_mul]
theorem weilParam_map_dualClass (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (c : AllCuspidal S) : SupportCharacterSum x (S.map mirrorClass) = dv (SupportCharacterSum x S) := by
  induction S using Multiset.induction_on with
  | empty => simp [SupportCharacterSum]; rfl
  | cons a S ih =>
    have := ih fun b m => c b (Multiset.mem_cons_of_mem m)
    simp only [SupportCharacterSum, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_apply] at this ⊢
    rw [this, wc_thc_eq_dv Z h (c a (Multiset.mem_cons_self a S))]
    rfl
end continuous_galois_character_reciprocity
open continuous_galois_character_reciprocity
theorem recF (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (_ : RecS) : ReciprocityFamilyProperties := fun Z x ψ gp => by
  obtain ⟨s, h⟩ := Z x
  refine ⟨⟨gp, fun p m => ⟨m.1, ?_⟩, fun p m => ⟨m.1.map_dualClass_allCuspidal, ?_⟩, ⟨?_, ?_⟩, fun p m q m' => ⟨1, one_ne_zero, fun μ k => MeromorphicEq.of_eq fun z => ?_⟩⟩, ?_, ?_⟩
  · rw [m.2]; exact ic_rk_Wc A Z h m.1
  · rw [show (duP p).2 = dv p.2 from rfl, m.2]; exact (weilParam_map_dualClass Z h m.1).symm
  · simpa [AllCuspidal] using cuspidal_charClass (x := x) (χ := 1) continuous_const
  · simp [wc_ch_eq_chQ Z h (χ := 1) continuous_const]
  · rw [gmM A B Z h gp (m.1.tw k) m'.1, W_tw Z h m.1 k, m.2, m'.2, one_mul]
    congr 1
    show SupportCharacterSum x p.1 * chQ x μ * SupportCharacterSum x q.1 = SupportCharacterSum x p.1 * SupportCharacterSum x q.1 * chQ x μ
    ring
  · rintro n θ ⟨σ, i, j, rfl⟩
    obtain ⟨ρ, c, e⟩ := h.surj n σ i j
    exact ⟨({cl ρ}, WeilDeligneTheory.ch σ), 0, .base _ ⟨fun a m => by
      rw [Multiset.mem_singleton.1 m]; exact ⟨_, _, c, rfl⟩, by simp [wc_cl_eq_ch Z h c, e]⟩, .zero, by simp⟩
  · exact fun a ha => ⟨wc x a, .base _ ⟨fun b m => by rw [Multiset.mem_singleton.1 m]; exact ha, by simp⟩⟩
theorem recI (A : GaloisWeilCharacterProperties) (I : Iso) (E : IrreducibleCharSingleClass) (As : Asm) (_ : RecS) : SpanMemReciprocityFamily := fun Z x ψ 𝓑 P Sn T p hp => by
  obtain ⟨s, h, hs⟩ := As x ψ 𝓑 P Sn T
  obtain ⟨f, f1, f2⟩ := (E x ψ 𝓑 P Sn).2 p hp
  have ok := iso.ok_of_sp A P hp
  refine ⟨ok.1, ?_⟩
  rw [← f2]
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  have ha := ok.1 a m
  have k := hs _ _ (sc_out ha)
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_out, ← wc_eq_ch_out Z h ha] at k
  exact iso.cl_uniq A I P (f1 a m).1 k (f1 a m).2 (irC_wc Z h ha)
end LocalLanglandsCorrespondence
end
end
