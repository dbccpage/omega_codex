import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part03
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl Cusp UC resP)
open WeilDeligneTheory (ptV Z mv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.generalLinearAtP₂ (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch)
    (fa : TotallyRealFieldWithFrobeniusPower) [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π)
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k) (N : Fld) (fN : FiniteDimensional ℚ N)
    (gN : GalOver k N) (hN : ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → Ine (ptV k v).P ⊓ Gal K ≤ Gal N →
      ∃ a, EllipticTateModule.GoodAt K (W.map (algebraMap k Qb)) (ptV k v).P a) {g : G} {d : ℕ} (hgk : g ∈ Gal k)
    (hg : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) (d0 : 0 < d) :
    ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧ (∀ e ∈ AutomorphicRepresentationsGL.Cusp.par (ptV k v) π, e.1.2 = 0) ∧
      SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) = 2 ∧ ∃ (α β : ℂ) (b : ℤ), α * β = 1 ∧
        α + β = (b : ℂ) / (√((GaloisComparison.qq k (ptV k v).P ^ d : ℕ)) : ℝ) ∧
        (∀ (t : ℂˣ) (n : ℤ), Z (ptV k v) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) t (g ^ n) = α ^ (-n) + β ^ (-n)) ∧
        ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
          (l : Zb) ∉ (ptV k v).P → Unram K (ptV k v).P ρ ∧ (ρ g).val.trace = b := by
  have hP := (ptV k v).max
  obtain ⟨K, h, fK, tK, fr, qK, hI⟩ := fa k (ptV k v).P g N d hP hgk hg fN gN d0
  haveI : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨a₀, ga⟩ := hN K h fK hI
  obtain ⟨πK, hK, hMK, hb⟩ := (FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.bc hGA1) mf C sm B X T h W π hW hM
  let w : Pl K := (WeilDeligneTheory.ptP K fK (ptV k v).P hP).v
  have hw : (ptV k v).P.under (𝓞 K) = w.asIdeal := rfl
  have hK0 : (W.map (incl h)).Δ ≠ 0 := (W.map (incl h)).isUnit_Δ.ne_zero
  have BK := goodAt_compare_good B (W.map (incl h)) hK0 hP w hw
  rw [map_incl] at BK
  have gd : Good (W.map (incl h)) w := BK.2.2.2 a₀ ga
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := (AutomorphicRepresentationsGL.CM.over_iff h v w hw).2 (ptV k v).ov
  have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have ep := hb v w o
  let uK : UC K := ⟨⟨2, πK⟩, two_pos, hK.1⟩
  have pw := pu K uK w
  have sp : RamanujanSelberg.sph uK w := (hMK w gd).1
  have hu : SymmetricPowerDeduction.Loc.Unr (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π)) :=
    ep ▸ pw.1.1 sp
  have hs : SymmetricPowerDeduction.Loc.sat (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π)) =
      rt ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ)) :=
    (congrArg SymmetricPowerDeduction.Loc.sat ep.symm).trans ((pw.2 sp).trans (hMK w gd).2)
  obtain ⟨α, β, s1, s2, s3⟩ := exists_add_mul_roots_eq ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ))
  refine ⟨K, h, fK, res_zero ov hu, ?_, α, β, a (W.map (incl h)) w, s2, ?_, ?_, ?_⟩
  · have c := AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_card hu
    rw [hs, s3] at c
    rw [← WeilDeligneTheory.dim_restrictParameter WeilDeligneTheory.weil ov]
    exact c.symm
  · rw [s1, ← qK, show q w = GaloisComparison.qq K (ptV k v).P from BK.2.1.symm]
  · intro t n
    rw [trace_frobenius_pow_of_unramified_restriction v h w hw _ hu fr t n, hs, s3]
    simp
  · intro l _ e ρ hT hl
    have hTK : EllipticTateModule.Tate K (W.map (algebraMap k Qb)) e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti h hg)⟩
    obtain ⟨un, f⟩ := T l K _ e ρ _ _ BK.1 hTK hP (BK.2.2.1 gd) hl
    exact ⟨un, (f g fr).1⟩
end TotallyRealModularity.ConstantTraceCosets
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (ptV Z LocalInertiaGroup)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.core (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower) (pg : PotentiallyGoodReduction) (no : NeronOggShafarevichPotentiallyGood)
    (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (B : EllipticTateModule.T.MinimalModelComparison) [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k)
    (hj : IsJIntegralAt₂ W v) (ng : ¬ Good W v) : ∀ e ∈ AutomorphicRepresentationsGL.Cusp.par (ptV k v) π, ¬ WeilDeligneTheory.IsUnramifiedIrreducible e.1.1 := by
  intro e he u
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := goodAt_compare_good B W hW0 hP v hv
  have hJ := jIntegralAtPrime_of_jIntegral W v hj hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP hJ
  have AT := fun {g : G} {d : ℕ} => @FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.generalLinearAtP₂ hGA1 k _ mf C sm B X T pu fa _ W _ π hW hM v N fN gN hN g d
  obtain ⟨φ0, hφ0⟩ := exists_frob k (ptV k v).P
  have a1 : ∀ g, IsFrob k (ptV k v).P g → ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ 1) ∈ (ptV k v).P := fun g hg x => by
    rw [pow_one]; exact hg.2 x
  obtain ⟨K0, _, f0, z0, d2, _, _, _, _, _, _, hρ0⟩ := AT hφ0.1 (a1 _ hφ0) one_pos
  have hun : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) := unr_of z0 d2 (fun g hg => by
    obtain ⟨_, _, _, _, _, α, β, _, p, _, hZ, _⟩ := AT hg.1 (a1 g hg) one_pos
    exact ⟨α, β, p, hZ⟩) he u
  obtain ⟨l, lp, hl⟩ := ex_l _ hP
  haveI : Fact l.Prime := ⟨lp⟩
  obtain ⟨e', ρ, hT⟩ := ((X k _ Bk.1).2.2.2.2 l).1
  have hom : IsHom (Gal k) ρ := (((X k _ Bk.1).2.2.2.2 l).2 e' ρ hT).1
  have same : ∀ (g g' : G) (d : ℕ), g ∈ Gal k → g' ∈ Gal k →
      (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) →
      (∀ x : Zb, g' • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) → 0 < d →
      (ρ g).val.trace = (ρ g').val.trace := by
    intro g g' d hg hg' ag ag' d0
    obtain ⟨_, _, _, _, _, α, β, b, p, s, hZ, hr⟩ := AT hg ag d0
    obtain ⟨_, _, _, _, _, α', β', b', p', s', hZ', hr'⟩ := AT hg' ag' d0
    have D := isDeg_of (P := (ptV k v).P) hg ag
    have D' := isDeg_of (P := (ptV k v).P) hg' ag'
    have dg : WeilDeligneTheory.deg (ptV k v).k (ptV k v).P g = d := D.deg_eq
    have dg' : WeilDeligneTheory.deg (ptV k v).k (ptV k v).P g' = d := D'.deg_eq
    have z := hZ 1 1
    have z' := hZ' 1 1
    rw [zpow_one, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_unr hun 1 (WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, D⟩), dg, inv_sum p, s] at z
    rw [zpow_one, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_unr hun 1 (WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, D'⟩), dg', inv_sum p', s'] at z'
    have Q0 : ((√((GaloisComparison.qq k (ptV k v).P ^ d : ℕ)) : ℝ) : ℂ) ≠ 0 := by
      have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ k (ptV k v).P
      have : (0 : ℝ) < (GaloisComparison.qq k (ptV k v).P ^ d : ℕ) := by exact_mod_cast pow_pos (by omega) d
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    have e1 : (b : ℂ) = b' := (div_left_inj' Q0).1 (z.symm.trans z')
    have e2 : b = b' := by exact_mod_cast e1
    rw [(hr l e' ρ hT hl).2, (hr' l e' ρ hT hl).2, e2]
  have hφD : φ0 ∈ Dec (ptV k v).P := (WeilDeligneTheory.frob_loc hφ0).1
  have g2 : ∀ x : Zb, (φ0 * φ0) • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ 2) ∈ (ptV k v).P := fun x => by
    have h1 : φ0 • φ0 • x - (φ0 • x) ^ GaloisComparison.qq k (ptV k v).P ∈ (ptV k v).P := hφ0.2 _
    have h2 : φ0 • x - x ^ GaloisComparison.qq k (ptV k v).P ∈ (ptV k v).P := hφ0.2 x
    rw [← Ideal.Quotient.eq] at h1 h2 ⊢
    rw [mul_smul, h1, map_pow, h2, ← map_pow, ← pow_mul, pow_two]
  have hII : ∀ a ∈ LocalInertiaGroup k (ptV k v).P, ∀ b ∈ LocalInertiaGroup k (ptV k v).P, ρ (a * b) = ρ a * ρ b :=
    fun a ha b hb => hom a ha.2 b hb.2
  let H : Subgroup (GL (Fin 2) ℤ_[l]) :=
    { carrier := ρ '' (LocalInertiaGroup k (ptV k v).P : Set G)
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, hII a ha b hb⟩
      one_mem' := ⟨1, one_mem _, by simpa using hII 1 (one_mem _) 1 (one_mem _)⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, hom_inv hom ha.2⟩ }
  have hF : (H : Set (GL (Fin 2) ℤ_[l])).Finite := by
    have := WeilDeligneTheory.gal_fi f0
    exact fin_img _ (Gal K0) ρ hII fun g h1 h2 => (hρ0 l e' ρ hT hl).1 g ⟨h1.1, h2⟩
  have hφk := hφ0.1
  have ch := fin_triv H hF (ρ φ0) (by
      rintro _ ⟨τ, hτ, rfl⟩
      constructor
      · refine ⟨φ0 * τ * φ0⁻¹, WeilDeligneTheory.conj_II' (WeilDeligneTheory.frob_loc hφ0) hτ, ?_⟩
        rw [hom _ (mul_mem hφk hτ.2) _ (inv_mem hφk), hom _ hφk _ hτ.2, hom_inv hom hφk]
      · refine ⟨φ0⁻¹ * τ * φ0, WeilDeligneTheory.conj_mem_localInertiaGroup (WeilDeligneTheory.frob_loc hφ0) hτ, ?_⟩
        rw [hom _ (mul_mem (inv_mem hφk) hτ.2) _ hφk, hom _ (inv_mem hφk) _ hτ.2, hom_inv hom hφk]) (by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [← hom _ hφk _ hτ.2]
      exact same _ _ 1 (mul_mem hφk hτ.2) hφk (mul_inertia_smul_sub_pow_mem hφD (a1 _ hφ0) hτ.1) (a1 _ hφ0) one_pos) (by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [← hom _ hφk _ hφk, ← hom _ (mul_mem hφk hφk) _ hτ.2]
      exact same _ _ 2 (mul_mem (mul_mem hφk hφk) hτ.2) (mul_mem hφk hφk)
        (mul_inertia_smul_sub_pow_mem (mul_mem hφD hφD) g2 hτ.1) g2 two_pos)
  have un : Unram k (ptV k v).P ρ := fun g hg => ch _ ⟨g, hg, rfl⟩
  obtain ⟨b, gb⟩ := no l k _ e' ρ _ Bk.1 hT hP hl hJ un
  exact ng (Bk.2.2.2 b gb)
end TotallyRealModularity.ConstantTraceCosets
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.locZOf' : LocZOf' := by
  intro mf C _ sm _ pu fa pg no X T B k _ _ W _ π hW hM v hj ng
  refine ⟨UnramifiedQuadraticLocalFactors.not_mult W v hj, fun s => ?_⟩
  have hc := (FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.core hGA1) mf C sm pu fa pg no X T B W π hW hM v hj ng
  refine Multiset.prod_eq_one fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  exact if_neg (hc e he)
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.locZ : LocalFactorIntegralJ := (FurtherClosedImplications.ModularityImplications.locZOf' hGA1) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds potentiallyGoodReduction_holds neronOggShafarevichPotentiallyGood_holds
  EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace RankTwoModularityLifting
include hGA1 in
theorem _root_.FurtherClosedImplications.ClosedPatchingImplications.inOf (h₁ : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h₂ : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : In :=
  ⟨(ClosedImplications.TotallyRealBaseChange.gj hGA1), (ClosedImplications.TotallyRealBaseChange.ji hGA1), HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, (ClosedImplications.AuxiliaryAscent.A.M.galU hGA1) (ClosedImplications.TotallyRealBaseChange.gj hGA1) (ClosedImplications.TotallyRealBaseChange.ji hGA1) h₁, HilbertGaloisRepresentation.A.M.crisU h₂⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.ClosedPatchingImplications.stUMain (h₁ : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h₂ : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : TotallyRealModularity.SteinbergIwahoriEigenvector := stU ((FurtherClosedImplications.ClosedPatchingImplications.inOf hGA1) h₁ h₂)
end RankTwoModularityLifting
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace RankTwoModularityLifting.Top
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ClosedPatchingImplications.Top.stU : TotallyRealModularity.SteinbergIwahoriEigenvector := (FurtherClosedImplications.ClosedPatchingImplications.stUMain hGA1) hSBg.1 hSBg.2
end RankTwoModularityLifting.Top
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.locM : LocalFactorNonIntegralJ := locMOf (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds mulZ (FurtherClosedImplications.ClosedPatchingImplications.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.mainZ : HasseWeilTotallyReal := hasseWeilAssembly_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.closed_weightTwo_functionalEquation hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) cc gm goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.TateModuleCompatibility
variable {l : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.IntegralJLocalGlobalCompatibility.localGlobalCompatibility_of_j_integral (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction)
    (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower) (pg : PotentiallyGoodReduction) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k)
    [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v)
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : Pl k) (hl : (l : Zb) ∉ (ptV k v).P) (hj : IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have Bk := ConstantTraceCosets.goodAt_compare_good B W W.isUnit_Δ.ne_zero hP v hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP (ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv)
  have AT := fun {g : G} {d : ℕ} => @FurtherClosedImplications.ModularityImplications.BaseChangeLemmas.generalLinearAtP₂ hGA1 k _ mf C sm B X T pu fa _ W _ π hW hM v N fN gN hN g d
  have HR := ((X k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
  have := (ptV k v).fd
  obtain ⟨φ0, hφ0⟩ := WeilDeligneTheory.ex_frob k (ptV k v).P
  have := (ptV k v).max
  obtain ⟨g1, c1, -⟩ := pos_deg (x := ptV k v) (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0) (d := 1) (by have := WeilDeligneTheory.deg_frob hφ0; exact_mod_cast this)
  obtain ⟨K0, -, fK0, hz, hd2, α0, β0, b0, -, -, -, hρ0⟩ := AT g1 c1 one_pos
  refine weilDeligne_param_eq_at_place ρ ι HR.1 HR.2.1 hl _ (by rw [dimP_shift_eq]; exact hd2) (fun g hg hpos => ?_)
    ⟨fun _ e he => ?_, fun _ => ⟨K0, fK0, fun σ hσ hK => (hρ0 l e0 ρ hT hl).1 σ ⟨hσ.1, hK⟩⟩⟩
  · have hd : deg (ptV k v).k (ptV k v).P g = ((deg (ptV k v).k (ptV k v).P g).toNat : ℕ) := by omega
    obtain ⟨gk, gc, -⟩ := pos_deg hg hd
    obtain ⟨_, _, _, _, _, α, β, b, -, hs, hZ, hr⟩ := AT gk gc (by omega)
    have z1 := hZ (tau weil' (ptV k v) g⁻¹) (-1)
    rw [zpow_neg_one] at z1
    rw [(hr l e0 ρ hT hl).2, map_intCast, map_intCast, parameterCharacter_eq_invariant weil', AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_shift, z1,
      nrm_sqrt _ (by rw [deg_inv hg, hd])]
    have q0 : (0 : ℝ) < ((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) := by
      have := q_one (ptV k v); positivity
    have s0 : ((√((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 q0).ne'
    simp only [neg_neg, zpow_one]
    rw [hs]
    field_simp
    rfl
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 he
    exact hz a ha
end TotallyRealModularity.TateModuleCompatibility
end
end
