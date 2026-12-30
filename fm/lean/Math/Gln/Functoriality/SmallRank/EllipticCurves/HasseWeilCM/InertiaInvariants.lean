import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.ParameterBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open TotallyRealModularity (Good)
open TotallyRealModularity.ConstantTraceCosets
open WeilDeligneTheory (ptV Z LocalInertiaGroup)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.IntegralJLocalFactor
variable {k : Fld} [NumberField k]

theorem core (mf : IsobaricModularityOverCMFields) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T' : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood)
    (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (B : EllipticTateModule.T.MinimalModelComparison) [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (A : AutomorphicTensorProduct.Isob k) (hM : IsIsobaricModular k W A) (v : AutomorphicTensorProduct.Pl k) (hj : TotallyRealModularity.IsJIntegralAt₂ W v) (ng : ¬ Good W v) :
    ∀ e ∈ LocalLanglandsCorrespondence.parI (ptV k v) A, ¬ WeilDeligneTheory.IsUnramifiedIrreducible e.1.1 := by
  intro e he u
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := goodAt_compare_good B W hW0 hP v hv
  have hJ := jIntegralAtPrime_of_jIntegral W v hj hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP hJ
  have AT := fun {g : G} {d : ℕ} => @generalLinearAtP₂ k _ mf I S T' X2 B X T fa _ W _ A hM v N fN hN g d
  obtain ⟨φ0, hφ0⟩ := exists_frob k (ptV k v).P
  have a1 : ∀ g, IsFrob k (ptV k v).P g → ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ 1) ∈ (ptV k v).P := fun g hg x => by
    rw [pow_one]; exact hg.2 x
  obtain ⟨K0, _, f0, z0, d2, _, _, _, _, _, _, hρ0⟩ := AT hφ0.1 (a1 _ hφ0) one_pos
  have hun : SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV k v) A) := unr_of z0 d2 (fun g hg => by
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
end ModularityOverCMFields.IntegralJLocalFactor
namespace ModularityOverCMFields.Zz

theorem locZcOf (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) : LocalFactorIntegralJReduction := by
  intro mf fa pg no k _ _ W _ A hM v hj ng
  refine ⟨TotallyRealModularity.UnramifiedQuadraticLocalFactors.not_mult W v hj, fun s => ?_⟩
  have hc := IntegralJLocalFactor.core mf I S T X2 fa pg no EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br W A hM v hj ng
  refine Multiset.prod_eq_one fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  exact if_neg (hc e he)
end ModularityOverCMFields.Zz
