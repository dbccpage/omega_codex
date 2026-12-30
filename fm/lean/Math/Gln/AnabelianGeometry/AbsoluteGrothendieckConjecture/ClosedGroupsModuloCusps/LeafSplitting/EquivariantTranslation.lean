import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionEquivariance

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem pow_appr_eq_pow_of_dvd_sub {h n : ℕ} {ζ : Fin h → ℂ_[p]} (hn : ∀ i, ζ i ^ p ^ n = 1) (j : Fin h) (c : ℤ_[p]) (k : ℕ)
    (hd : (p : ℤ_[p]) ^ n ∣ c - k) : ζ j ^ (PadicInt.appr c n) = ζ j ^ k := by
  have hz : ∀ i, ‖ζ i - 1‖ < 1 := norm_torsionPoint_sub_one_lt_one ⟨n, hn⟩
  have e : c = (k : ℤ_[p]) + (c - k) := by ring
  rw [← taylorCoeff_zero_pw_eq_pow_appr hn, e, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_add, taylorCoeff_zero_mul hz, taylorCoeff_zero_pw_natCast hn,
    AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.eval_binomialSeries_eq_one_of_rootOfUnity n _ j (by simpa using hn j) _ hd, mul_one]

theorem evZ_th_eq_of_sub_single_mem_pA {h n : ℕ} {ζ : Fin h → ℂ_[p]} (hn : ∀ i, ζ i ^ p ^ n = 1) (i : Fin h) (a : Fin h → ℤ_[p])
    (ha : a - Pi.single i 1 ∈ pA p h n) : evZ p ζ (iA p (th p a)) = ζ i := by
  rw [evZ_th_eq_prod_pow_appr hn, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [pow_appr_eq_pow_of_dvd_sub hn i _ 1 (by simpa using ha i), pow_one]
  · rw [pow_appr_eq_pow_of_dvd_sub hn j _ 0 (by simpa [Pi.single_eq_of_ne hj] using ha j), pow_zero]

variable {Z : LeafData₂ p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPoint Z lam ζ)
include hd

theorem torsion_exists_pow_prime_pow_eq_one : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1 := let ⟨n, _, h, _⟩ := hd.tor; ⟨n, h⟩
theorem torsion_pow_level_eq_one (i : Fin Z.M.h) : ζ i ^ p ^ Z.j = 1 := by
  obtain ⟨n, hn, h, -⟩ := hd.tor
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, pow_add, pow_mul, h, one_pow]

theorem shift_actA_comm {σ : padicInertiaSubgroup p} (hσ : σ ∈ Z.B.H0) {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) :
    shift p ζ (semilinearSeriesAction₂ p Z.M.act σ f) = semilinearSeriesAction₂ p Z.M.act σ (shift p ζ f) := by
  obtain ⟨n, -, h, h2⟩ := hd.tor
  exact (torsionShift_pshC_comm (σ : padicAbsGaloisGroup p) (openActionMatrixEntry p Z.M.act σ) ⟨n, h⟩ ζ fun i => by
    rw [(h2 σ hσ).1 i, evZ_th_eq_of_sub_single_mem_pA h i _ (by rw [← latticeAction_single_one]; exact (h2 σ hσ).2 _)]).2 f hf

def translatedLeafRestriction : openDiscConvergentSubring p Z.M.h →+* PS m Z.G.CC := (leafRestrictionRingHom Z.G.io Z.β).comp (openDiscShiftRingHom (torsion_exists_pow_prime_pow_eq_one hd))
theorem translatedLeafRestriction_apply (f : openDiscConvergentSubring p Z.M.h) : translatedLeafRestriction hd f = onL Z.G.io Z.β (shift p ζ f) := leafRestrictionRingHom_apply _ _ _
def iwasawaToTranslatedLeaf : padicIntMvPowerSeries p Z.M.h →+* PS m Z.G.CC := (leafRestrictionRingHom Z.G.io Z.β).comp (iwasawaShiftRingHom (torsion_exists_pow_prime_pow_eq_one hd))
theorem iwasawaToTranslatedLeaf_apply (g : padicIntMvPowerSeries p Z.M.h) : iwasawaToTranslatedLeaf hd g = onL Z.G.io Z.β (shift p ζ (zA p g)) := leafRestrictionRingHom_apply _ _ _
theorem onL_shift_mem_S {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) : onL Z.G.io Z.β (shift p ζ f) ∈ m0_S Z :=
  leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin Z) (shift_H (torsion_exists_pow_prime_pow_eq_one hd) hf)
theorem iwasawaToTranslatedLeaf_mem_S (g : padicIntMvPowerSeries p Z.M.h) : iwasawaToTranslatedLeaf hd g ∈ m0_S Z := by
  rw [iwasawaToTranslatedLeaf_apply]; exact onL_shift_mem_S hd (zA_mem_H g)

theorem onL_shift_actA_eq_tau (σ : Z.Y.Γ) {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) :
    onL Z.G.io Z.β (shift p ζ (semilinearSeriesAction₂ p Z.M.act (Z.Y.res σ) f)) = m0_τ Z σ (onL Z.G.io Z.β (shift p ζ f)) := by
  rw [shift_actA_comm hd (Z.Y.res_mem σ) hf, leafRestriction_galoisAction]
theorem iwasawaToTranslatedLeaf_act_eq_tau (σ : Z.Y.Γ) (g : padicIntMvPowerSeries p Z.M.h) :
    iwasawaToTranslatedLeaf hd (openActionSubst p Z.M.act (Z.Y.res σ) g) = m0_τ Z σ (iwasawaToTranslatedLeaf hd g) := by
  rw [iwasawaToTranslatedLeaf_apply, iwasawaToTranslatedLeaf_apply, ← onL_shift_actA_eq_tau hd σ (zA_mem_H g), O.action_eq_powerSeriesActionRingHom, W71.Du.powerSeriesAction_map_zc]

theorem exists_iwasawaToTranslatedLeaf_th_eq_C_mul_br (a : Fin Z.M.h → ℤ_[p]) : ∃ c : Z.G.CC, c ^ p ^ Z.j = 1 ∧
    iwasawaToTranslatedLeaf hd (th p a) = MvPowerSeries.C c * br Z.β a := by
  refine ⟨Z.G.io (evZ p ζ (iA p (th p a))), by rw [← map_pow, torsion_evZ_iA_th_pow_eq_one (torsion_pow_level_eq_one hd), map_one], ?_⟩
  rw [iwasawaToTranslatedLeaf_apply, ← iA_eq_zA, torsionShift_iA_th (torsion_exists_pow_prime_pow_eq_one hd), onL_mul, onL_C, iA_eq_zA, tan_th Z.M (m0_hT Z), br]

omit hd in
theorem br_prime_pow_smul (a : Fin Z.M.h → ℤ_[p]) (k : ℕ) : br Z.β ((p : ℤ_[p]) ^ k • a) = br Z.β a ^ p ^ k := by
  have e : ∀ n : ℕ, br Z.β (n • a) = br Z.β a ^ n := fun n => by
    induction n with
    | zero => simpa using character_zero₂ (m0_add Z)
    | succ k ih => rw [succ_nsmul, character_add₂ (m0_add Z), ih, pow_succ]
  rw [← e, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem iwasawaToTranslatedLeaf_th_pow (a : Fin Z.M.h → ℤ_[p]) : iwasawaToTranslatedLeaf hd (th p a) ^ p ^ Z.j = br Z.β ((p : ℤ_[p]) ^ Z.j • a) := by
  obtain ⟨c, h1, h2⟩ := exists_iwasawaToTranslatedLeaf_th_eq_C_mul_br hd a
  rw [h2, mul_pow, ← map_pow, h1, map_one, one_mul, br_prime_pow_smul]

omit hd
variable (Z lam)
def lambdaOnLeaf : PS m Z.G.CC := onL Z.G.io Z.β (OpenSubgroupModule.lg p lam)
theorem lambdaOnLeaf_mem_S : lambdaOnLeaf Z lam ∈ m0_S Z := leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin Z) (sum_log_mem_H lam)
variable {Z lam}
theorem tau_lambdaOnLeaf (hd : IsFixedTorsionPoint Z lam ζ) (σ : Z.Y.Γ) : m0_τ Z σ (lambdaOnLeaf Z lam) = lambdaOnLeaf Z lam := by
  rw [lambdaOnLeaf, ← leafRestriction_galoisAction, hd.lam_fix _ (m0_res_mem Z σ)]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
