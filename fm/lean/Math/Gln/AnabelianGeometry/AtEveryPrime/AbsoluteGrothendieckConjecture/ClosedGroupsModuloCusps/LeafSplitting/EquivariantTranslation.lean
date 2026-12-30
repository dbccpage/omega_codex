import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.EquivariantTranslation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)
include hd

theorem torsion_exists_pow_prime_pow_eq_one_atEveryPrime : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1 := let ⟨n, _, h, _⟩ := hd.tor; ⟨n, h⟩

theorem torsion_pow_level_eq_one_atEveryPrime (i : Fin Z.M.h) : ζ i ^ p ^ Z.j = 1 := by
  obtain ⟨n, hn, h, -⟩ := hd.tor
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, pow_add, pow_mul, h, one_pow]

theorem shift_actA_comm_atEveryPrime {σ : padicInertiaSubgroup p} (hσ : σ ∈ Z.B.H0) {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) :
    shift p ζ (semilinearSeriesAction₂ p Z.M.act σ f) = semilinearSeriesAction₂ p Z.M.act σ (shift p ζ f) := by
  obtain ⟨n, -, h, h2⟩ := hd.tor
  exact (torsionShift_pshC_comm (σ : padicAbsGaloisGroup p) (openActionMatrixEntry p Z.M.act σ) ⟨n, h⟩ ζ fun i => by
    rw [(h2 σ hσ).1 i, evZ_th_eq_of_sub_single_mem_pA h i _ (by rw [← latticeAction_single_one]; exact (h2 σ hσ).2 _)]).2 f hf

def iwasawaToTranslatedLeafAtEveryPrime : padicIntMvPowerSeries p Z.M.h →+* PS m Z.G.CC := (leafRestrictionRingHom Z.G.io Z.β).comp (iwasawaShiftRingHom (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd))

theorem iwasawaToTranslatedLeaf_apply_atEveryPrime (g : padicIntMvPowerSeries p Z.M.h) : iwasawaToTranslatedLeafAtEveryPrime hd g = onL Z.G.io Z.β (shift p ζ (zA p g)) := leafRestrictionRingHom_apply _ _ _

theorem onL_shift_mem_S_atEveryPrime {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) : onL Z.G.io Z.β (shift p ζ f) ∈ m0_S_atEveryPrime Z :=
  leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin_atEveryPrime Z) (shift_H (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd) hf)

theorem iwasawaToTranslatedLeaf_mem_S_atEveryPrime (g : padicIntMvPowerSeries p Z.M.h) : iwasawaToTranslatedLeafAtEveryPrime hd g ∈ m0_S_atEveryPrime Z := by
  rw [iwasawaToTranslatedLeaf_apply_atEveryPrime]; exact onL_shift_mem_S_atEveryPrime hd (zA_mem_H g)

theorem onL_shift_actA_eq_tau_atEveryPrime (σ : Z.Y.Γ) {f : padicComplexPowerSeries p Z.M.h} (hf : f ∈ openDiscConvergentSubring p Z.M.h) :
    onL Z.G.io Z.β (shift p ζ (semilinearSeriesAction₂ p Z.M.act (Z.Y.res σ) f)) = m0_τ_atEveryPrime Z σ (onL Z.G.io Z.β (shift p ζ f)) := by
  rw [shift_actA_comm_atEveryPrime hd (Z.Y.res_mem σ) hf, leafRestriction_galoisAction_atEveryPrime]

theorem iwasawaToTranslatedLeaf_act_eq_tau_atEveryPrime (σ : Z.Y.Γ) (g : padicIntMvPowerSeries p Z.M.h) :
    iwasawaToTranslatedLeafAtEveryPrime hd (openActionSubst p Z.M.act (Z.Y.res σ) g) = m0_τ_atEveryPrime Z σ (iwasawaToTranslatedLeafAtEveryPrime hd g) := by
  rw [iwasawaToTranslatedLeaf_apply_atEveryPrime, iwasawaToTranslatedLeaf_apply_atEveryPrime, ← onL_shift_actA_eq_tau_atEveryPrime hd σ (zA_mem_H g), O.action_eq_powerSeriesActionRingHom, W71.Du.powerSeriesAction_map_zc]

theorem exists_iwasawaToTranslatedLeaf_th_eq_C_mul_br_atEveryPrime (a : Fin Z.M.h → ℤ_[p]) : ∃ c : Z.G.CC, c ^ p ^ Z.j = 1 ∧
    iwasawaToTranslatedLeafAtEveryPrime hd (th p a) = MvPowerSeries.C c * br Z.β a := by
  refine ⟨Z.G.io (evZ p ζ (iA p (th p a))), by rw [← map_pow, torsion_evZ_iA_th_pow_eq_one (torsion_pow_level_eq_one_atEveryPrime hd), map_one], ?_⟩
  rw [iwasawaToTranslatedLeaf_apply_atEveryPrime, ← iA_eq_zA, torsionShift_iA_th (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd), onL_mul, onL_C, iA_eq_zA, tan_th_atEveryPrime Z.M (m0_hT_atEveryPrime Z), br]

omit hd in
theorem br_prime_pow_smul_atEveryPrime (a : Fin Z.M.h → ℤ_[p]) (k : ℕ) : br Z.β ((p : ℤ_[p]) ^ k • a) = br Z.β a ^ p ^ k := by
  have e : ∀ n : ℕ, br Z.β (n • a) = br Z.β a ^ n := fun n => by
    induction n with
    | zero => simpa using character_zero₂ (m0_add_atEveryPrime Z)
    | succ k ih => rw [succ_nsmul, character_add₂ (m0_add_atEveryPrime Z), ih, pow_succ]
  rw [← e, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem iwasawaToTranslatedLeaf_th_pow_atEveryPrime (a : Fin Z.M.h → ℤ_[p]) : iwasawaToTranslatedLeafAtEveryPrime hd (th p a) ^ p ^ Z.j = br Z.β ((p : ℤ_[p]) ^ Z.j • a) := by
  obtain ⟨c, h1, h2⟩ := exists_iwasawaToTranslatedLeaf_th_eq_C_mul_br_atEveryPrime hd a
  rw [h2, mul_pow, ← map_pow, h1, map_one, one_mul, br_prime_pow_smul_atEveryPrime]
omit hd
variable (Z lam)

def lambdaOnLeafAtEveryPrime : PS m Z.G.CC := onL Z.G.io Z.β (OpenSubgroupModule.lg p lam)

theorem lambdaOnLeaf_mem_S_atEveryPrime : lambdaOnLeafAtEveryPrime Z lam ∈ m0_S_atEveryPrime Z := leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin_atEveryPrime Z) (sum_log_mem_H lam)
variable {Z lam}

theorem tau_lambdaOnLeaf_atEveryPrime (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ) (σ : Z.Y.Γ) : m0_τ_atEveryPrime Z σ (lambdaOnLeafAtEveryPrime Z lam) = lambdaOnLeafAtEveryPrime Z lam := by
  rw [lambdaOnLeafAtEveryPrime, ← leafRestriction_galoisAction_atEveryPrime, hd.lam_fix _ (m0_res_mem_atEveryPrime Z σ)]

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
