import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.LevelCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable (Z : LeafData₂AtEveryPrime p m)

abbrev tpβAtEveryPrime : Fin (m + 1) → (Fin Z.M.h → ℤ_[p]) → Z.G.CC := lev Z.j Z.β

abbrev levelRadiiAtEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : Fin (m + 1) → ℝ := rd p Z.R Z.δ n a

theorem leaf_beta_add_atEveryPrime (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : Z.β i (a + b) = Z.β i a + Z.β i b :=
  tangentForm_add_atEveryPrime Z.M Z.tan i a b

theorem beta_pow_smul_atEveryPrime (i : Fin (m + 1)) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i ((p : ℤ_[p]) ^ Z.j • a) = (p : Z.G.CC) ^ Z.j * Z.β i a := by
  refine (tan_smul_atEveryPrime Z.M Z.tan i _ a).trans ?_
  simp

theorem leaf_beta_galois_equivariant_atEveryPrime (σ : Z.Y.Γ) (i : Fin (m + 1)) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i (acZ p Z.M.act (Z.Y.res σ) a) = Z.Y.ch σ (Z.B.wt i) * σ • Z.β i a := Z.eqv σ i a

theorem prime_cast_ne_zero_constants_atEveryPrime : (p : Z.G.CC) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem lin_levelBeta_atEveryPrime : Lin Z.G.io (tpβAtEveryPrime Z) := by
  refine ⟨Z.tan.1, fun i => Fin.cases ⟨fun h => (Z.tan.2.2 0).1 (funext fun a => ?_), fun a => ?_⟩
    (fun i => ⟨(Z.tan.2.2 i.succ).1, (Z.tan.2.2 i.succ).2.1⟩) i⟩
  · exact (mul_eq_zero.1 (congrFun h a)).resolve_left (pow_ne_zero _ (prime_cast_ne_zero_constants_atEveryPrime Z))
  · change (p : Z.G.CC) ^ Z.j * Z.β 0 a = ∑ l, _ * ((p : Z.G.CC) ^ Z.j * Z.β 0 _)
    rw [show Z.β 0 a = _ from (Z.tan.2.2 0).2.1 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem levelBeta_add_atEveryPrime (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : tpβAtEveryPrime Z i (a + b) = tpβAtEveryPrime Z i a + tpβAtEveryPrime Z i b :=
  beta_add_of_lin Z.G.io (fun i => ((lin_levelBeta_atEveryPrime Z).2 i).2) i a b

theorem genZ_levelBeta_atEveryPrime : GenericAtAllScales (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z 0 0) := fun t i => by
  refine Fin.cases ⟨(Z.gen t 0).1, (Z.gen t 0).2.1, fun a => ?_⟩ (fun i => Z.gen t i.succ) i
  have h := (Z.gen (t - Z.j) 0).2.2 a
  have hp : (p : ℝ) ≠ 0 := (zero_lt_one.trans one_lt_prime_real₇).ne'
  change (p : ℝ) ^ t * _ * ‖(p : Z.G.CC) ^ Z.j * Z.β 0 a‖ ≠ _
  rw [norm_mul, norm_pow, Z.G.norm_p]
  convert h using 1
  simp only [pr, zpow_sub₀ hp, zpow_natCast, inv_pow]
  ring

theorem gen_levelBeta_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : Gen (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n a) := fun i => by
  rw [levelRadiiAtEveryPrime, rd_eq_pow_mul_rd_zero]
  exact generic_pow_mul_of_genericAtAllScales (genZ_levelBeta_atEveryPrime Z) i _

theorem generic_level_radius_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : Gen Z.β (levelRadiiAtEveryPrime Z n a) := fun i => by
  rw [levelRadiiAtEveryPrime, rd_eq_pow_mul_rd_zero]
  exact generic_pow_mul_of_genericAtAllScales Z.gen i _

abbrev tpGAtEveryPrime : Grp p Z.G.CC m := coordinateSystemGroup Z.Q1 (levelRadiiAtEveryPrime Z 0 0) (genZ_levelBeta_atEveryPrime Z)

def tpΦAtEveryPrime : PS m Z.G.CC ≃+* PS m Z.G.CC := substRingEquiv Z.Q1.l_zero Z.Q1.l_one

theorem coordChange_eq_sb_atEveryPrime (f : PS m Z.G.CC) : tpΦAtEveryPrime Z f = sb Z.Q1.l f := rfl

theorem coordChange_C_atEveryPrime (c : Z.G.CC) : tpΦAtEveryPrime Z (C c) = C c := coordSubst_C c

theorem coordChange_X_atEveryPrime (i : Fin (m + 1)) : tpΦAtEveryPrime Z (X i) = inV i (Z.Q1.l i) := coordSubst_X Z.Q1.l_zero i

theorem sp_coordChange_atEveryPrime (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : sp a (tpΦAtEveryPrime Z f) = tpΦAtEveryPrime Z (sp a f) := sp_sb_comm a Z.Q1.l_zero f

theorem group_radius_eq_rho_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) : (tpGAtEveryPrime Z).rad n a = fun i => Z.Q1.ρ i (levelRadiiAtEveryPrime Z n a i) := by
  funext i
  rw [levelRadiiAtEveryPrime, rd_eq_pow_mul_rd_zero]
  exact Fin.cases rfl (fun _ => rfl) i

theorem nm_coordChange_eq_nu_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : (tpGAtEveryPrime Z).nm n a (tpΦAtEveryPrime Z f) = Z.Q1.nu (levelRadiiAtEveryPrime Z n a) f := by
  rw [Grp.nm, group_radius_eq_rho_atEveryPrime]
  rfl

theorem group_radius_pos_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) : 0 < (tpGAtEveryPrime Z).rad n a i := by
  rw [group_radius_eq_rho_atEveryPrime]
  exact (Z.Q1.ρ_pos i _ (gen_levelBeta_atEveryPrime Z n a i)).1

theorem Le_coordChange_of_HLe_atEveryPrime {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n a) f K) :
    HasGaussNormLe ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z f) K := by
  rw [group_radius_eq_rho_atEveryPrime]
  exact Z.Q1.up _ (gen_levelBeta_atEveryPrime Z n a) f K hK hf

theorem isRestricted_coordChange_of_mem_Hl_atEveryPrime {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} (hf : f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n a)) :
    IsRestricted ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z f) := by
  obtain ⟨K, hK⟩ := hf
  exact (Le_coordChange_of_HLe_atEveryPrime Z (le_max_right K 0) (HLe_mono hK (le_max_left _ _))).1

theorem mem_Hl_of_isRestricted_coordChange_atEveryPrime {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} (hf : IsRestricted ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z f)) :
    f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n a) := by
  rw [group_radius_eq_rho_atEveryPrime] at hf
  obtain ⟨C, hC⟩ := Z.Q1.down _ (gen_levelBeta_atEveryPrime Z n a)
  obtain ⟨K, -, hK⟩ := Le_of_restr hf
  obtain ⟨f', e, h⟩ := hC _ K hK
  rw [(tpΦAtEveryPrime Z).injective (show tpΦAtEveryPrime Z f' = tpΦAtEveryPrime Z f from e)] at h
  exact ⟨_, h⟩

theorem mem_Hl_of_mem_DD_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) (n : ℕ) (a : Fin m → ℕ∞) :
    f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n a) := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf _ (generic_level_radius_atEveryPrime Z n a)
  have hr : ∀ i, 0 ≤ levelRadiiAtEveryPrime Z n a i := fun i => (gen_levelBeta_atEveryPrime Z n a i).1.le
  refine (holomorphicSubringOfExpAdd (tpβAtEveryPrime Z) _ hr expSeries_mul_expSeries (levelBeta_add_atEveryPrime Z)).sum_mem fun b hb => ?_
  obtain ⟨b', e⟩ := hT b hb
  have e2 : (fun i => Z.β i b) = fun i => tpβAtEveryPrime Z i ((Fin.cons b' fun _ => b : Fin (m + 1) → _) i) :=
    funext fun i => Fin.cases e (fun _ => rfl) i
  rw [br, e2]
  exact ⟨K, HLe_ex _ (hg b hb)⟩

theorem convergesOnOpenPolydisc_coordChange_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) : ConvergesOnOpenPolydisc₃ (tpΦAtEveryPrime Z f) := fun ρ hρ => by
  have h : ∀ᶠ n in atTop, ∀ i, ρ i ≤ (tpGAtEveryPrime Z).ρ i n :=
    eventually_all.2 fun i => (((tpGAtEveryPrime Z).ρ_lim i).eventually (lt_mem_nhds (hρ i).2)).mono fun _ => le_of_lt
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨K, -, hK⟩ := Le_of_restr (isRestricted_coordChange_of_mem_Hl_atEveryPrime Z (mem_Hl_of_mem_DD_atEveryPrime Z hf n 0))
  exact (Le_mono_r (fun i => (hρ i).1.le) (fun i => Fin.cases (hn 0) (fun i => hn i.succ) i) hK).1

theorem act_mem_DD_atEveryPrime (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) :
    Z.Y.act Z.B.wt σ f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  refine twist_mem_genericCharacterSums (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) _ (Z.Y.isom σ) _
    (fun i => norm_ch_eq_one Z.Y σ _) ?_ hf
  rintro a ⟨a', e⟩
  refine ⟨_, ⟨acZ p Z.M.act (Z.Y.res σ) a', ?_⟩, fun i => (Z.eqv σ i a).symm⟩
  rw [leaf_beta_galois_equivariant_atEveryPrime, leaf_beta_galois_equivariant_atEveryPrime, e, smul_mul', smul_pow']
  have : σ • (p : Z.G.CC) = p := map_natCast (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) p
  rw [this]
  ring

theorem exists_subst_galois_eq_character_mul_atEveryPrime (σ : Z.Y.Γ) (i : Fin (m + 1)) : ∃ u : PowerSeries Z.G.CC, (IsIntegralNoConstantTerm u ∧ ‖PowerSeries.coeff 1 u‖ = 1) ∧
    PowerSeries.subst u (PowerSeries.map (galoisOnConstants Z.Y σ : Z.G.CC →+* Z.G.CC) (Z.Q1.l i)) =
      PowerSeries.C (Z.Y.ch σ (Z.B.wt i)) * Z.Q1.l i := by
  refine exists_subst_map_eq_C_mul Z.Q1 (galoisOnConstants Z.Y σ) (Z.Y.isom σ) i _ (norm_ch_eq_one Z.Y σ _) fun a => ⟨acZ p Z.M.act (Z.Y.res σ) a, ?_⟩
  refine Fin.cases ?_ (fun i => Z.eqv σ i.succ a) i
  change (p : Z.G.CC) ^ Z.j * Z.β 0 _ = _ * galoisOnConstants Z.Y σ ((p : Z.G.CC) ^ Z.j * Z.β 0 a)
  rw [leaf_beta_galois_equivariant_atEveryPrime, map_mul, map_pow, map_natCast, mul_left_comm]
  rfl

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
