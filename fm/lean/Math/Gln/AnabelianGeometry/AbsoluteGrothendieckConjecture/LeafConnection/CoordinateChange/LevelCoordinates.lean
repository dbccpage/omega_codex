import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.GaloisTwists

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def levelParameter₂ (n : ℕ) (a : Fin m → ℕ∞) : Fin (m + 1) → ℕ := Fin.cons n fun i => n - (a i).toNat

theorem radius_exponent_le_level (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) : levelParameter₂ n a i ≤ n :=
  Fin.cases le_rfl (fun _ => Nat.sub_le _ _) i

theorem rd_eq_pow_mul_rd_zero (R : ℝ) (δ : Fin m → ℝ) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    rd p R δ n a i = (p : ℝ) ^ levelParameter₂ n a i * rd p R δ 0 0 i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [rd, levelParameter₂]
  · simp only [rd, levelParameter₂, Fin.cons_succ, Nat.zero_sub, pow_zero]
    ring

theorem rd_succ_eq_pr (R : ℝ) (δ : Fin m → ℝ) (n : ℕ) (a : Fin m → ℕ) (ha : ∀ i, a i ≤ n) :
    rd p R δ (n + 1) (fin a) = pr p 1 (rd p R δ n (fin a)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [rd, pr, Fin.cons_zero, zpow_one]
    ring
  · simp only [rd, pr, Fin.cons_succ, zpow_one, fin, ENat.toNat_natCast]
    rw [Nat.sub_add_comm (ha i)]
    ring

variable (Z : LeafData₂ p m)

abbrev tpβ : Fin (m + 1) → (Fin Z.M.h → ℤ_[p]) → Z.G.CC := lev Z.j Z.β
abbrev levelRadii (n : ℕ) (a : Fin m → ℕ∞) : Fin (m + 1) → ℝ := rd p Z.R Z.δ n a

theorem leaf_beta_add (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : Z.β i (a + b) = Z.β i a + Z.β i b :=
  tangentForm_add Z.M Z.tan i a b

theorem beta_pow_smul (i : Fin (m + 1)) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i ((p : ℤ_[p]) ^ Z.j • a) = (p : Z.G.CC) ^ Z.j * Z.β i a := by
  refine (tan_smul Z.M Z.tan i _ a).trans ?_
  simp

theorem leaf_beta_galois_equivariant (σ : Z.Y.Γ) (i : Fin (m + 1)) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i (acZ p Z.M.act (Z.Y.res σ) a) = Z.Y.ch σ (Z.B.wt i) * σ • Z.β i a := Z.eqv σ i a

theorem prime_cast_ne_zero_constants : (p : Z.G.CC) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem lin_levelBeta : Lin Z.G.io (tpβ Z) := by
  refine ⟨Z.tan.1, fun i => Fin.cases ⟨fun h => (Z.tan.2.2 0).1 (funext fun a => ?_), fun a => ?_⟩
    (fun i => ⟨(Z.tan.2.2 i.succ).1, (Z.tan.2.2 i.succ).2.1⟩) i⟩
  · exact (mul_eq_zero.1 (congrFun h a)).resolve_left (pow_ne_zero _ (prime_cast_ne_zero_constants Z))
  · change (p : Z.G.CC) ^ Z.j * Z.β 0 a = ∑ l, _ * ((p : Z.G.CC) ^ Z.j * Z.β 0 _)
    rw [show Z.β 0 a = _ from (Z.tan.2.2 0).2.1 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem levelBeta_add (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : tpβ Z i (a + b) = tpβ Z i a + tpβ Z i b :=
  beta_add_of_lin Z.G.io (fun i => ((lin_levelBeta Z).2 i).2) i a b

theorem genZ_levelBeta : GenericAtAllScales (tpβ Z) (levelRadii Z 0 0) := fun t i => by
  refine Fin.cases ⟨(Z.gen t 0).1, (Z.gen t 0).2.1, fun a => ?_⟩ (fun i => Z.gen t i.succ) i
  have h := (Z.gen (t - Z.j) 0).2.2 a
  have hp : (p : ℝ) ≠ 0 := (zero_lt_one.trans one_lt_prime_real₇).ne'
  change (p : ℝ) ^ t * _ * ‖(p : Z.G.CC) ^ Z.j * Z.β 0 a‖ ≠ _
  rw [norm_mul, norm_pow, Z.G.norm_p]
  convert h using 1
  simp only [pr, zpow_sub₀ hp, zpow_natCast, inv_pow]
  ring

theorem gen_levelBeta (n : ℕ) (a : Fin m → ℕ∞) : Gen (tpβ Z) (levelRadii Z n a) := fun i => by
  rw [levelRadii, rd_eq_pow_mul_rd_zero]
  exact generic_pow_mul_of_genericAtAllScales (genZ_levelBeta Z) i _

theorem generic_level_radius (n : ℕ) (a : Fin m → ℕ∞) : Gen Z.β (levelRadii Z n a) := fun i => by
  rw [levelRadii, rd_eq_pow_mul_rd_zero]
  exact generic_pow_mul_of_genericAtAllScales Z.gen i _

abbrev tpG : Grp p Z.G.CC m := coordinateSystemGroup Z.Q1 (levelRadii Z 0 0) (genZ_levelBeta Z)
def tpΦ : PS m Z.G.CC ≃+* PS m Z.G.CC := substRingEquiv Z.Q1.l_zero Z.Q1.l_one

theorem coordChange_eq_sb (f : PS m Z.G.CC) : tpΦ Z f = sb Z.Q1.l f := rfl
theorem coordChange_C (c : Z.G.CC) : tpΦ Z (C c) = C c := coordSubst_C c
theorem coordChange_X (i : Fin (m + 1)) : tpΦ Z (X i) = inV i (Z.Q1.l i) := coordSubst_X Z.Q1.l_zero i
theorem sp_coordChange (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : sp a (tpΦ Z f) = tpΦ Z (sp a f) := sp_sb_comm a Z.Q1.l_zero f

theorem group_radius_eq_rho (n : ℕ) (a : Fin m → ℕ∞) : (tpG Z).rad n a = fun i => Z.Q1.ρ i (levelRadii Z n a i) := by
  funext i
  rw [levelRadii, rd_eq_pow_mul_rd_zero]
  exact Fin.cases rfl (fun _ => rfl) i

theorem nm_coordChange_eq_nu (n : ℕ) (a : Fin m → ℕ∞) (f : PS m Z.G.CC) : (tpG Z).nm n a (tpΦ Z f) = Z.Q1.nu (levelRadii Z n a) f := by
  rw [Grp.nm, group_radius_eq_rho]
  rfl

theorem group_radius_pos (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) : 0 < (tpG Z).rad n a i := by
  rw [group_radius_eq_rho]
  exact (Z.Q1.ρ_pos i _ (gen_levelBeta Z n a i)).1

theorem Le_coordChange_of_HLe {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe (tpβ Z) (levelRadii Z n a) f K) :
    HasGaussNormLe ((tpG Z).rad n a) (tpΦ Z f) K := by
  rw [group_radius_eq_rho]
  exact Z.Q1.up _ (gen_levelBeta Z n a) f K hK hf

theorem isRestricted_coordChange_of_mem_Hl {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} (hf : f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z n a)) :
    IsRestricted ((tpG Z).rad n a) (tpΦ Z f) := by
  obtain ⟨K, hK⟩ := hf
  exact (Le_coordChange_of_HLe Z (le_max_right K 0) (HLe_mono hK (le_max_left _ _))).1

theorem mem_Hl_of_isRestricted_coordChange {n : ℕ} {a : Fin m → ℕ∞} {f : PS m Z.G.CC} (hf : IsRestricted ((tpG Z).rad n a) (tpΦ Z f)) :
    f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z n a) := by
  rw [group_radius_eq_rho] at hf
  obtain ⟨C, hC⟩ := Z.Q1.down _ (gen_levelBeta Z n a)
  obtain ⟨K, -, hK⟩ := Le_of_restr hf
  obtain ⟨f', e, h⟩ := hC _ K hK
  rw [(tpΦ Z).injective (show tpΦ Z f' = tpΦ Z f from e)] at h
  exact ⟨_, h⟩

theorem mem_Hl_of_mem_DD {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) (n : ℕ) (a : Fin m → ℕ∞) :
    f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z n a) := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf _ (generic_level_radius Z n a)
  have hr : ∀ i, 0 ≤ levelRadii Z n a i := fun i => (gen_levelBeta Z n a i).1.le
  refine (holomorphicSubringOfExpAdd (tpβ Z) _ hr expSeries_mul_expSeries (levelBeta_add Z)).sum_mem fun b hb => ?_
  obtain ⟨b', e⟩ := hT b hb
  have e2 : (fun i => Z.β i b) = fun i => tpβ Z i ((Fin.cons b' fun _ => b : Fin (m + 1) → _) i) :=
    funext fun i => Fin.cases e (fun _ => rfl) i
  rw [br, e2]
  exact ⟨K, HLe_ex _ (hg b hb)⟩

theorem convergesOnOpenPolydisc_coordChange {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) : ConvergesOnOpenPolydisc₃ (tpΦ Z f) := fun ρ hρ => by
  have h : ∀ᶠ n in atTop, ∀ i, ρ i ≤ (tpG Z).ρ i n :=
    eventually_all.2 fun i => (((tpG Z).ρ_lim i).eventually (lt_mem_nhds (hρ i).2)).mono fun _ => le_of_lt
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨K, -, hK⟩ := Le_of_restr (isRestricted_coordChange_of_mem_Hl Z (mem_Hl_of_mem_DD Z hf n 0))
  exact (Le_mono_r (fun i => (hρ i).1.le) (fun i => Fin.cases (hn 0) (fun i => hn i.succ) i) hK).1

theorem act_mem_DD (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) :
    Z.Y.act Z.B.wt σ f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  refine twist_mem_genericCharacterSums (leaf_beta_add Z) (zero_mem_powerDivisibleExponents (leaf_beta_add Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add Z) _) _ (Z.Y.isom σ) _
    (fun i => norm_ch_eq_one Z.Y σ _) ?_ hf
  rintro a ⟨a', e⟩
  refine ⟨_, ⟨acZ p Z.M.act (Z.Y.res σ) a', ?_⟩, fun i => (Z.eqv σ i a).symm⟩
  rw [leaf_beta_galois_equivariant, leaf_beta_galois_equivariant, e, smul_mul', smul_pow']
  have : σ • (p : Z.G.CC) = p := map_natCast (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) p
  rw [this]
  ring

theorem exists_subst_galois_eq_character_mul (σ : Z.Y.Γ) (i : Fin (m + 1)) : ∃ u : PowerSeries Z.G.CC, (IsIntegralNoConstantTerm u ∧ ‖PowerSeries.coeff 1 u‖ = 1) ∧
    PowerSeries.subst u (PowerSeries.map (galoisOnConstants Z.Y σ : Z.G.CC →+* Z.G.CC) (Z.Q1.l i)) =
      PowerSeries.C (Z.Y.ch σ (Z.B.wt i)) * Z.Q1.l i := by
  refine exists_subst_map_eq_C_mul Z.Q1 (galoisOnConstants Z.Y σ) (Z.Y.isom σ) i _ (norm_ch_eq_one Z.Y σ _) fun a => ⟨acZ p Z.M.act (Z.Y.res σ) a, ?_⟩
  refine Fin.cases ?_ (fun i => Z.eqv σ i.succ a) i
  change (p : Z.G.CC) ^ Z.j * Z.β 0 _ = _ * galoisOnConstants Z.Y σ ((p : Z.G.CC) ^ Z.j * Z.β 0 a)
  rw [leaf_beta_galois_equivariant, map_mul, map_pow, map_natCast, mul_left_comm]
  rfl

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
