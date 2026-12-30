import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.NormConditions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.LevelCoordinates

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem nu_sc_one_and_coordChange_sc_one_atEveryPrime (hN : CoordinateNormProperties p) {n : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ n) {f : PS m Z.G.CC}
    (hf : f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n (fin a))) : sc p 1 f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z (n + 1) (fin a)) ∧
      Z.Q1.nu (levelRadiiAtEveryPrime Z (n + 1) (fin a)) (sc p 1 f) = Z.Q1.nu (levelRadiiAtEveryPrime Z n (fin a)) f ∧
      tpΦAtEveryPrime Z (sc p 1 f) = (tpGAtEveryPrime Z).P (tpΦAtEveryPrime Z f) := by
  have g1 := gen_levelBeta_atEveryPrime Z (n + 1) (fin a)
  rw [levelRadiiAtEveryPrime, rd_succ_eq_pr _ _ _ _ ha] at g1 ⊢
  exact (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta_atEveryPrime Z) (gen_levelBeta_atEveryPrime Z n (fin a))).2.1 g1 f hf

theorem scale_succ₂_atEveryPrime (t : ℕ) (f : PS m Z.G.CC) : sc p (t + 1) f = sc p 1 (sc p t f) := by
  ext I
  simp only [sc, coeff_seriesTwist, RingHom.id_apply, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow]
  congr 2
  funext i
  ring

theorem nu_sc_and_coordChange_sc_eq_iterate_atEveryPrime (hN : CoordinateNormProperties p) {n : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ n) {f : PS m Z.G.CC}
    (hf : f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z n (fin a))) (t : ℕ) : sc p t f ∈ HolomorphicFunctions (tpβAtEveryPrime Z) (levelRadiiAtEveryPrime Z (n + t) (fin a)) ∧
      Z.Q1.nu (levelRadiiAtEveryPrime Z (n + t) (fin a)) (sc p t f) = Z.Q1.nu (levelRadiiAtEveryPrime Z n (fin a)) f ∧
      tpΦAtEveryPrime Z (sc p t f) = (tpGAtEveryPrime Z).P^[t] (tpΦAtEveryPrime Z f) := by
  induction t with
  | zero =>
    have e : sc p 0 f = f := by
      ext I
      simp [sc, coeff_seriesTwist]
    rw [e]
    exact ⟨hf, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := nu_sc_one_and_coordChange_sc_one_atEveryPrime Z hN (n := n + t) (fun i => (ha i).trans (Nat.le_add_right _ _)) ih.1
    rw [scale_succ₂_atEveryPrime, Function.iterate_succ_apply', ← ih.2.1, ← ih.2.2]
    exact ⟨h1, h2, h3⟩

theorem norm_succ_P_eq_norm_atEveryPrime (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ) (f : PS m Z.G.CC) (ha : ∀ i, a i ≤ n)
    (hf : IsRestricted ((tpGAtEveryPrime Z).rad n (fin a)) f) : (tpGAtEveryPrime Z).nm (n + 1) (fin a) ((tpGAtEveryPrime Z).P f) = (tpGAtEveryPrime Z).nm n (fin a) f := by
  obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
  obtain ⟨-, h2, h3⟩ := nu_sc_one_and_coordChange_sc_one_atEveryPrime Z hN ha (mem_Hl_of_isRestricted_coordChange_atEveryPrime Z hf)
  rw [← h3, nm_coordChange_eq_nu_atEveryPrime, nm_coordChange_eq_nu_atEveryPrime, h2]

theorem levelBeta_zero_atEveryPrime (i : Fin (m + 1)) : tpβAtEveryPrime Z i 0 = 0 := additiveForm_apply_zero (levelBeta_add_atEveryPrime Z) i

theorem Le_rad_coordChange_X_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    HasGaussNormLe ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z (X i)) (levelRadiiAtEveryPrime Z n a i) :=
  Le_coordChange_of_HLe_atEveryPrime Z (gen_levelBeta_atEveryPrime Z n a i).1.le (HLe_X (levelBeta_zero_atEveryPrime Z) (fun i => (gen_levelBeta_atEveryPrime Z n a i).1.le) i)

theorem le_nm_coordChange_X_zero_atEveryPrime (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) : levelRadiiAtEveryPrime Z n a 0 ≤ (tpGAtEveryPrime Z).nm n a (tpΦAtEveryPrime Z (X 0)) := by
  have hX := (gaussLe_X (CC := Z.G.CC) (fun i => (gen_levelBeta_atEveryPrime Z n a i).1.le) 0).1
  rw [nm_coordChange_eq_nu_atEveryPrime, (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta_atEveryPrime Z) (gen_levelBeta_atEveryPrime Z n a)).1 _ hX]
  have h := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single 0 1)
  simpa using h

def eulerCoeffNewCoordsAtEveryPrime (i : Fin (m + 1)) : PowerSeries Z.G.CC := PowerSeries.C (Z.B.wt i : Z.G.CC) * Z.Q1.l i * Z.Q1.dd i

theorem Le1_eulerCoeffNewCoords_of_Le1_atEveryPrime {ρ K : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (i : Fin (m + 1)) (hl : BoundedOnClosedDisc ρ (Z.Q1.l i) K) :
    BoundedOnClosedDisc ρ (eulerCoeffNewCoordsAtEveryPrime Z i) (1 * K * ‖PowerSeries.coeff 1 (Z.Q1.l i)‖⁻¹) :=
  boundedOnClosedDisc_mul h0 (boundedOnClosedDisc_mul h0 (boundedOnClosedDisc_mono (boundedOnClosedDisc_C ρ _) (IsUltrametricDist.norm_intCast_le_one _ _)) hl)
    (boundedOnClosedDisc_of_coeff_le h0 h1 (Z.Q1.invDerivLe i))

theorem Le1_rad_eulerCoeffNewCoords_atEveryPrime (hN : CoordinateNormProperties p) {μ0 : ℝ} (hS : Z.Small μ0) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    BoundedOnClosedDisc ((tpGAtEveryPrime Z).rad n a i) (eulerCoeffNewCoordsAtEveryPrime Z i) (μ0 * (tpGAtEveryPrime Z).nm n a (tpGAtEveryPrime Z).s * (tpGAtEveryPrime Z).rad n a i) := by
  have hl := Le_rad_coordChange_X_atEveryPrime Z n a i
  rw [coordChange_X_atEveryPrime] at hl
  have hρ : (tpGAtEveryPrime Z).rad n a i = (tpGAtEveryPrime Z).ρ i (levelParameter₂ n a i) := Fin.cases rfl (fun _ => rfl) i
  refine boundedOnClosedDisc_mono (Le1_eulerCoeffNewCoords_of_Le1_atEveryPrime Z (group_radius_pos_atEveryPrime Z n a i).le (hρ ▸ (tpGAtEveryPrime Z).ρ_lt _ _) i (boundedOnClosedDisc_of_Le_inVariable hl)) ?_
  have hs := le_nm_coordChange_X_zero_atEveryPrime Z hN n a
  rw [coordChange_X_atEveryPrime] at hs
  change _ ≤ (tpGAtEveryPrime Z).nm n a (tpGAtEveryPrime Z).s at hs
  have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_prime_real₇
  have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (tpGAtEveryPrime Z).rad n a i := by
    rw [hρ]
    refine le_trans ?_ ((tpGAtEveryPrime Z).ρ_mono i (Nat.zero_le _))
    change _ ≤ Z.Q1.ρ i ((p : ℝ) ^ 0 * _)
    rw [pow_zero, one_mul]
    exact Z.ρ1_ge i
  have hpp : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
  have hR : 0 < Z.R := by simpa [rd] using radius_pos_of_genericAtAllScales Z.gen 0
  have hμ : 0 ≤ μ0 := le_trans (by positivity) hS.1
  have key : ∀ d c : ℝ, 0 ≤ d → 0 ≤ c → d * ((p : ℝ) ^ (1 / 2 : ℝ) * c) ≤ μ0 → levelRadiiAtEveryPrime Z n a i ≤ d * levelRadiiAtEveryPrime Z n a 0 →
      1 * levelRadiiAtEveryPrime Z n a i * c ≤ μ0 * (tpGAtEveryPrime Z).nm n a (tpGAtEveryPrime Z).s * (tpGAtEveryPrime Z).rad n a i := fun d c hd hc h2 h3 => by
    have h0 := (gen_levelBeta_atEveryPrime Z n a 0).1.le
    calc 1 * levelRadiiAtEveryPrime Z n a i * c ≤ d * levelRadiiAtEveryPrime Z n a 0 * c := by rw [one_mul]; gcongr
      _ = d * ((p : ℝ) ^ (1 / 2 : ℝ) * c) * levelRadiiAtEveryPrime Z n a 0 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        linear_combination (-(d * levelRadiiAtEveryPrime Z n a 0 * c)) * hpp
      _ ≤ _ := mul_le_mul (mul_le_mul h2 hs h0 hμ) h1 (by positivity) (mul_nonneg hμ (h0.trans hs))
  revert key
  refine Fin.cases (fun key => key 1 _ zero_le_one (by positivity) (by rw [one_mul]; exact hS.1) (one_mul _).ge)
    (fun i key => ?_) i
  have hδ : 0 < Z.δ i := (mul_pos_iff_of_pos_right hR).1 (by simpa only [rd, Fin.cons_succ, Nat.zero_sub, pow_zero, one_mul] using radius_pos_of_genericAtAllScales Z.gen i.succ)
  refine key (Z.δ i) _ hδ.le (by positivity) (hS.2 i) ?_
  simp only [levelRadiiAtEveryPrime, rd, Fin.cons_succ, Fin.cons_zero]
  gcongr
  · exact one_lt_prime_real₇.le
  · exact Nat.sub_le _ _

theorem q_mem_DD_powerDivisibleExponents_atEveryPrime : Z.q ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  let D := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _)
  exact D.mul_mem (X_mem_genericCharacterSums (leaf_beta_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (leaf_beta_add_atEveryPrime Z) _) 0)
    (D.sub_mem (character_mem_genericCharacterSums ⟨_, beta_pow_smul_atEveryPrime Z 0 _⟩) D.one_mem)

theorem nm_coordChange_q_sub_sp_top_lt_atEveryPrime (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) :
    (tpGAtEveryPrime Z).nm n a (tpΦAtEveryPrime Z Z.q - sp ⊤ (tpΦAtEveryPrime Z Z.q)) < (tpGAtEveryPrime Z).nm n a (sp ⊤ (tpΦAtEveryPrime Z Z.q)) := by
  set d := Z.M.δ Z.r0 with hd
  let y : Fin (m + 1) → Fin Z.M.h → ℤ_[p] := Fin.cons d 0
  let y' : Fin (m + 1) → Fin Z.M.h → ℤ_[p] := Fin.cons 0 fun _ => (p : ℤ_[p]) ^ Z.j • d
  have ey : (fun i => tpβAtEveryPrime Z i (y i)) = Pi.single 0 (tpβAtEveryPrime Z 0 (y 0)) := by
    funext i
    refine Fin.cases (by simp) (fun i => ?_) i
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact levelBeta_zero_atEveryPrime Z _
  have e1 : sp ⊤ Z.q = X 0 * (ex (fun i => tpβAtEveryPrime Z i (y i)) - 1) := by
    rw [LeafData₂AtEveryPrime.q, ← specializeRingHom_apply, map_mul, map_sub, map_one, specializeRingHom, seriesTwistRingHom_apply, seriesTwistRingHom_apply, seriesTwist_X, br, twist_expSeries]
    congr 1
    · simp [specializationFactors]
    · congr 2
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [specializationFactors, Fin.cons_zero, one_mul, RingHom.id_apply]
        exact beta_pow_smul_atEveryPrime Z 0 _
      · simp only [specializationFactors, Fin.cons_succ, Pi.top_apply, if_true, zero_mul]
        exact (levelBeta_zero_atEveryPrime Z _).symm
  have e2 : br Z.β ((p : ℤ_[p]) ^ Z.j • d) = ex (fun i => tpβAtEveryPrime Z i (y i)) * ex (fun i => tpβAtEveryPrime Z i (y' i)) := by
    rw [← expSeries_add, br]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change _ = tpβAtEveryPrime Z 0 d + tpβAtEveryPrime Z 0 0
      rw [levelBeta_zero_atEveryPrime, add_zero]
      exact beta_pow_smul_atEveryPrime Z 0 _
    · change _ = tpβAtEveryPrime Z i.succ 0 + _
      rw [levelBeta_zero_atEveryPrime, zero_add]
      rfl
  have e3 : Z.q - sp ⊤ Z.q = X 0 * (ex (fun i => tpβAtEveryPrime Z i (y i)) * (ex (fun i => tpβAtEveryPrime Z i (y' i)) - 1)) := by
    rw [e1, LeafData₂AtEveryPrime.q, e2]
    ring
  have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_prime_real₇
  have hR : 0 < Z.R := by simpa [rd] using radius_pos_of_genericAtAllScales Z.gen 0
  have hlt := (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta_atEveryPrime Z) (gen_levelBeta_atEveryPrime Z n a)).2.2.1 y y' 0 fun i => by
    have h0 : 0 < ‖Z.β 0 d‖ := norm_pos_iff.2 Z.r0_ne
    have hj : 0 < ‖(p : Z.G.CC) ^ Z.j‖ := norm_pos_iff.2 (pow_ne_zero _ (prime_cast_ne_zero_constants_atEveryPrime Z))
    change _ < ((p : ℝ) ^ n * Z.R) * ‖(p : Z.G.CC) ^ Z.j * Z.β 0 d‖
    rw [norm_mul]
    refine Fin.cases ?_ (fun i => ?_) i
    · change _ * ‖tpβAtEveryPrime Z 0 0‖ < _
      rw [levelBeta_zero_atEveryPrime, norm_zero, mul_zero]
      positivity
    · change (Z.δ i * ((p : ℝ) ^ (n - (a i).toNat) * Z.R)) * ‖Z.β i.succ ((p : ℤ_[p]) ^ Z.j • d)‖ < _
      rw [beta_pow_smul_atEveryPrime, norm_mul]
      have h1 : (p : ℝ) ^ (n - (a i).toNat) ≤ (p : ℝ) ^ n := pow_le_pow_right₀ one_lt_prime_real₇.le (Nat.sub_le _ _)
      calc _ = ((p : ℝ) ^ (n - (a i).toNat) * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * (Z.δ i * ‖Z.β i.succ d‖) := by ring
        _ < ((p : ℝ) ^ (n - (a i).toNat) * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * ‖Z.β 0 d‖ :=
          mul_lt_mul_of_pos_left (Z.dom i) (by positivity)
        _ ≤ ((p : ℝ) ^ n * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * ‖Z.β 0 d‖ := by gcongr
        _ = _ := by ring
  rw [← ey, ← nm_coordChange_eq_nu_atEveryPrime, ← nm_coordChange_eq_nu_atEveryPrime] at hlt
  have hρ := group_radius_pos_atEveryPrime Z n a
  have hE : ∀ z : Fin (m + 1) → Fin Z.M.h → ℤ_[p], HasGaussNormLe ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z (ex fun i => tpβAtEveryPrime Z i (z i))) 1 :=
    fun z => Le_coordChange_of_HLe_atEveryPrime Z zero_le_one (HLe_ex_one z)
  have hE1 : ∀ z : Fin (m + 1) → Fin Z.M.h → ℤ_[p],
      IsRestricted ((tpGAtEveryPrime Z).rad n a) (tpΦAtEveryPrime Z ((ex fun i => tpβAtEveryPrime Z i (z i)) - 1)) := fun z => by
    rw [map_sub, map_one]
    exact (gaussLe_sub (fun i => (hρ i).le) (hE z) (gaussLe_one₂ _)).1
  have hX := (Le_rad_coordChange_X_atEveryPrime Z n a 0).1
  have hs := (gen_levelBeta_atEveryPrime Z n a 0).1.trans_le (le_nm_coordChange_X_zero_atEveryPrime Z hN n a)
  rw [sp_coordChange_atEveryPrime, ← map_sub, e3, e1, map_mul, map_mul, map_mul]
  simp only [Grp.nm] at hlt hs ⊢
  rw [polyradiusGaussNorm_mul hρ hX (isRestricted.mul _ (hE y).1 (hE1 y')), polyradiusGaussNorm_mul hρ hX (hE1 y),
    polyradiusGaussNorm_mul hρ (hE y).1 (hE1 y')]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ hlt) hs
  exact mul_le_of_le_one_left (polyradiusGaussNorm_nonneg _ _) (polyradiusGaussNorm_le_of_Le (fun i => (hρ i).le) (hE y))

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
