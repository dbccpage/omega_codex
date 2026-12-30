import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.LevelCoordinates

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

theorem nu_sc_one_and_coordChange_sc_one (hN : CoordinateNormProperties p) {n : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ n) {f : PS m Z.G.CC}
    (hf : f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z n (fin a))) : sc p 1 f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z (n + 1) (fin a)) ∧
      Z.Q1.nu (levelRadii Z (n + 1) (fin a)) (sc p 1 f) = Z.Q1.nu (levelRadii Z n (fin a)) f ∧
      tpΦ Z (sc p 1 f) = (tpG Z).P (tpΦ Z f) := by
  have g1 := gen_levelBeta Z (n + 1) (fin a)
  rw [levelRadii, rd_succ_eq_pr _ _ _ _ ha] at g1 ⊢
  exact (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta Z) (gen_levelBeta Z n (fin a))).2.1 g1 f hf

theorem scale_succ₂ (t : ℕ) (f : PS m Z.G.CC) : sc p (t + 1) f = sc p 1 (sc p t f) := by
  ext I
  simp only [sc, coeff_seriesTwist, RingHom.id_apply, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow]
  congr 2
  funext i
  ring

theorem nu_sc_and_coordChange_sc_eq_iterate (hN : CoordinateNormProperties p) {n : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ n) {f : PS m Z.G.CC}
    (hf : f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z n (fin a))) (t : ℕ) : sc p t f ∈ HolomorphicFunctions (tpβ Z) (levelRadii Z (n + t) (fin a)) ∧
      Z.Q1.nu (levelRadii Z (n + t) (fin a)) (sc p t f) = Z.Q1.nu (levelRadii Z n (fin a)) f ∧
      tpΦ Z (sc p t f) = (tpG Z).P^[t] (tpΦ Z f) := by
  induction t with
  | zero =>
    have e : sc p 0 f = f := by
      ext I
      simp [sc, coeff_seriesTwist]
    rw [e]
    exact ⟨hf, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := nu_sc_one_and_coordChange_sc_one Z hN (n := n + t) (fun i => (ha i).trans (Nat.le_add_right _ _)) ih.1
    rw [scale_succ₂, Function.iterate_succ_apply', ← ih.2.1, ← ih.2.2]
    exact ⟨h1, h2, h3⟩

theorem norm_succ_P_eq_norm (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ) (f : PS m Z.G.CC) (ha : ∀ i, a i ≤ n)
    (hf : IsRestricted ((tpG Z).rad n (fin a)) f) : (tpG Z).nm (n + 1) (fin a) ((tpG Z).P f) = (tpG Z).nm n (fin a) f := by
  obtain ⟨f, rfl⟩ := (tpΦ Z).surjective f
  obtain ⟨-, h2, h3⟩ := nu_sc_one_and_coordChange_sc_one Z hN ha (mem_Hl_of_isRestricted_coordChange Z hf)
  rw [← h3, nm_coordChange_eq_nu, nm_coordChange_eq_nu, h2]

theorem levelBeta_zero (i : Fin (m + 1)) : tpβ Z i 0 = 0 := additiveForm_apply_zero (levelBeta_add Z) i

theorem Le_rad_coordChange_X (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    HasGaussNormLe ((tpG Z).rad n a) (tpΦ Z (X i)) (levelRadii Z n a i) :=
  Le_coordChange_of_HLe Z (gen_levelBeta Z n a i).1.le (HLe_X (levelBeta_zero Z) (fun i => (gen_levelBeta Z n a i).1.le) i)

theorem le_nm_coordChange_X_zero (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) : levelRadii Z n a 0 ≤ (tpG Z).nm n a (tpΦ Z (X 0)) := by
  have hX := (gaussLe_X (CC := Z.G.CC) (fun i => (gen_levelBeta Z n a i).1.le) 0).1
  rw [nm_coordChange_eq_nu, (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta Z) (gen_levelBeta Z n a)).1 _ hX]
  have h := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single 0 1)
  simpa using h

def eulerCoeffNewCoords (i : Fin (m + 1)) : PowerSeries Z.G.CC := PowerSeries.C (Z.B.wt i : Z.G.CC) * Z.Q1.l i * Z.Q1.dd i

theorem Le1_eulerCoeffNewCoords_of_Le1 {ρ K : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (i : Fin (m + 1)) (hl : BoundedOnClosedDisc ρ (Z.Q1.l i) K) :
    BoundedOnClosedDisc ρ (eulerCoeffNewCoords Z i) (1 * K * ‖PowerSeries.coeff 1 (Z.Q1.l i)‖⁻¹) :=
  boundedOnClosedDisc_mul h0 (boundedOnClosedDisc_mul h0 (boundedOnClosedDisc_mono (boundedOnClosedDisc_C ρ _) (IsUltrametricDist.norm_intCast_le_one _ _)) hl)
    (boundedOnClosedDisc_of_coeff_le h0 h1 (Z.Q1.invDerivLe i))

theorem Le1_rad_eulerCoeffNewCoords (hN : CoordinateNormProperties p) {μ0 : ℝ} (hS : Z.Small μ0) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    BoundedOnClosedDisc ((tpG Z).rad n a i) (eulerCoeffNewCoords Z i) (μ0 * (tpG Z).nm n a (tpG Z).s * (tpG Z).rad n a i) := by
  have hl := Le_rad_coordChange_X Z n a i
  rw [coordChange_X] at hl
  have hρ : (tpG Z).rad n a i = (tpG Z).ρ i (levelParameter₂ n a i) := Fin.cases rfl (fun _ => rfl) i
  refine boundedOnClosedDisc_mono (Le1_eulerCoeffNewCoords_of_Le1 Z (group_radius_pos Z n a i).le (hρ ▸ (tpG Z).ρ_lt _ _) i (boundedOnClosedDisc_of_Le_inVariable hl)) ?_
  have hs := le_nm_coordChange_X_zero Z hN n a
  rw [coordChange_X] at hs
  change _ ≤ (tpG Z).nm n a (tpG Z).s at hs
  have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_prime_real₇
  have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (tpG Z).rad n a i := by
    rw [hρ]
    refine le_trans ?_ ((tpG Z).ρ_mono i (Nat.zero_le _))
    change _ ≤ Z.Q1.ρ i ((p : ℝ) ^ 0 * _)
    rw [pow_zero, one_mul]
    exact Z.ρ1_ge i
  have hpp : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
  have hR : 0 < Z.R := by simpa [rd] using radius_pos_of_genericAtAllScales Z.gen 0
  have hμ : 0 ≤ μ0 := le_trans (by positivity) hS.1
  have key : ∀ d c : ℝ, 0 ≤ d → 0 ≤ c → d * ((p : ℝ) ^ (1 / 2 : ℝ) * c) ≤ μ0 → levelRadii Z n a i ≤ d * levelRadii Z n a 0 →
      1 * levelRadii Z n a i * c ≤ μ0 * (tpG Z).nm n a (tpG Z).s * (tpG Z).rad n a i := fun d c hd hc h2 h3 => by
    have h0 := (gen_levelBeta Z n a 0).1.le
    calc 1 * levelRadii Z n a i * c ≤ d * levelRadii Z n a 0 * c := by rw [one_mul]; gcongr
      _ = d * ((p : ℝ) ^ (1 / 2 : ℝ) * c) * levelRadii Z n a 0 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        linear_combination (-(d * levelRadii Z n a 0 * c)) * hpp
      _ ≤ _ := mul_le_mul (mul_le_mul h2 hs h0 hμ) h1 (by positivity) (mul_nonneg hμ (h0.trans hs))
  revert key
  refine Fin.cases (fun key => key 1 _ zero_le_one (by positivity) (by rw [one_mul]; exact hS.1) (one_mul _).ge)
    (fun i key => ?_) i
  have hδ : 0 < Z.δ i := (mul_pos_iff_of_pos_right hR).1 (by simpa only [rd, Fin.cons_succ, Nat.zero_sub, pow_zero, one_mul] using radius_pos_of_genericAtAllScales Z.gen i.succ)
  refine key (Z.δ i) _ hδ.le (by positivity) (hS.2 i) ?_
  simp only [levelRadii, rd, Fin.cons_succ, Fin.cons_zero]
  gcongr
  · exact one_lt_prime_real₇.le
  · exact Nat.sub_le _ _

theorem q_mem_DD_powerDivisibleExponents : Z.q ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  let D := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (leaf_beta_add Z) (zero_mem_powerDivisibleExponents (leaf_beta_add Z) _) (add_mem_powerDivisibleExponents (leaf_beta_add Z) _)
  exact D.mul_mem (X_mem_genericCharacterSums (leaf_beta_add Z) (zero_mem_powerDivisibleExponents (leaf_beta_add Z) _) 0)
    (D.sub_mem (character_mem_genericCharacterSums ⟨_, beta_pow_smul Z 0 _⟩) D.one_mem)

theorem nm_coordChange_q_sub_sp_top_lt (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) :
    (tpG Z).nm n a (tpΦ Z Z.q - sp ⊤ (tpΦ Z Z.q)) < (tpG Z).nm n a (sp ⊤ (tpΦ Z Z.q)) := by
  set d := Z.M.δ Z.r0 with hd
  let y : Fin (m + 1) → Fin Z.M.h → ℤ_[p] := Fin.cons d 0
  let y' : Fin (m + 1) → Fin Z.M.h → ℤ_[p] := Fin.cons 0 fun _ => (p : ℤ_[p]) ^ Z.j • d
  have ey : (fun i => tpβ Z i (y i)) = Pi.single 0 (tpβ Z 0 (y 0)) := by
    funext i
    refine Fin.cases (by simp) (fun i => ?_) i
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact levelBeta_zero Z _
  have e1 : sp ⊤ Z.q = X 0 * (ex (fun i => tpβ Z i (y i)) - 1) := by
    rw [LeafData₂.q, ← specializeRingHom_apply, map_mul, map_sub, map_one, specializeRingHom, seriesTwistRingHom_apply, seriesTwistRingHom_apply, seriesTwist_X, br, twist_expSeries]
    congr 1
    · simp [specializationFactors]
    · congr 2
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [specializationFactors, Fin.cons_zero, one_mul, RingHom.id_apply]
        exact beta_pow_smul Z 0 _
      · simp only [specializationFactors, Fin.cons_succ, Pi.top_apply, if_true, zero_mul]
        exact (levelBeta_zero Z _).symm
  have e2 : br Z.β ((p : ℤ_[p]) ^ Z.j • d) = ex (fun i => tpβ Z i (y i)) * ex (fun i => tpβ Z i (y' i)) := by
    rw [← expSeries_add, br]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change _ = tpβ Z 0 d + tpβ Z 0 0
      rw [levelBeta_zero, add_zero]
      exact beta_pow_smul Z 0 _
    · change _ = tpβ Z i.succ 0 + _
      rw [levelBeta_zero, zero_add]
      rfl
  have e3 : Z.q - sp ⊤ Z.q = X 0 * (ex (fun i => tpβ Z i (y i)) * (ex (fun i => tpβ Z i (y' i)) - 1)) := by
    rw [e1, LeafData₂.q, e2]
    ring
  have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_prime_real₇
  have hR : 0 < Z.R := by simpa [rd] using radius_pos_of_genericAtAllScales Z.gen 0
  have hlt := (hN _ Z.G.io m _ _ Z.Q1 _ (lin_levelBeta Z) (gen_levelBeta Z n a)).2.2.1 y y' 0 fun i => by
    have h0 : 0 < ‖Z.β 0 d‖ := norm_pos_iff.2 Z.r0_ne
    have hj : 0 < ‖(p : Z.G.CC) ^ Z.j‖ := norm_pos_iff.2 (pow_ne_zero _ (prime_cast_ne_zero_constants Z))
    change _ < ((p : ℝ) ^ n * Z.R) * ‖(p : Z.G.CC) ^ Z.j * Z.β 0 d‖
    rw [norm_mul]
    refine Fin.cases ?_ (fun i => ?_) i
    · change _ * ‖tpβ Z 0 0‖ < _
      rw [levelBeta_zero, norm_zero, mul_zero]
      positivity
    · change (Z.δ i * ((p : ℝ) ^ (n - (a i).toNat) * Z.R)) * ‖Z.β i.succ ((p : ℤ_[p]) ^ Z.j • d)‖ < _
      rw [beta_pow_smul, norm_mul]
      have h1 : (p : ℝ) ^ (n - (a i).toNat) ≤ (p : ℝ) ^ n := pow_le_pow_right₀ one_lt_prime_real₇.le (Nat.sub_le _ _)
      calc _ = ((p : ℝ) ^ (n - (a i).toNat) * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * (Z.δ i * ‖Z.β i.succ d‖) := by ring
        _ < ((p : ℝ) ^ (n - (a i).toNat) * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * ‖Z.β 0 d‖ :=
          mul_lt_mul_of_pos_left (Z.dom i) (by positivity)
        _ ≤ ((p : ℝ) ^ n * Z.R * ‖(p : Z.G.CC) ^ Z.j‖) * ‖Z.β 0 d‖ := by gcongr
        _ = _ := by ring
  rw [← ey, ← nm_coordChange_eq_nu, ← nm_coordChange_eq_nu] at hlt
  have hρ := group_radius_pos Z n a
  have hE : ∀ z : Fin (m + 1) → Fin Z.M.h → ℤ_[p], HasGaussNormLe ((tpG Z).rad n a) (tpΦ Z (ex fun i => tpβ Z i (z i))) 1 :=
    fun z => Le_coordChange_of_HLe Z zero_le_one (HLe_ex_one z)
  have hE1 : ∀ z : Fin (m + 1) → Fin Z.M.h → ℤ_[p],
      IsRestricted ((tpG Z).rad n a) (tpΦ Z ((ex fun i => tpβ Z i (z i)) - 1)) := fun z => by
    rw [map_sub, map_one]
    exact (gaussLe_sub (fun i => (hρ i).le) (hE z) (gaussLe_one₂ _)).1
  have hX := (Le_rad_coordChange_X Z n a 0).1
  have hs := (gen_levelBeta Z n a 0).1.trans_le (le_nm_coordChange_X_zero Z hN n a)
  rw [sp_coordChange, ← map_sub, e3, e1, map_mul, map_mul, map_mul]
  simp only [Grp.nm] at hlt hs ⊢
  rw [polyradiusGaussNorm_mul hρ hX (isRestricted.mul _ (hE y).1 (hE1 y')), polyradiusGaussNorm_mul hρ hX (hE1 y),
    polyradiusGaussNorm_mul hρ (hE y).1 (hE1 y')]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ hlt) hs
  exact mul_le_of_le_one_left (polyradiusGaussNorm_nonneg _ _) (polyradiusGaussNorm_le_of_Le (fun i => (hρ i).le) (hE y))

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
