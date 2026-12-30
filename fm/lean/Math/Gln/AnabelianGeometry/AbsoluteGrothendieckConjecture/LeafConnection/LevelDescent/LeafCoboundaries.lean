import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}
  (hth : ∀ k, ∑ l, L.T l k * L.d l = WeightedEulerOperator L.w (L.d k))
include hth

theorem fractionEuler_dK_eq_sum (k : Fin R) : EulerDerivationFractionField L.w (L.dK k) = ∑ l, ik (L.T l k) * L.dK l := by
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hth k)
  simp only [map_sum, map_mul] at this
  simp only [LeafModule₂.dK, fractionEuler_toFraction, ← this]

theorem W0_nabla_stable : ∀ ψ ∈ L.W0, L.na ψ ∈ L.W0 := fun ψ hψ => by
  refine nabla_mem_of_theta_stable L _ (fun ψ hψ => ?_) hψ
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L ψ).1 hψ
  have : L.LeafThetaConnection L.dK = 0 := funext fun k => by
    simp only [LeafModule₂.LeafThetaConnection, fractionEuler_dK_eq_sum L hth, mul_comm, sub_self, Pi.zero_apply]
  rw [rowTheta_smul, this, smul_zero, add_zero]
  exact Submodule.smul_mem _ _ (dK_mem_W0 L)

theorem leaf_cross_difference_identity (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : L.na ψ i * L.dK j - L.na ψ j * L.dK i =
    (sK m CC)⁻¹ * (EulerDerivationFractionField L.w (ψ i * L.dK j - ψ j * L.dK i) -
      ∑ l, (ik (L.T l j) * (ψ i * L.dK l - ψ l * L.dK i) - ik (L.T l i) * (ψ j * L.dK l - ψ l * L.dK j))) := by
  simp only [LeafModule₂.na, Pi.smul_apply, smul_eq_mul, LeafModule₂.LeafThetaConnection, fractionEuler_sub, fractionEuler_mul, fractionEuler_dK_eq_sum L hth]
  have e : ∑ l, (ik (L.T l j) * (ψ i * L.dK l - ψ l * L.dK i) - ik (L.T l i) * (ψ j * L.dK l - ψ l * L.dK j)) =
      ψ i * ∑ l, ik (L.T l j) * L.dK l - (∑ l, ψ l * ik (L.T l j)) * L.dK i - ψ j * ∑ l, ik (L.T l i) * L.dK l +
        (∑ l, ψ l * ik (L.T l i)) * L.dK j := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]; ring

variable (hr : ∀ i, 0 < r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hw : L.w 0 = 1)
  (hB : ∃ B, ∀ i a, ‖(L.w i : CC) * L.β i a‖ * r i ≤ B) (hT : ∀ l k, L.T l k ∈ HolomorphicFunctions L.β r)
include hr hβ hw hB hT

theorem exists_bd_nabla {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∃ K, L.Bd r ψ K) : ∃ K, L.Bd r (L.na ψ) K := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨K, hK⟩ := hψ
  obtain ⟨B, hB⟩ := hB
  replace hK := classNormLe_mono L (hr' 0) hK (le_max_left K 0)
  choose t ht using hT
  have htT : ∀ l k, NLe L.β r (ik (L.T l k)) (∑ x : Fin R × Fin R, |t x.1 x.2|) := fun l k =>
    NLe_mono (hr' 0) (NLe_of_HLe (ht l k)) ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun x : Fin R × Fin R => |t x.1 x.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (l, k))))
  exact ⟨_, fun i j => leaf_cross_difference_identity L hth ψ i j ▸
    NLe_sK_inv_mul (hr 0) (NLe_sub hr' (nle_fractionEuler_max_mul hr' L.w hw hB (le_max_right K 0) (hK i j))
      (NLe_sum hr' _ _ fun l _ => NLe_sub hr' (NLe_mul hr' hβ (htT l j) (hK i l))
        (NLe_mul hr' hβ (htT l i) (hK j l))))⟩

theorem exists_leafBound_polynomial (P : Polynomial CC) {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∃ K, L.Bd r ψ K) :
    ∃ K, L.Bd r (L.pol P ψ) K := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have h1 : ∀ k, ∃ K, L.Bd r (L.na^[k] ψ) K := fun k => by
    induction k with
    | zero => exact hψ
    | succ k ih => rw [Function.iterate_succ_apply']; exact exists_bd_nabla L hth hr hβ hw hB hT ih
  refine Finset.sum_induction _ (fun φ => ∃ K, L.Bd r φ K) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, classNormLe_add L hr' h h'⟩)
    ⟨0, Bd_of_mem_W0 L (Submodule.zero_mem _) 0⟩ fun k _ => ?_
  obtain ⟨K, hK⟩ := h1 k
  exact ⟨_, classNormLe_smul L hr' expSeries_mul_expSeries hβ (NLe_of_HLe (HLe_C (additiveForm_apply_zero hβ) _)) hK⟩
end

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (a : Fin m → ℕ∞)

theorem specializedExponent_eq_sum_single : ∀ i x, zb a Z.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * zb a Z.β i (Pi.single l 1) := fun i x => by
  refine Fin.cases (leafExponent_eq_sum_single Z 0 x) (fun i => ?_) i
  by_cases hi : a i = ⊤
  · simp [zb, hi]
  · simpa [zb, hi] using leafExponent_eq_sum_single Z i.succ x

theorem specializedExponent_add : ∀ i x y, zb a Z.β i (x + y) = zb a Z.β i x + zb a Z.β i y :=
  beta_add_of_lin Z.G.io (specializedExponent_eq_sum_single Z a)

theorem leafCompatibility_leafData : leafCompatibility (Z.M.lf Z.G.io Z.β Z.B.wt) := leafCompatibility_leafModule Z.M (by rw [LatticeWithFormBasis.wt, Z.hw]; exact Z.tan)

theorem leaf_d_eq_character_sub_one (k : Fin Z.M.R) : (Z.L a).d k = br (zb a Z.β) (Z.M.δ k) - 1 := by
  change onL Z.G.io (zb a Z.β) (zA p (IwasawaAlgebraModules.th p (Z.M.δ k) - 1)) = _
  rw [map_sub, map_one, onL_sub, onL_one, onL_th _ _ (specializedExponent_eq_sum_single Z a), br]

theorem leaf_sum_T_mul_d_eq_euler (k : Fin Z.M.R) : ∑ l, (Z.L a).T l k * (Z.L a).d l = WeightedEulerOperator (Z.L a).w ((Z.L a).d k) := by
  have := congrArg (specializeRingHom a) ((leafCompatibility_leafData Z).d_th k)
  simp only [map_sum, map_mul, specializeRingHom_apply, specialize_euler, Dat.lf, Dat.lfF, Matrix.map_apply, specialize_leafRestriction] at this
  exact this

theorem level_dK_mem_W1 : (Z.L a).dK ∈ (Z.L a).W1 := (mem_W1 _ _).2 fun k => by
  have := congrArg (specializeRingHom a) ((leafCompatibility_leafData Z).d_ρ k)
  simp only [map_sum, map_mul, map_zero, specializeRingHom_apply, Dat.lf, Dat.lfF, specialize_leafRestriction] at this
  have h2 := congrArg (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) this
  simp only [map_sum, map_mul, map_zero] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem L_pol (n : ℕ) (P : Polynomial Z.G.CC) {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC}
    (hψ : ∃ K, (Z.L a).Bd (rd p Z.R Z.δ n a) ψ K) : ∃ K, (Z.L a).Bd (rd p Z.R Z.δ n a) ((Z.L a).pol P ψ) K :=
  exists_leafBound_polynomial _ (leaf_sum_T_mul_d_eq_euler Z a) (fun i => (m1_gen Z n a i).1) (specializedExponent_add Z a) rfl
    (exists_norm_weight_mul_linearForm_le Z.tan.1 (specializedExponent_eq_sum_single Z a) (leafRadius_nonneg Z n a) _)
    (fun l k => onL_mem Z.tan.1 (specializedExponent_eq_sum_single Z a) (fun i => (m1_gen Z n a i).1) _ fun ρ hρ => Z.M.T_hol ρ hρ l k) P hψ

theorem leaf_d_mem_levelZeroRing (n : ℕ) (k : Fin Z.M.R) : (Z.L a).d k ∈ levelZeroRing Z n a := by
  rw [leaf_d_eq_character_sub_one]; exact Subring.sub_mem _ (character_mem_levelZeroRing Z n a _) (Subring.one_mem _)

theorem exists_leaf_d_mul_eq_levelCharSubOne (n : ℕ) : ∃ S ∈ levelZeroRing Z n a, (Z.L a).d Z.r0 * S = levelCharSubOne Z a := by
  refine ⟨∑ k ∈ Finset.range (p ^ Z.j), br (zb a Z.β) (Z.M.δ Z.r0) ^ k,
    Subring.sum_mem _ fun k _ => Subring.pow_mem _ (character_mem_levelZeroRing Z n a _) k, ?_⟩
  rw [leaf_d_eq_character_sub_one, mul_geom_sum, levelCharSubOne, ← specialisation_bracket_eq_bracket_zb, ← specialisation_bracket_eq_bracket_zb, ← specializeRingHom_apply, ← specializeRingHom_apply, ← map_pow, br, br,
    ← expSeries_nsmul]
  congr 3
  funext i
  rw [beta_prime_pow_smul_level]
  simp

theorem leaf_d_ne_zero : (Z.L a).d Z.r0 ≠ 0 := fun h0 => by
  obtain ⟨S, -, e⟩ := exists_leaf_d_mul_eq_levelCharSubOne Z a 0
  exact levelCharSubOne_ne_zero Z a (by rw [← e, h0, zero_mul])

theorem pol_cmp (W : Z.M0) (h0 : Z.IsLevelZeroQuotientModule₂ W) (P : Polynomial Z.G.CC) {φ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hφ : W.In a φ) :
    W.pol Z.B.wt a P φ - (Z.L a).pol P φ ∈ (Z.L a).W0 := by
  have h1 : ∀ k, W.In a ((W.na Z.B.wt a)^[k] φ) ∧ (W.na Z.B.wt a)^[k] φ - (Z.L a).na^[k] φ ∈ (Z.L a).W0 := fun k => by
    induction k with
    | zero => exact ⟨hφ, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h2 := (h0.2.1 a _).2 ih.1
      refine ⟨h2.1, ?_⟩
      have := Submodule.add_mem _ h2.2 (W0_nabla_stable _ (leaf_sum_T_mul_d_eq_euler Z a) _ ih.2)
      rwa [nabla_row_sub, sub_add_sub_cancel] at this
  rw [LeafModuleData.pol, LeafModule₂.pol, Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun k _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (h1 k).2

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
