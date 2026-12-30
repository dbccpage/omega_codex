import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.Fractions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.OneVariableSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β β' : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem HLe_tr (hr : ∀ i, 0 ≤ r i) (hb : ∀ i x, ∃ y, β' i x = β i y) {f : PS m CC} {K : ℝ}
    (hf : HLe β' r f K) : HLe β r f K := by
  choose y hy using hb
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine HLe_sum hr _ _ fun a ha => ?_
  simp only [hy]
  exact HLe_ex (fun i => y i (a i)) (hg a ha)

theorem le_specialisation (hr : ∀ i, 0 ≤ r i) (a : Fin m → ℕ∞) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    HasGaussNormLe r (sp a g) K := by
  have key : ∀ I, ‖MvPowerSeries.coeff I (sp a g)‖ ≤ ‖MvPowerSeries.coeff I g‖ := fun I => by
    change ‖sp a g I‖ ≤ _
    unfold sp
    split_ifs <;> simp
  refine ⟨?_, fun I => (mul_le_mul_of_nonneg_right (key I) (prod_pow_multiIndex_nonneg hr I)).trans (hg.2 I)⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  refine squeeze_zero (fun I => ?_) (fun I => ?_) h1
  · rw [finsupp_prod_pow_eq_prod]; exact mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I)
  · rw [finsupp_prod_pow_eq_prod]; exact mul_le_mul_of_nonneg_right (key I) (prod_pow_multiIndex_nonneg hr I)

theorem specialisation_idem (a : Fin m → ℕ∞) (g : PS m CC) : sp a (sp a g) = sp a g := by
  funext I
  change (if _ then sp a g I else 0) = _
  split_ifs with hI
  · rfl
  · exact (if_neg hI).symm

theorem specialisation_zero (g : PS m CC) : sp 0 g = g := by
  funext I
  exact if_pos fun i hi => absurd hi (by simp)

theorem specialisation_exp (a : Fin m → ℕ∞) (y : Fin (m + 1) → Fin h → ℤ_[p]) :
    sp a (ex fun i => β i (y i)) = ex fun i => zb a β i (y i) := by
  rw [specialize_eq_twist, twist_expSeries]
  congr 1
  funext i
  exact congrFun (specializationFactors_mul_eq_zb β a (y i)) i

theorem specialisation_X_zero (a : Fin m → ℕ∞) : sp a (MvPowerSeries.X 0 : PS m CC) = MvPowerSeries.X 0 := by
  rw [specialize_eq_twist, seriesTwist_X]; simp [specializationFactors]

theorem hle_specialisation (hr : ∀ i, 0 ≤ r i) (a : Fin m → ℕ∞) {f : PS m CC} {K : ℝ} (hf : HLe β r f K) :
    HLe (zb a β) r (sp a f) K := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  rw [← specializeRingHom_apply, map_sum]
  refine HLe_sum hr _ _ fun y hy => ?_
  rw [specializeRingHom_apply, specialize_mul, specialisation_exp]
  exact HLe_ex y (le_specialisation hr a (hg y hy))

theorem exists_zb_eq_form (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a : Fin m → ℕ∞) :
    ∀ i x, ∃ y, zb a β i x = β i y := fun i x => by
  refine Fin.cases ⟨x, rfl⟩ (fun i => ?_) i
  by_cases hi : a i = ⊤
  · exact ⟨0, by simp [zb, hi, additiveForm_apply_zero hβ]⟩
  · exact ⟨x, by simp [zb, hi]⟩

theorem specialisation_mem_Hl (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a : Fin m → ℕ∞) {f : PS m CC}
    (hf : f ∈ HolomorphicFunctions β r) : sp a f ∈ HolomorphicFunctions β r :=
  let ⟨K, hK⟩ := hf; ⟨K, HLe_tr hr (exists_zb_eq_form hβ a) (hle_specialisation hr a hK)⟩

def specializedHolomorphicRing (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a : Fin m → ℕ∞) : Subring (PS m CC) :=
  thickLeafHolomorphicSubring β r hr hβ ⊓ (specializeRingHom a).eqLocus (RingHom.id _)

theorem mem_specializedHolomorphicRing {hr : ∀ i, 0 ≤ r i} {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {a : Fin m → ℕ∞} {f : PS m CC} :
    f ∈ specializedHolomorphicRing β r hr hβ a ↔ f ∈ HolomorphicFunctions β r ∧ sp a f = f := by
  rw [specializedHolomorphicRing, Subring.mem_inf, ← specializeRingHom_apply]; rfl

theorem specialisation_mem_O {hr : ∀ i, 0 ≤ r i} {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {a : Fin m → ℕ∞} {f : PS m CC}
    (hf : f ∈ HolomorphicFunctions β r) : sp a f ∈ specializedHolomorphicRing β r hr hβ a := mem_specializedHolomorphicRing.2 ⟨specialisation_mem_Hl hr hβ a hf, specialisation_idem a f⟩

theorem X_zero_mem_specializedHolomorphicRing {hr : ∀ i, 0 ≤ r i} {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {a : Fin m → ℕ∞} :
    (MvPowerSeries.X 0 : PS m CC) ∈ specializedHolomorphicRing β r hr hβ a :=
  mem_specializedHolomorphicRing.2 ⟨⟨_, HLe_X (additiveForm_apply_zero hβ) hr 0⟩, specialisation_X_zero a⟩

theorem coordinateBound_iff_boundedFraction (Q : DiscCoordinates β) {hr : ∀ i, 0 ≤ r i} {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {a : Fin m → ℕ∞}
    {x : LeafSeriesFractionField m CC} {K : ℝ} : AbS Q a r x K ↔ isBoundedFraction (specializedHolomorphicRing β r hr hβ a) (Q.nu r) x K := by
  simp only [AbS, isBoundedFraction, mem_specializedHolomorphicRing]
  exact ⟨fun ⟨f, g, h1, h2, h3, h4, h5⟩ => ⟨f, g, ⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩,
    fun ⟨f, g, ⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩ => ⟨f, g, h1, h2, h3, h4, h5⟩⟩

variable (Q : DiscCoordinates β) (hG : Gen β r)
include hG

theorem coordinate_radius_pos (i : Fin (m + 1)) : 0 < Q.ρ i (r i) := (Q.ρ_pos i (r i) (hG i)).1

theorem coordinateNorm_le_of_holomorphicBound {f : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe β r f K) : Q.nu r f ≤ K :=
  polyradiusGaussNorm_le_of_Le (fun i => (coordinate_radius_pos Q hG i).le) (Q.up r hG f K hK hf)

theorem isRestricted_subst_of_holomorphic {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    MvPowerSeries.IsRestricted (fun i => Q.ρ i (r i)) (sb Q.l f) :=
  let ⟨K, hK⟩ := hf; (Q.up r hG f _ (le_max_right K 0) (HLe_mono hK (le_max_left _ _))).1

theorem V_nu {hr : ∀ i, 0 ≤ r i} {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {a : Fin m → ℕ∞} :
    isUltrametricMulNormOn (specializedHolomorphicRing β r hr hβ a) (Q.nu r) where
  nn f := polyradiusGaussNorm_nonneg _ _
  mul f hf g hg := by
    unfold DiscCoordinates.nu
    rw [coordSubst_mul Q.l_zero, polyradiusGaussNorm_mul (coordinate_radius_pos Q hG) (isRestricted_subst_of_holomorphic Q hG (mem_specializedHolomorphicRing.1 hf).1)
      (isRestricted_subst_of_holomorphic Q hG (mem_specializedHolomorphicRing.1 hg).1)]
  add f hf g hg := by
    unfold DiscCoordinates.nu
    rw [coordSubst_add Q.l_zero]
    exact polyradiusGaussNorm_add_le_max (coordinate_radius_pos Q hG) (isRestricted_subst_of_holomorphic Q hG (mem_specializedHolomorphicRing.1 hf).1) (isRestricted_subst_of_holomorphic Q hG (mem_specializedHolomorphicRing.1 hg).1)
  neg f := by
    unfold DiscCoordinates.nu
    rw [← coordSubstHom_apply Q.l_zero, map_neg, coordSubstHom_apply]
    exact MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) _
  pos f hf f0 := polyradiusGaussNorm_pos (coordinate_radius_pos Q hG) (isRestricted_subst_of_holomorphic Q hG (mem_specializedHolomorphicRing.1 hf).1) fun e => f0
    (coordSubst_injective Q.l_zero Q.l_one (by rw [e, ← coordSubstHom_apply Q.l_zero, map_zero]))
  zero := le_antisymm (coordinateNorm_le_of_holomorphicBound Q hG le_rfl HLe_zero) (polyradiusGaussNorm_nonneg _ _)

theorem exists_holomorphicBound_mul_coordinateNorm : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ HolomorphicFunctions β r, HLe β r f (C * Q.nu r f) := by
  obtain ⟨C, hC⟩ := Q.down r hG
  refine ⟨max C 0, le_max_right _ _, fun f hf => ?_⟩
  obtain ⟨f', e, h'⟩ := hC _ _ (Le_of_polyradiusGaussNorm_le (isRestricted_subst_of_holomorphic Q hG hf) le_rfl)
  rw [coordSubst_injective Q.l_zero Q.l_one e] at h'
  exact HLe_mono h' (mul_le_mul_of_nonneg_right (le_max_left _ _) (polyradiusGaussNorm_nonneg _ _))

theorem coordinateNorm_seriesEuler_le (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (w : Fin (m + 1) → ℤ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i, r i * ‖PowerSeries.coeff 1 (Q.l i)‖⁻¹ / Q.ρ i (r i) ≤ c) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    Q.nu r (WeightedEulerOperator w f) ≤ c * Q.nu r f := by
  have hρ : ∀ i, 0 ≤ Q.ρ i (r i) := fun i => (coordinate_radius_pos Q hG i).le
  have hν : 0 ≤ Q.nu r f := polyradiusGaussNorm_nonneg _ _
  refine polyradiusGaussNorm_le_of_Le hρ ?_
  rw [← euler_sb_newCoords Q.l_zero Q.invDerivMul]
  refine gaussLe_sum hρ _ _ (mul_nonneg hc0 hν) fun i _ => ?_
  rw [inVariable_map_mul, inVariable_map_mul, inV_C, ← coordSubst_X Q.l_zero]
  have h1 := Q.up r hG _ _ (hG i).1.le (HLe_X (additiveForm_apply_zero hβ) (fun i => (hG i).1.le) i)
  have h2 : HasGaussNormLe (fun i => Q.ρ i (r i)) (inV i (Q.dd i) : PS m CC) ‖PowerSeries.coeff 1 (Q.l i)‖⁻¹ :=
    Le_inVariable_of_boundedOnClosedDisc (boundedOnClosedDisc_of_coeff_le (hρ i) (Q.ρ_pos i (r i) (hG i)).2.1 (Q.invDerivLe i))
  have h3 := Le_pderiv hρ i (coordinate_radius_pos Q hG i) (Le_of_polyradiusGaussNorm_le (isRestricted_subst_of_holomorphic Q hG hf) (le_refl (Q.nu r f)))
  have h0 : HasGaussNormLe (fun i => Q.ρ i (r i)) (MvPowerSeries.C (w i : CC) : PS m CC) 1 :=
    gaussLe_mono (gaussLe_C _) (IsUltrametricDist.norm_intCast_le_one CC (w i))
  refine gaussLe_mono (gaussLe_mul hρ (gaussLe_mul hρ (gaussLe_mul hρ h0 h1) h2) h3) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc i) hν)
  ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
