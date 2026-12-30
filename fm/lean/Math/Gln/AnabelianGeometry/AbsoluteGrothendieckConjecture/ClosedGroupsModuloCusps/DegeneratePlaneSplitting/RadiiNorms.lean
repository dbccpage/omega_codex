import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.DerivativeNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DominationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.RestrictionNorm.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.DiscRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.GenericRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent
  AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafRestrictionNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem exists_generic_dominated_radii (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ a, ‖β 1 a‖ ≤ c * ‖β 0 a‖) : ∃ r : Fin 2 → ℝ, GenericAtAllScales β r ∧ Dom p β r ∧ c ≤ r 0 ∧ 1 ≤ r 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have big : ∀ i, (∃ s : ℝ, ∀ t : ℤ, Gen1 (β i) ((p : ℝ) ^ t * s)) → ∀ B : ℝ,
      ∃ s : ℝ, B ≤ s ∧ ∀ t : ℤ, Gen1 (β i) ((p : ℝ) ^ t * s) := by
    rintro i ⟨s, hs⟩ B
    have s0 : 0 < s := by simpa using (hs 0).1
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / s) hp
    refine ⟨(p : ℝ) ^ k * s, ((div_lt_iff₀ s0).1 hk).le, fun t => ?_⟩
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by positivity)]
    exact hs _
  have g0 := LeafConnectionAssembly.exists_generic_radius_zpow hio h0 (hl 0)
  have g1 : ∃ s : ℝ, ∀ t : ℤ, Gen1 (β 1) ((p : ℝ) ^ t * s) := by
    by_cases h1 : β 1 = 0
    · obtain ⟨s, hs⟩ := g0
      refine ⟨s, fun t => ⟨(hs t).1, (hs t).2.1, fun a => ?_⟩⟩
      have := (hs t).2.2 0
      rw [additiveForm_apply_zero (beta_add_of_lin io hl)] at this
      simpa [h1] using this
    · exact LeafConnectionAssembly.exists_generic_radius_zpow hio h1 (hl 1)
  obtain ⟨s1, a1, b1⟩ := big 1 g1 1
  obtain ⟨s0, a0, b0⟩ := big 0 g0 (s1 * c)
  refine ⟨![s0, s1], fun t => Fin.forall_fin_two.2 ⟨b0 t, b1 t⟩, fun a => ?_, le_trans (by nlinarith) a0, a1⟩
  show s1 * _ ≤ s0 * _
  calc _ ≤ s1 * (c * ‖β 0 a‖) := mul_le_mul_of_nonneg_left (hd a) (by linarith)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a0 (norm_nonneg _)

theorem nu_onL (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (h0 : β 0 ≠ 0) (hG : GenericAtAllScales β r) {t : ℤ}
    {ν : PS 1 CC → ℝ} (hν : IsMultiplicativeSpectralNorm β (pr p t r) ν) {f : padicComplexPowerSeries p h} (hf : f ∈ openDiscConvergentSubring p h) (k : ℕ)
    (hk : ∀ i l, pr p t r i * ‖β i (Pi.single l 1)‖ ≤ (p : ℝ) ^ k) :
    ν (onL io β f) ≤ polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p (k + 1)) f := by
  obtain ⟨β', hL, -, hG', hb⟩ := Bd.bd_star hio hl h0 hG
  obtain ⟨Q⟩ := productCoordinatesExist_holds₂ p CC io 1 h β' hL
  have hr : ∀ i, 0 ≤ pr p t r i := fun i => (hG t i).1.le
  have hβ := beta_add_of_lin io hl
  rw [multiplicativeSpectralNorm_unique hr hβ (isMultiplicativeSpectralNorm_nu_sublattice Q hL (hG' t) hb) hν _ (leafRestriction_mem_characterSumFunctions hio hl (fun i => (hG t i).1) hf)]
  have hs : HasSubst (basisExpSubOne β) := onL_hs β
  have e : sb Q.l (onL io β f) = subst (fun l => sb Q.l (basisExpSubOne β l)) (map io f) :=
    subst_comp_subst_apply hs (nu_hasSubst Q.l_zero) _
  have hs' : HasSubst fun l => sb Q.l (basisExpSubOne β l) := by
    have := hs.comp (nu_hasSubst Q.l_zero)
    simp only [substAlgHom_apply] at this
    exact this
  have hm : ∀ l, basisExpSubOne β l ∈ HolomorphicFunctions β' (pr p t r) := fun l => by
    obtain ⟨K, hK⟩ : basisExpSubOne β l ∈ CharacterSumFunctions β Set.univ (pr p t r) :=
      (characterSumSubring₂ hr hβ ⊤).sub_mem (bracket_mem_characterSumFunctions (a := Pi.single l 1) (Set.mem_univ _)) (characterSumSubring₂ hr hβ ⊤).one_mem
    exact ⟨K, HLe_of_DLe_sublattice hr hb hK⟩
  have hY : ∀ l, Q.nu (pr p t r) (basisExpSubOne β l) ≤ torsionPointRadius p (k + 1) := fun l => by
    choose y hy using fun i => hb i (Pi.single l 1)
    have := LineCoordinates.c1_nu_rho Q hL (hG' t) y k fun i => by rw [← hy]; exact hk i l
    simpa only [← hy, basisExpSubOne] using this
  rw [DiscCoordinates.nu, e]
  refine m2_subst_le (fun i => (nu_rho_pos Q (hG' t) i).le) hs' (polyradiusGaussNorm_nonneg _ _)
    (fun l => gaussLe_mono (nu_Le_gauss (nu_restr Q (hG' t) (hm l))) (hY l)) _ fun d => ?_
  rw [coeff_map, hio]
  exact norm_coeff_mul_le_polyradiusGaussNorm (hf _ (MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ _)) d

theorem DLe_onL_zA_one (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (hG : Gen β r) (g : padicIntMvPowerSeries p h) :
    DLe β Set.univ r (onL io β (zA p g)) 1 :=
  DLe_of_HLe_sublattice hio hl hG (fun _ x => ⟨x, rfl⟩) (leafRestriction_mem_characterSumFunctions hio hl (fun i => (hG i).1) (zA_mem_H g)) zero_le_one
    (hle_leafRestriction_zA_one hio hl (fun i => (hG i).1) g)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
