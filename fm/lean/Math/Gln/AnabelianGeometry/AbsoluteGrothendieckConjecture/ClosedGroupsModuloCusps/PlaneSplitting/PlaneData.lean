import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.OneLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.LeadingTerm

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
open AbsoluteGrothendieck.L0 (onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}
variable {n : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin 1 → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}

theorem restrict_groupLike_sub_one_eq_bracket_sub_one (lin : DiscClassDeformation.Lin io β) (a : Fin h → ℤ_[p]) : onL io β (zA p (th p a - 1)) = br β a - 1 := by
  rw [map_sub, map_one, onL_sub, onL_one, onL_th io β lin]; rfl

theorem sum_br_sub_one_mul_onL_eq_zero (lin : DiscClassDeformation.Lin io β) {m : Fin R → padicIntMvPowerSeries p h} (hm : dZ p δ m = 0) :
    ∑ i, (br β (δ i) - 1) * onL io β (zA p (m i)) = 0 := by
  have := congrArg (fun f => onL io β (zA p f)) hm
  simp only [dZ, map_sum, map_mul, onL_sum, onL_mul, restrict_groupLike_sub_one_eq_bracket_sub_one lin, map_zero, onL_zero] at this
  simpa only [mul_comm] using this

theorem boundary_koszul_eq_zero (r0 l0 : Fin R) : dZ p δ (kos p δ r0 l0) = 0 := by
  simp only [dZ, kos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem exists_sum_mul_cusp_eq_bracket_sub_one (H : IsCuspSplittingData p n act N U T δ ρ lam) (lin : DiscClassDeformation.Lin io β) (k : Fin R) : ∃ u : Fin R → padicIntMvPowerSeries p h,
    ∑ i, onL io β (zA p (u i)) * onL io β (zA p (ρ 0 i)) = br β (δ k) - 1 := by
  obtain ⟨u, hu⟩ := H.ρ_uni k 0
  have := congrArg (fun f => onL io β (zA p f)) (hu 0)
  simp only [if_true, map_sum, map_mul, onL_sum, onL_mul, restrict_groupLike_sub_one_eq_bracket_sub_one lin] at this
  exact ⟨u, this⟩

theorem plane_data_of_polynomial_bound (hE : HolomorphicEigenvectorExpansion p) (hD : Diag_Cut p) (hP : Pole_Cut p) (H : IsCuspSplittingData p n act N U T δ ρ lam)
    (hT : H.dat.Tan io β ![1, 0]) (hG : Gen β r) (hG1 : Gen β r1) (hdom : Dom p β r) (hdom1 : Dom p β r1)
    (hr : ∀ i, r i ≤ r1 i) {μ : ℝ} {Γ : Finset CC} (hμ : 0 < μ) (hω : μ * r 0 < expConvergenceRadius p)
    (hρ : ∀ i, WeightedEulerOperator ![1, 0] (onL io β (zA p (ρ 0 i))) + ∑ l, onL io β (T i l) * onL io β (zA p (ρ 0 l)) =
      onL io β (zA p (ρ 0 i))) (r0 l0 : Fin R)
    (hA : ∀ (zz : ℕ → Fin R → LeafSeriesFractionField 1 CC) (ε : ℕ → Fin R → Fin R → PS 1 CC), Seq p H.dat lam io β r0 l0 zz →
      (∀ j i i', ε j i i' ∈ CharacterSumFunctions β Set.univ r1 ∧ zz j i * ik (onL io β (zA p (ρ 0 i'))) -
        zz j i' * ik (onL io β (zA p (ρ 0 i))) = ik (ε j i i')) →
      ∃ K : ℝ, ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → ∀ i i',
        HLe β r1 (P.sum fun j a => MvPowerSeries.C a * ε j i i') (K * B)) :
    ∃ (q : ℕ) (w : Fin q → Fin R → Fin R → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC),
      (∀ n, a n ∈ CharacterSumFunctions β Set.univ r ∧ (∀ i j, w n i j ∈ CharacterSumFunctions β Set.univ r) ∧
        lgK (fun i => br β (δ i) - 1) (fun i => onL io β (zA p (ρ 0 i))) (w n) ∧
        ∀ i j, WeightedEulerOperator ![1, 0] (w n i j) + lgA (T.map (onL io β)) (onL io β (OpenSubgroupModule.lg p lam) - 2) (w n) i j =
          MvPowerSeries.C (x n) * MvPowerSeries.X 0 * w n i j) ∧
      ∀ i j, MvPowerSeries.X 0 * onL io β (zA p (kos p δ r0 l0 i)) * onL io β (zA p (ρ 0 j)) -
        MvPowerSeries.X 0 * onL io β (zA p (kos p δ r0 l0 j)) * onL io β (zA p (ρ 0 i)) = ∑ n, a n * w n i j := by
  have hio := hT.1
  have lin : DiscClassDeformation.Lin io β := fun i => (hT.2.2 i).2.1
  have hβ := beta_add_of_lin io lin
  have inj : Function.Injective (ik : PS 1 CC → LeafSeriesFractionField 1 CC) := IsFractionRing.injective _ _
  let zz : ℕ → Fin R → LeafSeriesFractionField 1 CC := Nat.rec (fun i => ik (MvPowerSeries.X 0 * onL io β (zA p (kos p δ r0 l0 i))))
    fun _ z i => (sK 1 CC)⁻¹ * (EulerDerivationFractionField ![1, 0] (z i) + ∑ l, ik (onL io β (T i l)) * z l +
      ik (onL io β (OpenSubgroupModule.lg p lam)) * z i - z i)
  have hs : Seq p H.dat lam io β r0 l0 zz := ⟨fun _ => rfl, fun j i => mul_inv_cancel_left₀ sK_ne _⟩
  have z0 : ∀ i, zz 0 i = ik (MvPowerSeries.X 0 * onL io β (zA p (kos p δ r0 l0 i))) := fun _ => rfl
  choose ε e1 e2 using hP h R n act N U T δ ρ lam H CC io β r1 hT hG1 hdom1 r0 l0 zz hs
  obtain ⟨K, hK⟩ := hA zz ε hs fun j i i' => ⟨e1 j i i', e2 j i i'⟩
  have mem : ∀ {f : padicComplexPowerSeries p h}, f ∈ openDiscConvergentSubring p h → onL io β f ∈ CharacterSumFunctions β Set.univ r1 :=
    fun hf => leafRestriction_mem_characterSumFunctions hio lin (fun i => (hG1 i).1) hf
  obtain ⟨s1, s2⟩ := wedge_sequence_recursion (T.map (onL io β)) (onL io β (OpenSubgroupModule.lg p lam)) (fun i => br β (δ i) - 1)
    (fun i => onL io β (zA p (ρ 0 i))) zz ε hρ
    (fun i => by
      have := congrArg (onL io β) (H.d_th i)
      rw [leafRestriction_discEuler io β N ![1, 0] fun i => (hT.2.2 i).2.2] at this
      simp only [onL_sum, onL_mul, restrict_groupLike_sub_one_eq_bracket_sub_one lin] at this
      exact this)
    (sum_br_sub_one_mul_onL_eq_zero lin (H.d_ρ 0))
    (by
      have := congrArg (fun f => (ik (MvPowerSeries.X 0 * f) : LeafSeriesFractionField 1 CC)) (sum_br_sub_one_mul_onL_eq_zero lin (boundary_koszul_eq_zero (δ := δ) r0 l0))
      simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [z0, ← map_mul, mul_left_comm])
    hs.2 e2
  obtain ⟨q, w, x, a, h1, h2⟩ := exists_wedge_eigenvector_expansion hE hD (T.map (onL io β)) (onL io β (OpenSubgroupModule.lg p lam) - 2) _ _ ε
    ⟨hio, fun i => ⟨(hT.2.2 i).1, lin i⟩⟩ hG hG1 hdom hr hμ hω (fun i j => mem (H.T_hol · · i j))
    (by
      have := mem (sub_mem (sum_log_mem_H lam) (add_mem (one_mem _) (one_mem _)))
      rwa [onL_sub, onL_add, onL_one, one_add_one_eq_two (R := PS 1 CC)] at this)
    (fun i => restrict_groupLike_sub_one_eq_bracket_sub_one lin (δ i) ▸ mem (zA_mem_H _)) (fun i => mem (zA_mem_H _)) (e1 0) s1 s2 hK
  refine ⟨q, w, x, a, h1, fun i j => (inj ?_).trans (h2 i j)⟩
  rw [← e2, z0, z0, map_sub, map_mul, map_mul ik _ (onL io β (zA p (ρ 0 i)))]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
