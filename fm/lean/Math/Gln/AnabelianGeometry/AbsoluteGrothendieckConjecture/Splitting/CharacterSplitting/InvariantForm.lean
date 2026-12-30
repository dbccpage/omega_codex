import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RowsAsCrossedHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.CharacterOnH2
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

theorem sh_transfer {F' : Type} [Group F'] [TopologicalSpace F'] {V : Subgroup F'} (e : V ≃* M)
    (he : Continuous e) (he' : Continuous e.symm) {a b : Fin g → V} (hS : SurfSys p V g a b) :
    SurfSys p M g (fun i => e (a i)) (fun i => e (b i)) := by
  obtain ⟨h2, hrel, hU⟩ := hS
  refine ⟨h2, ?_, fun P _ _ hP α β hr => ?_⟩
  · have := congrArg e hrel
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa [Function.comp_def] using this
  · obtain ⟨t, ⟨h1, ha, hb⟩, hu⟩ := hU P hP α β hr
    refine ⟨t.comp e.symm.toMonoidHom, ⟨h1.comp_continuous he', by simpa using ha, by simpa using hb⟩, ?_⟩
    rintro t' ⟨h1', ha', hb'⟩
    have := hu (t'.comp e.toMonoidHom) ⟨h1'.comp_continuous he, ha', hb'⟩
    ext z
    simp [← this]

theorem sh_surf (hP : ProP p F) (hW : IsOpen (W : Set F)) (hM : IsOpen (M : Set F)) (hMW : M ≤ W)
    {a b : Fin g → W} (hS : SurfSys p W g a b) : Surf p M := by
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hW).isCompact
  obtain ⟨g', a', b', hS'⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p W (TorsionPointWeights.proP_of_isOpen_subgroup₂ hP hW)
    ⟨g, _, _, AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.fr_surfTop p hS⟩ (M.subgroupOf W) (hM.preimage continuous_subtype_val)
  exact ⟨g', _, _, sh_transfer (Subgroup.subgroupOfEquivOfLe hMW)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    ((continuous_subtype_val.subtype_mk _).subtype_mk _) hS'⟩

theorem sh_invar (hP : ProP p F) (hW : IsOpen (W : Set F)) (hM : IsOpen (M : Set F)) (hMW : M ≤ W)
    {a b : Fin g → W} (hS : SurfSys p W g a b) {g' g'' : ℕ} {a' b' : Fin g' → M} (hS' : SurfSys p M g' a' b')
    {a'' b'' : Fin g'' → M} (hS'' : SurfSys p M g'' a'' b'')
    (hl : ∀ l l', IsHom p W l → IsHom p W l' → SecondMomentModules.om p a'' b'' l l' = SecondMomentModules.om p a' b' l l') (φ φ' : ContinuousPadicComplexHoms p M) :
    intersectionFormCp p a'' b'' φ φ' = intersectionFormCp p a' b' φ φ' := by
  classical
  obtain ⟨u, -, -, hu⟩ := Sub.exists_ne_zero_cupForm_multiplier p hP hM hM le_rfl hS' hS''
  obtain ⟨d, hd, -, hd'⟩ := Sub.exists_ne_zero_cupForm_multiplier p hP hW hM hMW hS hS'
  have res : ∀ {l}, IsHom p W l → IsHom p M l := fun hl =>
    ⟨hl.1.mono hMW, fun x hx y hy => hl.2 x (hMW hx) y (hMW hy)⟩
  have hu1 : u = 1 := by
    obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
    let i0 : Fin g := ⟨0, lt_of_lt_of_le (by norm_num) hS.1⟩
    have ha' : ∀ i j, π j (a i) = if Sum.inl i = j then 1 else 0 := fun i j => hπe j (.inl i)
    have hb' : ∀ i j, π j (b i) = if Sum.inr i = j then 1 else 0 := fun i j => hπe j (.inr i)
    have h1 : SecondMomentModules.om p a b (π (.inl i0)) (π (.inr i0)) = 1 := by simp [SecondMomentModules.om, ha', hb']
    have h2 := hu _ _ (res (hπ (.inl i0))) (res (hπ (.inr i0)))
    rw [hl _ _ (hπ _) (hπ _), hd' _ _ (hπ _) (hπ _), h1, mul_one] at h2
    exact (mul_right_cancel₀ hd ((one_mul d).trans h2)).symm
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS'
  have e1 := u0_h2_span p hM hS' hπ hπe φ.2
  have e2 := u0_h2_span p hM hS' hπ hπe φ'.2
  rw [intersectionFormCp_sum_left p a'' b'' _ _ _ _ e1, intersectionFormCp_sum_left p a' b' _ _ _ _ e1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intersectionFormCp_sum_right p a'' b'' _ _ _ _ e2, intersectionFormCp_sum_right p a' b' _ _ _ _ e2]
  simp only [intersectionFormCp_coe, hu _ _ (hπ _) (hπ _), hu1, one_mul]

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
