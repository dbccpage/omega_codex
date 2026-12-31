import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.RadicalParts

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
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

theorem sh_decomp (hH : sh_H W N g h s ab ψ) (hL : sh_L W ab M k Ξ) [Fintype Ξ] :
    ∃ r : Ξ → (Fin (al p s ab ψ N).R → ℂ_[p]) →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p M,
      (∀ φ : ContinuousPadicComplexHoms p M, ∃ x ∈ sh_pi (fun i : Ξ => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])), ∑ i, r i (x i) = φ) ∧
      (∀ x ∈ sh_pi (fun i : Ξ => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])),
        ∑ i, r i (x i) = 0 ↔ x ∈ sh_pi (fun i : Ξ => ℂ_[p] ∙ (al p s ab ψ N).dz (i : Fin h → ℂ_[p]))) ∧
      (∀ x ∈ sh_pi (fun i : Ξ => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])),
        ∑ i, r i (x i) ∈ FormsVanishingOn p M N ↔ x ∈ sh_pi (fun i : Ξ => sh_ann ((al p s ab ψ N).SpanOfValuesAt (i : Fin h → ℂ_[p])))) ∧
      (∀ x ∈ sh_pi (fun i : Ξ => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])), ∑ i, r i (x i) ∈ Rad p M N ↔
        x ∈ sh_pi (fun i : Ξ => sh_ann ((al p s ab ψ N).SpanOfValuesAt (i : Fin h → ℂ_[p]) ⊔ (al p s ab ψ N).orthogonalComplementAt (i : Fin h → ℂ_[p])))) ∧
      ∀ (i : Ξ) (x : Fin (al p s ab ψ N).R → ℂ_[p]), x ∈ sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p]) →
        ∃ φ : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc (sh_chi W ψ (i : Fin h → ℂ_[p])) φ ∧ x = (fun r => φ (s ((eG g).symm r))) ∧
          ∀ m : M, (r i x : M → ℂ_[p]) m = φ ⟨m, hL.MLeW m.2⟩ := by
  classical
  choose lf hlf using fun i : Ξ => (sh_row s (sh_chi W ψ (i : Fin h → ℂ_[p]))).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (sh_row_inj hH (sh_tor hL i.2)))
  have hl : ∀ (i : Ξ) φ, lf i (sh_row s _ φ) = φ := fun i φ => LinearMap.congr_fun (hlf i) φ
  have hr : ∀ (i : Ξ) x, x ∈ sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p]) → sh_row s _ (lf i x) = x := fun i x hx => by
    obtain ⟨φ, rfl⟩ := (sh_row_iff hH (sh_tor hL i.2) x).1 hx
    rw [hl]
  have key : ∀ (S : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) (T : Ξ → Submodule ℂ_[p] (Fin (al p s ab ψ N).R → ℂ_[p])),
      (∀ v, ∀ φ ∈ S, sh_c (sh_conj hH.C hL) v φ ∈ S) →
      (∀ (i : Ξ) φ, sh_res hL.MLeW _ (sh_chi_M hH.C hL i.2) φ ∈ S ↔ sh_row s _ φ ∈ T i) →
      ∀ x ∈ sh_pi (fun i : Ξ => sh_X (al p s ab ψ N) (i : Fin h → ℂ_[p])),
        ∑ i, sh_res hL.MLeW _ (sh_chi_M hH.C hL i.2) (lf i (x i)) ∈ S ↔ x ∈ sh_pi T := by
    intro S T hS hT x hx
    have e : ∀ i, sh_res hL.MLeW _ (sh_chi_M hH.C hL i.2) (lf i (x i)) ∈ S ↔ x i ∈ T i := fun i =>
      (hT i _).trans (Iff.of_eq (congrArg _ (hr i _ ((sh_mem_pi _ _).1 hx i))))
    refine ⟨fun h0 => (sh_mem_pi _ _).2 fun i => (e i).1 ?_,
      fun h0 => Submodule.sum_mem _ fun i _ => (e i).2 ((sh_mem_pi _ _).1 h0 i)⟩
    exact sh_parts _ _ (character_at_point_injective hH.C hL) S hS _ (fun i v => sh_res_eig _ _ _ _ _ v) h0 i
  refine ⟨fun i => (sh_res hL.MLeW _ (sh_chi_M hH.C hL i.2)).comp (lf i), fun f => ?_, fun x hx => ?_,
    key _ _ (conj_mem_formsVanishingOn _ hH.Nn) fun i => restrict_mem_formsVanishingOn_iff_row_mem_annihilator hH hL i.2, key _ _ (sh_c_Rad _ hH.Nn) fun i => sh_res_Rad hH hL i.2,
    fun i x hx => ⟨lf i x, (lf i x).2, (hr i x hx).symm, fun _ => rfl⟩⟩
  · obtain ⟨x, hx, rfl⟩ := sh_split hH hL f
    choose φ hφ using fun i : Ξ => sh_res_onto hH hL i.2 _ (hx i)
    refine ⟨fun i => sh_row s _ (φ i), (sh_mem_pi _ _).2 fun i => (sh_row_iff hH (sh_tor hL i.2) _).2 ⟨_, rfl⟩,
      Finset.sum_congr rfl fun i _ => ?_⟩
    exact (congrArg _ (hl i _)).trans (hφ i)
  · exact (Submodule.mem_bot ℂ_[p]).symm.trans (key ⊥ _ (fun v φ e => by rw [(Submodule.mem_bot _).1 e, map_zero]; rfl)
      (fun i φ => (Submodule.mem_bot _).trans (sh_res_ker hH hL i.2 φ)) x hx)

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
