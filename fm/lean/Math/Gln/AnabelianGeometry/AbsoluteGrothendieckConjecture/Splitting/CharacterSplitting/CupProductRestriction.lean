import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.InvariantForm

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

theorem sh_cup_one {g' : ℕ} (a w : ProPSurfaceGroupDuality.Gen g' 0 → ℂ_[p]) : ProPSurfaceGroupDuality.cup 1 a w =
    ∑ i, (a (ProPSurfaceGroupDuality.ga i) * w (ProPSurfaceGroupDuality.gb i) - a (ProPSurfaceGroupDuality.gb i) * w (ProPSurfaceGroupDuality.ga i)) := by
  have hr : ProPSurfaceGroupDuality.surfaceRelator₄ (1 : ProPSurfaceGroupDuality.Gen g' 0 → ℂ_[p]ˣ) = 1 := by simp [ProPSurfaceGroupDuality.surfaceRelator₄]
  obtain ⟨-, -, -, h4, -, -, -, -, -, h10⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℂ_[p] g' 0 1 hr
  have h5 := (ProPSurfaceGroupDuality.compactSupportCohomologyCone_holds ℂ_[p] g' 0 1 hr).2.2.2.2.1 w
  have h := h10 rfl (ProPSurfaceGroupDuality.CupProductMatrix 1 *ᵥ w)
    (Sum.elim (fun i => -a (ProPSurfaceGroupDuality.gb i)) (Sum.elim (fun i => a (ProPSurfaceGroupDuality.ga i)) fun c => c.elim0))
  rw [ProPSurfaceGroupDuality.bf, h5] at h
  rw [h4]
  simp only [dotProduct, Fintype.sum_sum_type, ProPSurfaceGroupDuality.UnderlyingCochain, ProPSurfaceGroupDuality.jd, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, one_mul, ← Finset.sum_add_distrib] at h ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)) <;> ring

theorem cup_product_operator_eq_self_genus_zero {g' : ℕ} (u : ProPSurfaceGroupDuality.Gen g' 0 → ℂ_[p]ˣ) (w : ProPSurfaceGroupDuality.Gen g' 0 → ℂ_[p]) : ProPSurfaceGroupDuality.UnderlyingCochain u w = w := by
  funext t
  rcases t with i | i | c
  · simp [ProPSurfaceGroupDuality.UnderlyingCochain, ProPSurfaceGroupDuality.jd]
  · simp [ProPSurfaceGroupDuality.UnderlyingCochain, ProPSurfaceGroupDuality.jd]
  · exact c.elim0
theorem sh_relativeCochain {V : Type} {g' : ℕ} (s : ProPSurfaceGroupDuality.Gen g' 0 → V) (φ : V → ℂ_[p]) (m : Fin 0 → ℂ_[p]) :
    ProPSurfaceGroupDuality.relativeCochain s φ m = φ ∘ s := by
  funext t
  rcases t with i | i | c
  · rfl
  · rfl
  · exact c.elim0

theorem sh_cup (hP : ProP p F) (hW : IsOpen (W : Set F)) (hM : IsOpen (M : Set F)) (hMW : M ≤ W) (hS : Sys p W g s)
    {g' : ℕ} {a' b' : Fin g' → M} (hS' : SurfSys p M g' a' b') (χ : W →* ℂ_[p]ˣ)
    (hχ : Continuous fun v => (χ v : ℂ_[p])) (h1 : ∀ m : W, (m : F) ∈ M → χ m = 1) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ∀ φ φ' : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc χ φ → ProPSurfaceGroupDuality.IsCoc χ⁻¹ φ' →
      intersectionFormCp p a' b' (fun m => φ ⟨m, hMW m.2⟩) (fun m => φ' ⟨m, hMW m.2⟩) =
        d * ((φ ∘ s) ⬝ᵥ (ProPSurfaceGroupDuality.CupProductMatrix (χ ∘ s) *ᵥ (φ' ∘ s))) := by
  classical
  letI := TorsionPointWeights.padicIntAlgebraCp p
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hW).isCompact
  obtain ⟨d, hd, -, hd'⟩ := Sub.exists_ne_zero_cupForm_multiplier p hP hW hM hMW hS hS'
  let s' : ProPSurfaceGroupDuality.Gen g' 0 → W := Sum.elim (fun i => Subgroup.inclusion hMW (a' i))
    (Sum.elim (fun i => Subgroup.inclusion hMW (b' i)) fun c => c.elim0)
  have hO : ProPSurfaceGroupDuality.Over p s s' d (fun c => c.elim0) (fun c => c.elim0) (fun c => c.elim0) := by
    refine ⟨?_, ⟨fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩, fun c => c.elim0,
      fun _ l l' hl hl' => ?_⟩
    · have := congrArg (Subgroup.inclusion hMW) hS'.2.1
      rw [map_list_prod, List.map_ofFn, map_one] at this
      simpa [ProPSurfaceGroupDuality.surfaceRelator₄, s', Function.comp_def] using this
    · have ext : ∀ l : W → ℤ_[p], IsHom p ⊤ l → IsHom p W fun x => if hx : x ∈ W then l ⟨x, hx⟩ else 0 := by
        intro l hl
        refine ⟨continuousOn_iff_continuous_restrict.2 ?_, fun x hx y hy => ?_⟩
        · exact (continuousOn_univ.1 hl.1).congr fun x => by
            have hx : (x : F) ∈ W := x.2
            change _ = dite _ _ _
            rw [dif_pos hx]
        · simp only [dif_pos hx, dif_pos hy, dif_pos (mul_mem hx hy)]
          exact hl.2 ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial
      have := hd' _ _ (ext l hl) (ext l' hl')
      simp only [SecondMomentModules.om, SetLike.coe_mem, dif_pos, hMW (Subtype.prop _), Subtype.coe_eta] at this
      exact this
  refine ⟨algebraMap ℤ_[p] ℂ_[p] d, ?_, fun φ φ' hφ hφ' => ?_⟩
  · exact (map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 (PadicInt.coe_ne_zero.2 hd)
  · have hPr := TorsionPointWeights.pres_of_sys hS
    have h := (ProPSurfaceGroupDuality.cupProductMulDegree_holds p W g 0 g' 0 s s' d _ _ _ (TorsionPointWeights.proP_of_isOpen_subgroup₂ hP hW) hPr hO ℂ_[p] (TorsionPointWeights.isCoef_padicComplex p) χ hχ φ φ'
      (fun c => c.elim0) (fun c => c.elim0) hφ hφ' (by rw [cup_product_operator_eq_self_genus_zero, sh_relativeCochain]) (fun c => c.elim0)).2
    have e : χ ∘ s' = 1 := by
      funext t
      rcases t with i | i | c
      · exact h1 _ (a' i).2
      · exact h1 _ (b' i).2
      · exact c.elim0
    have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (χ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hPr.1, map_one]
    rw [e, sh_relativeCochain, sh_relativeCochain, sh_cup_one, (ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℂ_[p] g 0 _ hrel).2.2.2.1, Algebra.smul_def] at h
    exact h

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
