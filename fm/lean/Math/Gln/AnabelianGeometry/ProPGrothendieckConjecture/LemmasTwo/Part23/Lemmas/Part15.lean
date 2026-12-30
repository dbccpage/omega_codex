import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions.C Matrix Module MvPowerSeries
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
theorem iq_off_finite_of_gram_det_ne_zero (fx : IR.FX) (jm : IR.SurfaceCohomologyMatrixStatement) (tp : IR.SeriesVanishingAtTorsionPoints) (kb : IR.SurfaceFoxMatrixProducts) (bf : VirtuallySolubleAction.BoundedFunctionRingProperties) : IR.ForallSurfaceLayer fun p _ _ _ _ G O _ x χ => IR.SurfaceGramDetNeZero G x χ →
    ∃ S : Finset O, (∀ y ∈ S, ∃ l : O →* Multiplicative ℤ_[p], Continuous l ∧ l y ≠ 1) ∧ ∀ ψ : O →* ℂ_[p], IsLocallyConstant ψ → (∀ y ∈ S, ψ y ≠ 1) → IsIrreducibleAtCharacter G ψ := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 O h x χ hO hx ⟨k, t, hk, ht, h0⟩
  obtain ⟨-, -, f3, -⟩ := fx p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  replace jm := jm p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  obtain ⟨-, kb, -⟩ := kb p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO.1).isCompact
  have dn : Dense (Subgroup.closure (Set.range x) : Set O) := by
    have m : ∀ i, x i ∈ (Subgroup.closure (Set.range x)).topologicalClosure := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
    exact fun y => SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ h2 hO.1) hx.2.1 _ (Subgroup.isClosed_topologicalClosure _) (by rintro (i | i) <;> exact m _) y
  obtain ⟨b1, b2, -⟩ := bf p O (Fin h ⊕ Fin h) x χ (proP_of_isOpen_subgroup₅ h2 hO.1) hx.2.2.1 hx.2.2.2 dn
  set T := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
  let i : Fin h ⊕ Fin h := .inl ⟨0, zero_lt_two.trans_le hx.2.1.1⟩
  have core : ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → ev (X i * t.det) ≠ 0 → IsIrreducibleAtCharacter ((↑) '' (G : Set (MulAut Q))) ψ := by
    intro ev ψ c e n
    rw [map_mul, mul_ne_zero_iff] at n
    have u : ∃ i, IsUnit (ev (X i)) := ⟨i, n.1.isUnit⟩
    have on : ∀ k ∈ T, ∃ A, IsActionOnCohomology ψ k A := fun k hk => by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm k hk
      exact (r J t δ j _ ev ψ c e u).2.imp fun _ s => s.1
    have tr : ∀ k ∈ T, ∀ J t δ A, IsSurfaceCohomologyMatrix x χ k J t δ → IsActionOnCohomology ψ k A → LinearMap.trace _ _ A = ev t := fun k hk J t δ A j o => by
      obtain ⟨B, o', s, -⟩ := ((jm k hk).2 J t δ j _ ev ψ c e u).2
      rwa [gi_uniq o o']
    obtain ⟨β⟩ : Nonempty (Basis (Fin (2 * h - 2)) ℂ_[p] (IR.TwistedFirstCohomology ψ)) := by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm id gi_id
      exact (r J t δ j _ ev ψ c e u).1
    have := Module.Finite.of_basis β
    have d : finrank ℂ_[p] (IR.TwistedFirstCohomology ψ) = 2 * h - 2 := by rw [finrank_eq_card_basis β, Fintype.card_fin]
    choose A o using fun i => on _ (hk i)
    have m : (of fun i j => LinearMap.trace _ _ (A j * A i)).det = ev t.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      obtain ⟨J, δ, s⟩ := ht i j
      exact tr _ (gi_comp (hk i) (hk j)) J _ δ _ s (gi_mul (o i) (o j))
    exact (gi_sub (twistedCoboundaries_le_cocycles (e ▸ c.comp hx.2.2.1)) on).2 (irreducible_of_span_end_eq_top ((span_top_iff_trace_gram_det_ne_zero d).2 ⟨A, fun i => ⟨_, hk i, o i⟩, m.symm ▸ n.2⟩))
  have evx : ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev.toMonoidHom.comp χ = ψ := fun ψ c => by
    obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev, TrivSqZeroExt.continuous_fst.comp c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y)⟩
  classical
  let φ : VirtuallySolubleAction.Pt p O → ℂ_[p] := fun ψ => if c : Continuous ψ then (evx ψ c).choose (X i * t.det) else 0
  have φe : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → φ (ev.toMonoidHom.comp χ) = ev (X i * t.det) := fun ev c => by
    have cc : Continuous (ev.toMonoidHom.comp χ) := c.comp hx.2.2.1
    have s := (evx _ cc).choose_spec
    rw [show φ (ev.toMonoidHom.comp χ) = (evx _ cc).choose (X i * t.det) from dif_pos cc, continuous_eval_mvPowerSeries_ext s.1 c fun j => ?_]
    have := DFunLike.congr_fun s.2 (x j)
    simpa [hx.2.2.2] using this
  have φB : φ ∈ VirtuallySolubleAction.BoundedCharacterFunctions p O := (b1 φ).2 ⟨Finsupp.single (X i * t.det) 1, fun ev c => (φe ev c).trans ((Finsupp.sum_single_index (h := fun g (a : PadicAlgCl p) => a • ev g) (zero_smul _ _)).trans (one_smul _ _)).symm⟩
  obtain ⟨ev₀, c₀, n₀⟩ : ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev (X i * t.det) ≠ 0 := by
    by_contra! u
    refine mul_ne_zero (a := X i) (fun z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single i 1)) z) h0 (MvPowerSeries.ext fun d => ?_)
    have := tp p _ Unit (fun _ => X i * t.det) (fun _ => 1) (fun ev c _ => by simp only [u ev c, mul_zero, Finset.sum_const_zero]) d
    rw [Fintype.sum_unique, one_mul] at this
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
  obtain ⟨S, hS, H⟩ := b2 (fun ψ => IsIrreducibleAtCharacter ((↑) '' (G : Set (MulAut Q))) ψ) ⟨φ, φB, ⟨_, trivial, c₀.comp hx.2.2.1, (φe ev₀ c₀).trans_ne n₀⟩, fun ψ _ c n => by
    obtain ⟨ev, c', e⟩ := evx ψ c
    exact core ev ψ c' e.symm (by rwa [← φe ev c', e])⟩
  refine ⟨S, fun y m => ?_, fun ψ lc n => H ψ lc (fun y hy => ?_) n⟩
  · exact by_contra fun q => hS y m fun l c => by_contra fun n => q ⟨l, c, n⟩
  · obtain ⟨ev, -, e⟩ := evx ψ lc.continuous
    rw [← e]
    exact (congrArg ev ((kb y).2.1.2 hy)).trans (map_one ev)
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
