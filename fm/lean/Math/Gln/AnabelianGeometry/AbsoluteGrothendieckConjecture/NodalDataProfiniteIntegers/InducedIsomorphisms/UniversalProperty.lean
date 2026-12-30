import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CompatibleFamilies

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism Topology AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
theorem profinite_universal_property : Lim_Cut := by
  intro F _ _ _ _ _ _ k n G hPolynomialPresentation P _ _ _ _ _ _ φ s hφ hcmp
  let ι := {U : Subgroup P // IsOpen (U : Set P) ∧ U.Normal}
  have hn : ∀ i : ι, (i.1).Normal := fun i => i.2.2
  have hfin : ∀ i : ι, Finite (P ⧸ i.1) := fun i => Subgroup.quotient_finite_of_isOpen i.1 i.2.1
  have : Nonempty ι := ⟨⟨⊤, by simp, inferInstance⟩⟩
  have hd : ∀ i j : ι, ∃ l : ι, l.1 ≤ i.1 ⊓ j.1 := fun i j =>
    ⟨⟨i.1 ⊓ j.1, i.2.1.inter j.2.1, by have := hn i; have := hn j; infer_instance⟩, le_rfl⟩
  let φi : ∀ i : ι, ∀ v, G.D v →* P ⧸ i.1 := fun i v => (QuotientGroup.mk' i.1).comp (φ v)
  let si : ∀ i : ι, Fin k → P ⧸ i.1 := fun i e => (QuotientGroup.mk' i.1) (s e)
  have hE : ∀ i : ι, ∃! a : (F →* P ⧸ i.1) × (Fin (G.r + 1) → P ⧸ i.1),
      IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ G.Over (φi i) (si i) a.1 a.2 := fun i => by
    have := hfin i
    exact hPolynomialPresentation (P ⧸ i.1) (φi i) (si i)
      (fun v => (isLocallyConstant_quotientGroup_mk i.1 i.2.1).comp_continuous (hφ v)) (pt_cmp_map G _ φ s hcmp)
  choose a ha using fun i => (hE i).exists
  have hu : ∀ i (b : (F →* P ⧸ i.1) × (Fin (G.r + 1) → P ⧸ i.1)), IsLocallyConstant b.1 → b.2 0 = 1 →
      G.Over (φi i) (si i) b.1 b.2 → b = a i := fun i b h1 h2 h3 => (hE i).unique ⟨h1, h2, h3⟩ (ha i)
  have hsol : ∀ (ψ' : F →* P) (q' : Fin (G.r + 1) → P), Continuous ψ' → q' 0 = 1 → G.Over φ s ψ' q' →
      ∀ i : ι, ((QuotientGroup.mk' i.1).comp ψ', fun v => (QuotientGroup.mk' i.1) (q' v)) = a i := by
    intro ψ' q' hc h0 hov i
    exact hu i _ ((isLocallyConstant_quotientGroup_mk i.1 i.2.1).comp_continuous hc) (by simp [h0])
      (pt_over_map G _ φ s ψ' q' hov)
  have hji : ∀ i j : ι, ∀ hij : j.1 ≤ i.1, a i = ((QuotientGroup.map j.1 i.1 (MonoidHom.id P)
      (by simpa using hij)).comp (a j).1, fun v => QuotientGroup.map j.1 i.1 (MonoidHom.id P)
      (by simpa using hij) ((a j).2 v)) := by
    intro i j hij
    set m : P ⧸ j.1 →* P ⧸ i.1 := QuotientGroup.map j.1 i.1 (MonoidHom.id P) (by simpa using hij)
    have h3 := pt_over_map G m (φi j) (si j) _ _ (ha j).2.2
    have hmφ : (fun v => m.comp (φi j v)) = φi i := by
      funext v
      ext d
      rfl
    have hms : (fun e => m (si j e)) = si i := by
      funext e
      rfl
    rw [hmφ, hms] at h3
    exact (hu i _ ((ha j).1.comp m) (by simp [(ha j).2.1]) h3).symm
  have hsep : ∀ w w' : P, (∀ i : ι, (w : P ⧸ i.1) = (w' : P ⧸ i.1)) → w = w' := by
    intro w w' h
    have := eq_one_of_mem_all_open_normal₂ (w⁻¹ * w') (fun N hNo hNn => QuotientGroup.eq.1 (h ⟨N, hNo, hNn⟩))
    rwa [inv_mul_eq_one] at this
  choose ψf hψf using fun g : F => pt_lift (fun i : ι => i.1) (fun i => i.2.1) hd (fun i => (a i).1 g)
    (fun i j hij w hw => by rw [hji i j hij, MonoidHom.comp_apply, ← hw]; rfl)
  choose qf hqf using fun v : Fin (G.r + 1) => pt_lift (fun i : ι => i.1) (fun i => i.2.1) hd
    (fun i => (a i).2 v) (fun i j hij w hw => by rw [hji i j hij]; simp only; rw [← hw]; rfl)
  let ψ : F →* P :=
    { toFun := ψf
      map_one' := hsep _ _ fun i => by rw [hψf, map_one, QuotientGroup.mk_one]
      map_mul' := fun g h => hsep _ _ fun i => by rw [hψf, map_mul, QuotientGroup.mk_mul, hψf, hψf] }
  have hc : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    rw [ContinuousAt, map_one]
    intro V hV
    obtain ⟨U, hUo, hUn, hUV⟩ := exists_open_normal_subset_of_mem_nhds V hV
    let i : ι := ⟨U, hUo, hUn⟩
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (((ha i).1.isOpen_fiber 1).mem_nhds (map_one (a i).1)) fun g hg => hUV ?_
    have h1 := hψf g i
    rw [show (a i).1 g = 1 from hg] at h1
    exact (QuotientGroup.eq_one_iff _).1 h1
  refine ⟨(ψ, qf), ⟨hc, hsep _ _ fun i => by rw [hqf, (ha i).2.1, QuotientGroup.mk_one],
    fun v d => hsep _ _ fun i => ?_, fun e => hsep _ _ fun i => ?_⟩, ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqf,
      show ((ψ (d : F) : P) : P ⧸ i.1) = (a i).1 d from hψf _ i, (ha i).2.2.1 v d]
    rfl
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqf, hqf,
      show ((ψ (G.t e) : P) : P ⧸ i.1) = (a i).1 (G.t e) from hψf _ i, (ha i).2.2.2 e]
    rfl
  · rintro ⟨ψ', q'⟩ ⟨hc', h0', hov'⟩
    have := hsol ψ' q' hc' h0' hov'
    refine Prod.ext (MonoidHom.ext fun g => hsep _ _ fun i => ?_) (funext fun v => hsep _ _ fun i => ?_)
    · have h := congrArg (fun b => b.1 g) (this i)
      show ((ψ' g : P) : P ⧸ i.1) = ((ψf g : P) : P ⧸ i.1)
      rw [hψf g i]
      exact h
    · have h := congrArg (fun b => b.2 v) (this i)
      show ((q' v : P) : P ⧸ i.1) = ((qf v : P) : P ⧸ i.1)
      rw [hqf v i]
      exact h


end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
