import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.EdgeExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.ProcyclicGeneratorLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Sk Gens HasCompatibleGeneratingSystems EdgeRelation zb yG)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂ (flagFamily_ev_symm_apply procyclicGeneratorLifting_statement)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching (procyclic_inv₂)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ProfinitePowInjective exists_profiniteIntHom_range_eq_procyclic profinitePow_map profinitePow_unique exists_unit_profinitePow_of_procyclic_eq)
noncomputable section

theorem exists_unit_pow_of_procyclic_eq {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] {y z : A} (h : Cyc y = Cyc z) : ∃ u : ProfiniteInt₂ˣ, PwA z u y := by
  obtain ⟨e, he, h1, -⟩ := exists_profiniteIntHom_range_eq_procyclic z
  have i1 : T2Space (Multiplicative ProfiniteInt₂) := inferInstanceAs (T2Space ProfiniteInt₂)
  have i2 : TotallyDisconnectedSpace (Multiplicative ProfiniteInt₂) := inferInstanceAs (TotallyDisconnectedSpace ProfiniteInt₂)
  have i3 : CompactSpace (Multiplicative ProfiniteInt₂) := inferInstanceAs (CompactSpace ProfiniteInt₂)
  obtain ⟨γ, g1, g2⟩ := procyclicGeneratorLifting_statement (Multiplicative ProfiniteInt₂) A e (Multiplicative.ofAdd 1) y he (h1.symm ▸ h)
  have k : ∀ u : ProfiniteInt₂, PwA (Multiplicative.ofAdd (1 : ProfiniteInt₂)) u (Multiplicative.ofAdd u) := fun u =>
    ⟨MonoidHom.id _, continuous_id, rfl, rfl⟩
  have hf : ProfinitePowInjective (Multiplicative.ofAdd (1 : ProfiniteInt₂)) := fun u u' w a b =>
    Multiplicative.ofAdd.injective ((profinitePow_unique (k u) a).trans (profinitePow_unique b (k u')))
  obtain ⟨u, hu⟩ := exists_unit_profinitePow_of_procyclic_eq hf g1
  have := profinitePow_map e he hu
  rw [h1, g2] at this
  exact ⟨u, this⟩

theorem exists_gens_conj_of_cyc_eq (hR : Rem_Cut) {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] {g m : ℕ} {a a' : Fin g → A} {y z : Fin m → A} (hG : Gens a a' z)
    (h : Cyc y = Cyc z) : ∃ (c c' : Fin g → A) (w d : Fin m → A), Gens c c' w ∧
      ∀ j : Fin m, w j = d j * y j * (d j)⁻¹ := by
  obtain ⟨u, hu⟩ := exists_unit_pow_of_procyclic_eq h
  obtain ⟨c, c', w, h1, h2⟩ := hR A g m a a' z u hG
  choose d hd using h2
  refine ⟨c, c', w, d, h1, fun j => ?_⟩
  have k : PwA (z j) u (y j) := profinitePow_map (Pi.evalMonoidHom (fun _ : Fin m => A) j) (continuous_apply j) hu
  rw [profinitePow_unique k (hd j)]
  group

variable (p : ℕ) [Fact p.Prime]

theorem flagGenerators_mrk_holds : Mrk_Cut p := by
  intro hR F _ _ _ _ _ _ k S D y hy t a a' z hW hC hx
  have h0 : ∀ v : Fin (S.r + 1), ∃ (c c' : Fin (S.gv v) → D v) (w d : Fin (S.nv v) → D v), Gens c c' w ∧
      ∀ j : Fin (S.nv v), w j = d j * yG (S.gr D y hy t a a' z) v j * (d j)⁻¹ := fun v => by
    have : CompactSpace (D v) := isCompact_iff_compactSpace.1 (hW.1 v).1.isCompact
    exact exists_gens_conj_of_cyc_eq hR (hW.1 v).2.2.1 (hW.1 v).2.2.2
  choose c c' w d0 hg hw using h0
  obtain ⟨y', hy1⟩ : ∃ y' : GraphFlag k 0 → F, ∀ b, y' b = w (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩) := ⟨_, fun _ => rfl⟩
  have hy' : ∀ b : GraphFlag k 0, y' b ∈ D (S.vx b) := fun b => hy1 b ▸ Subtype.property _
  have hd : ∀ b : GraphFlag k 0, ∃ d ∈ D (S.vx b), y' b = d * y b * d⁻¹ := fun b => by
    refine ⟨d0 (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩), Subtype.property _, ?_⟩
    have h2 : ((yG (S.gr D y hy t a a' z) (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩) : D (S.vx b)) : F) = y b := by
      show y (S.ev (S.vx b) ((S.ev (S.vx b)).symm ⟨b, rfl⟩)).1 = y b
      rw [Equiv.apply_symm_apply]
    rw [hy1, hw, ← h2]
    rfl
  choose d hd1 hd2 using hd
  obtain ⟨t', ht'⟩ : ∃ t' : Fin k → F, ∀ e : Fin k,
      t' e = d (Sum.inl (e, true)) * t e * (d (Sum.inl (e, false)))⁻¹ := ⟨_, fun _ => rfl⟩
  have hE : ∀ e : Fin k, t' e * y' (Sum.inl (e, false)) * (t' e)⁻¹ * y' (Sum.inl (e, true)) = 1 := fun e => by
    have h1 : t e * y (Sum.inl (e, false)) * (t e)⁻¹ * y (Sum.inl (e, true)) = 1 := hx e
    rw [ht', hd2, hd2]
    calc _ = d (Sum.inl (e, true)) * (t e * y (Sum.inl (e, false)) * (t e)⁻¹ * y (Sum.inl (e, true))) *
          (d (Sum.inl (e, true)))⁻¹ := by group
      _ = 1 := by rw [h1, mul_one, mul_inv_cancel]
  refine ⟨y', hy', t', c, c', w, ⟨fun v => ⟨(hW.1 v).1, (hW.1 v).2.1, hg v, congrArg Cyc (funext fun j =>
    Subtype.ext ((hy1 _).trans (flagFamily_ev_symm_apply (S.gr D y' hy' t' c c' w) (fun v j => (w v j : F)) v j)))⟩, fun e => ?_,
    fun j => j.elim0⟩, fun b h1 h2 h3 => hC b h1 h2 fun e g => ?_, hE, hy1, fun b => ⟨d b, hd1 b, hd2 b⟩⟩
  · exact (congrArg Cyc (eq_inv_of_mul_eq_one_left (hE e))).trans (procyclic_inv₂ _)
  · have h4 : b (S.vx (Sum.inl (e, false))) (g * (d (Sum.inl (e, true)))⁻¹ * t' e) =
        b (S.vx (Sum.inl (e, true))) (g * (d (Sum.inl (e, true)))⁻¹) := h3 e _
    rw [ht', h2 _ _ _ (inv_mem (hd1 (Sum.inl (e, true)))),
      show g * (d (Sum.inl (e, true)))⁻¹ * (d (Sum.inl (e, true)) * t e * (d (Sum.inl (e, false)))⁻¹) =
        g * t e * (d (Sum.inl (e, false)))⁻¹ by group, h2 _ _ _ (inv_mem (hd1 (Sum.inl (e, false))))] at h4
    exact h4

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
