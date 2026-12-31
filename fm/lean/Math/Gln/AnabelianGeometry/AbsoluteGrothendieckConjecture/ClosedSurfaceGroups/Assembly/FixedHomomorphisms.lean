import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.Reachability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem isHom_top_map_mul₂ {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (x y : F) : l (x * y) = l x + l y :=
  hl.2 x trivial y trivial

theorem isHom_top_map_inv₂ {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (x : F) : l x⁻¹ = - l x :=
  padicHom_map_inv p hl trivial

theorem cyc_le_of_boundary {D : Subgroup F} (hD : IsClosed (D : Set F)) {n : ℕ} {y : Fin n → D} {c : F}
    (h : Bdry D y c) : Cyc c ≤ D := by
  obtain ⟨e, v, hv, h⟩ := h
  rw [h]
  exact Subgroup.topologicalClosure_minimal _
    (by rw [Subgroup.zpowers_le]; exact D.mul_mem (D.mul_mem hv (y e).2) (D.inv_mem hv)) hD

theorem exists_cyc_conj_hom_eq_sub {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (φ : MulAut F) (hφ : Continuous φ) (D : Subgroup F)
    {n : ℕ} (y : Fin n → D) (z a f : F) (hb : Bdry D y (a⁻¹ * z * a)) (h0 : ∀ d ∈ D, l d = 0)
    (hf : ∀ d ∈ D, f * φ d * f⁻¹ ∈ D)
    (hy : ∀ e, ∃ s ∈ D, Cyc (f * φ (y e) * f⁻¹) = Cyc (s * y e * s⁻¹)) :
    ∃ w, Cyc (φ z) = Cyc (w * z * w⁻¹) ∧ l w = l (φ a) - l f - l a := by
  obtain ⟨e, v, hv, hc⟩ := hb
  obtain ⟨s, hs, hys⟩ := hy e
  refine ⟨φ a * φ v * f⁻¹ * s * v⁻¹ * a⁻¹, ?_, ?_⟩
  · have h1 := cyc_conj_eq_cyc_conj a hc
    rw [show a * (a⁻¹ * z * a) * a⁻¹ = z by group] at h1
    have h2 := cyc_map_eq_cyc_map (φ : F →* F) hφ h1
    simp only [MonoidHom.coe_coe, map_mul, map_inv] at h2
    have h3 := cyc_conj_eq_cyc_conj (φ a * φ v * f⁻¹) hys
    have h4 := cyc_conj_eq_cyc_conj (φ a * φ v * f⁻¹ * s * v⁻¹ * a⁻¹) h1
    rw [h2, h4]
    convert h3 using 2 <;> group
  · have h5 := h0 _ (hf v hv)
    simp only [isHom_top_map_mul₂ p hl, isHom_top_map_inv₂ p hl, h0 s hs, h0 v hv] at h5 ⊢
    linear_combination h5

theorem hom_apply_aut_eq_of_keeps_cells {g k r : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {z : Fin k → F} {D : Fin r → Subgroup F} {o t : Fin k → Fin r} {u u' : Fin k → F}
    {gv nv : Fin r → ℕ} {α β : ∀ v, Fin (gv v) → D v} {y : ∀ v, Fin (nv v) → D v}
    (hG : GraphOf p (Fin.elim0 : Fin 0 → F) z D o t u u' gv nv α β y) (v0 : Fin r)
    (hz : ∀ s, MaxCyc (z s)) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (h0 : ∀ v, ∀ d ∈ D v, l d = 0)
    (φ : MulAut F) (hφ : Continuous φ) (f : Fin r → F) (hf : ∀ v, ∀ d ∈ D v, f v * φ d * (f v)⁻¹ ∈ D v)
    (hy : ∀ v e, ∃ s ∈ D v, Cyc (f v * φ (y v e) * (f v)⁻¹) = Cyc (s * y v e * s⁻¹)) :
    ∀ τ, l (φ τ) = l τ := by
  have hlc : Continuous l := by
    have := hl.1
    rwa [Subgroup.coe_top, continuousOn_univ] at this
  let K : Subgroup F :=
    { carrier := {τ | l (φ τ) = l τ}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        show l (φ (x * y)) = l (x * y)
        rw [map_mul, isHom_top_map_mul₂ p hl, isHom_top_map_mul₂ p hl, hx, hy]
      inv_mem' := fun {x} hx => by
        show l (φ x⁻¹) = l x⁻¹
        rw [map_inv, isHom_top_map_inv₂ p hl, isHom_top_map_inv₂ p hl, hx] }
  let B : Fin r × F → ℤ_[p] := fun q => l q.2 + l (f q.1) - l (φ q.2)
  have key : ∀ q q', Relation.EqvGen (AbsoluteGrothendieck.SenWeightsSurfaceGroups.Nbr D o t u u') q q' → B q = B q' := by
    intro q q' h
    induction h with
    | rel q q' h =>
      rcases h with ⟨h1, h2⟩ | ⟨s, γ, rfl, rfl⟩
      · obtain ⟨v, γ⟩ := q
        obtain ⟨v', γ'⟩ := q'
        have h1' : v = v' := h1
        subst h1'
        have h3 := h0 v _ h2
        have h4 := h0 v _ (hf v _ h2)
        simp only [map_mul, map_inv, isHom_top_map_mul₂ p hl, isHom_top_map_inv₂ p hl] at h3 h4
        simp only [B]
        linear_combination h4 - h3
      · obtain ⟨w, hw, lw⟩ := exists_cyc_conj_hom_eq_sub p hl φ hφ _ _ (z s) (u s) _ (hG.2.2.1 s).1 (h0 _) (hf _) (hy _)
        obtain ⟨w', hw', lw'⟩ := exists_cyc_conj_hom_eq_sub p hl φ hφ _ _ (z s) (u' s) _ (hG.2.2.1 s).2 (h0 _) (hf _) (hy _)
        have h3 := cyc_conj_eq_cyc_conj w'⁻¹ (hw.symm.trans hw')
        rw [show w'⁻¹ * (w' * z s * w'⁻¹) * w'⁻¹⁻¹ = z s by group,
          show w'⁻¹ * (w * z s * w⁻¹) * w'⁻¹⁻¹ = (w'⁻¹ * w) * z s * (w'⁻¹ * w)⁻¹ by group] at h3
        have h4 := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.1 F g a b hP hS (z s) _ (hz s) h3.le
        have h5 := conj_mem_cyc_conj_of_mem₂ (u s)⁻¹ h4
        rw [inv_inv] at h5
        have h6 := h0 _ _ (cyc_le_of_boundary (hG.1 _).1 (hG.2.2.1 s).1 h5)
        simp only [isHom_top_map_mul₂ p hl, isHom_top_map_inv₂ p hl] at h6
        simp only [B, map_mul, isHom_top_map_mul₂ p hl]
        linear_combination lw - lw' - h6
    | refl q => rfl
    | symm q q' _ ih => exact ih.symm
    | trans q q' q'' _ _ ih1 ih2 => exact ih1.trans ih2
  have hK := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.tree_vertices_reachable p F 0 k r _ z D o t u u' gv nv α β y hP hG ⊤ K (v0, 1) isOpen_univ
    (isClosed_eq (hlc.comp hφ) hlc) (fun τ _ hE => by
      have := key _ _ hE
      simp only [B, map_mul, isHom_top_map_mul₂ p hl] at this
      show l (φ τ) = l τ
      linear_combination this)
  exact fun τ => hK (Subgroup.mem_top τ)
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.Top
