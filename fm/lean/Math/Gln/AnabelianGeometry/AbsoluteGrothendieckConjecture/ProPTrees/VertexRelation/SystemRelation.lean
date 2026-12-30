import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemJumps
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V]

theorem padicInt_units_inv_mul (w : ℤ_[p]ˣ) : ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem vertexRelation_on_systems (hLev : JumpRelationUnitCoeffsUnique p) (hLift : ModPHomLiftsToPadicInt p) (hCW : ProcyclicInterSubgroup) (hexistsReps : ExistsRepresentatives p)
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b) {k : ℕ}
    {c : Fin k → F} {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t) {W : Subgroup F} [W.Normal]
    (hWo : IsOpen (W : Set F)) (hprim : ∀ s y, IsLift W (c s) y → ∃ l, isLocallyConstantHomZMod p W l ∧ l y ≠ 0)
    {k' : ℕ} (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c) (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e)
    (hy : ∀ j, MaxCyc (y j) ∧ IsLift W (c (η (baseEdge y j)).1) (y j))
    (hTW : isProfiniteTreeModP p y V (o ∘ η) (t ∘ η)) (hNW : NoPartIsCoboundary p y (o ∘ η) (t ∘ η)) :
    ∃ U : Fin k' → ℤ_[p]ˣ,
      (∀ H, IsEquivariantVertexHomSystem p W H → ∑ j, (U j : ℤ_[p]) * systemJump p W c o t H (η (baseEdge y j)) = 0) ∧
      ∀ z : Fin k' → ℤ_[p], (∀ H, IsEquivariantVertexHomSystem p W H → ∑ j, z j * systemJump p W c o t H (η (baseEdge y j)) = 0) →
        ∀ j j', z j * U j' = z j' * U j := by
  classical
  haveI := w_compact hWo
  haveI := w_csmul W V
  obtain ⟨g', a', b', hS'⟩ := w_surf p hP hS hWo
  obtain ⟨R', r', ωs', xs', hR'⟩ := hexistsReps W k' y V (o ∘ η) (t ∘ η) hTW
  have hprimW : ∀ j, ∃ l ∈ locallyConstantHomsZMod p W, l (y j) ≠ 0 := fun j => by
    obtain ⟨l, hl, hly⟩ := hprim _ _ (hy j).2
    exact ⟨fun x => l x, ⟨hl.1, fun x y => hl.2 x x.2 y y.2⟩, hly⟩
  obtain ⟨ε', hrel, huniq⟩ := hLev W g' a' b' k' y V (o ∘ η) (t ∘ η) (w_proP p hP W) hS' hTW
    (fun j => (hy j).1) hNW hprimW R' r' ωs' xs' hR'
  have hwex : ∀ j, ∃ w : ℤ_[p]ˣ, ∀ (H' : Subgroup F) (l : F → ℤ_[p]),
      Cyc (canonicalEdgeGenerator W c (η (baseEdge y j))) ≤ H' → IsHom p H' l →
        l (y j) = w * l (canonicalEdgeGenerator W c (η (baseEdge y j))) := by
    intro j
    have hg4 := cyc_eq_cyc_canonicalEdgeGenerator hCW hWo y η hη j
    obtain ⟨t0, ht0⟩ := (hy j).2
    have hlift : IsLift W (c (η (baseEdge y j)).1) (canonicalEdgeGenerator W c (η (baseEdge y j))) := ⟨t0, hg4 ▸ ht0⟩
    obtain ⟨l, hl, hlγ⟩ := hprim _ _ hlift
    obtain ⟨l0, hl0, hl0r⟩ := hLift F g a b hP hS W (Subgroup.isClosed_of_isOpen W hWo) l hl
    have hγW := canonicalEdgeGenerator_mem (W := W) (c := c) (η (baseEdge y j))
    have hu : IsUnit (l0 (canonicalEdgeGenerator W c (η (baseEdge y j)))) :=
      isUnit_of_toZMod_ne_zero p _ (by rw [hl0r _ hγW]; exact hlγ)
    exact exists_unit_hom_eq_mul_of_cyc_eq p hl0 hg4 (Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hγW)
      (Subgroup.isClosed_of_isOpen W hWo)) hu
  choose w hw using hwex
  have hJ : ∀ H, IsEquivariantVertexHomSystem p W H → ∀ j, vertexFamilyJump y ωs' xs' (fun ω (x : W) => H (r' ω) x) j =
      w j * systemJump p W c o t H (η (baseEdge y j)) := fun H hH j =>
    jump_sys p hWo hT y η hη hTW hR' hH j (w j) (hw j)
  refine ⟨fun j => ε' j * w j, fun H hH => ?_, fun z hz j j' => ?_⟩
  · have e := hrel (fun ω (x : W) => H (r' ω) x) (fun ω => sys_fam p hH (r' ω))
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJ H hH j]
    push_cast
    ring
  · have hz' : ∀ h : Fin R' → W → ℤ_[p], (∀ ω, IsHom p (stabilizer W (r' ω)) (h ω)) →
        ∑ s, (z s * ((w s)⁻¹ : ℤ_[p]ˣ)) * vertexFamilyJump y ωs' xs' h s = 0 := by
      intro h hh
      obtain ⟨H, hH, hE⟩ := fam_sys p r' hR'.1 hR'.2.1 h hh
      have hb : ∀ f : Fin k' × Bool, h (ωs' f) ((xs' f)⁻¹ * y f.1 * xs' f) =
          H (r' (ωs' f)) (((xs' f)⁻¹ * y f.1 * xs' f : W) : F) := by
        intro f
        have hm := flag_conj_mem_stabilizer p hTW hR' f
        have hm2 : (((xs' f)⁻¹ * y f.1 * xs' f : W) : F) ∈ stabilizer F (((1 : W) : F) • r' (ωs' f)) := by
          rw [OneMemClass.coe_one, one_smul]
          exact hm
        have e := hE (ωs' f) 1 _ (((xs' f)⁻¹ * y f.1 * xs' f : W)).2 hm2
        rw [OneMemClass.coe_one, one_smul] at e
        rw [e]
        congr 1
        rw [inv_one, one_mul, mul_one]
      have hjump : ∀ s, vertexFamilyJump y ωs' xs' h s = vertexFamilyJump y ωs' xs' (fun ω (x : W) => H (r' ω) x) s := by
        intro s
        unfold vertexFamilyJump
        rw [hb (s, true), hb (s, false)]
      have e := hz H hH
      rw [← e]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hjump, hJ H hH s]
      have := padicInt_units_inv_mul p (w s)
      linear_combination (z s * systemJump p W c o t H (η (baseEdge y s))) * this
    have := huniq _ hz' j j'
    have e1 := padicInt_units_inv_mul p (w j)
    have e2 := padicInt_units_inv_mul p (w j')
    show z j * ((ε' j' * w j' : ℤ_[p]ˣ) : ℤ_[p]) = z j' * ((ε' j * w j : ℤ_[p]ˣ) : ℤ_[p])
    push_cast
    linear_combination ((w j : ℤ_[p]) * w j') * this - z j * ε' j' * w j' * e1 + z j' * ε' j * w j * e2
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
