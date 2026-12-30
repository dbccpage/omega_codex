import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.SubgroupCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalData

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Nodal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups GraphFlag)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)

variable {E F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem map_cyc [CompactSpace F] [T2Space E] {f : F →* E} (hf : Continuous f) (y : F) :
    (Cyc y).map f = Cyc (f y) := by
  rw [Cyc, Cyc, ← MonoidHom.map_zpowers]
  exact SetLike.ext' (hf.isClosedMap.closure_image_eq_of_continuous hf _).symm

def decomposition (y : E) : Subgroup E := Subgroup.normalizer (Cyc y : Set E)

theorem decomposition_inv (y : E) : decomposition y⁻¹ = decomposition y := by
  simp only [decomposition, Cyc, Subgroup.zpowers_inv]

theorem decomposition_conj [CompactSpace E] [T2Space E] (t y : E) :
    decomposition (t * y * t⁻¹) = conjugate t (decomposition y) := by
  have h : (Cyc y).map (MulAut.conj t).toMonoidHom = Cyc (t * y * t⁻¹) :=
    map_cyc (IsTopologicalGroup.continuous_conj t) y
  rw [decomposition, ← h, ← Subgroup.map_equiv_normalizer_eq]
  ext z
  rw [Subgroup.mem_map_equiv, mem_conjugate]
  rfl

theorem isClosed_normalizer {H : Subgroup E} (hH : IsClosed (H : Set E)) :
    IsClosed (Subgroup.normalizer (H : Set E) : Set E) := by
  have h : (Subgroup.normalizer (H : Set E) : Set E) =
      ⋂ z ∈ H, {e | e * z * e⁻¹ ∈ H} ∩ {e | e⁻¹ * z * e ∈ H} := by
    ext e
    rw [Set.mem_iInter₂]
    exact ⟨fun h z hz => ⟨(Subgroup.mem_normalizer_iff.1 h z).1 hz,
      (Subgroup.mem_normalizer_iff''.1 h z).1 hz⟩, fun h => Subgroup.mem_normalizer_iff.2 fun z =>
        ⟨fun hz => (h z hz).1, fun hz => by simpa [mul_assoc] using (h _ hz).2⟩⟩
  exact h ▸ isClosed_biInter fun z _ =>
    (hH.preimage (by fun_prop)).inter (hH.preimage (by fun_prop))

theorem le_decomposition {C Δ : Subgroup E} [hΔ : Δ.Normal] {y : E} (h : C ⊓ Δ = Cyc y) :
    C ≤ decomposition y := fun c hc => Subgroup.mem_normalizer_iff.2 fun z => by
  rw [← h, Subgroup.mem_inf, Subgroup.mem_inf, mul_mem_cancel_right (inv_mem hc),
    mul_mem_cancel_left hc, hΔ.mem_comm_iff, inv_mul_cancel_left]

variable {k n : ℕ}

theorem decomposition_inf [T2Space E] [TotallyDisconnectedSpace E] {Δ : Subgroup E} [CompactSpace Δ]
    {𝒢 : CuspidalGraphOfGroups Δ k n} {x : Fin n → Δ} (hS : HasHyperbolicVertexGroups 𝒢 x) (hP : PresAll 𝒢) (b : GraphFlag k n) {y : Δ}
    (hy : IsConj (𝒢.y b) y) : decomposition (y : E) ⊓ Δ = Cyc (y : E) := by
  have hR : AbsoluteGrothendieck.NodalCurveGraphOfGroups.IsRigidProfiniteGraph 𝒢 := by
    obtain rfl | hn := n.eq_zero_or_pos
    · exact (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.graphOfProfiniteGroups_rigid_holds 3 (AbsoluteGrothendieck.NodalCurveGraphOfGroups.cusp_groups_holds 3) AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Con AbsoluteGrothendieck.NodalCurveGraphOfGroups.graphOfGroups_covering_holds
        (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Cpl 3) (by decide) _ _ _ 𝒢 x rfl (b.elim (·.1.pos) (·.elim0)) hS hP).1
    · exact (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinite_graph_rigidity_holds 3 (AbsoluteGrothendieck.NodalCurveGraphOfGroups.cusp_groups_holds 3) AbsoluteGrothendieck.NodalCurveGraphOfGroups.nodalCurveGraphOfGroups_Con AbsoluteGrothendieck.NodalCurveGraphOfGroups.graphOfGroups_covering_holds
        (AbsoluteGrothendieck.NodalCurveGraphOfGroups.nodalCurveGraphOfGroups_Cpl 3) (by decide) _ _ _ 𝒢 x hn hS hP).1
  have hmap : (Cyc y).map Δ.subtype = Cyc (y : E) := map_cyc continuous_subtype_val y
  refine le_antisymm ?_ (le_inf Subgroup.le_normalizer (hmap ▸ Subgroup.map_subtype_le _))
  rintro e ⟨he, heΔ⟩
  obtain ⟨d, rfl⟩ : ∃ d : Δ, (d : E) = e := ⟨⟨e, heΔ⟩, rfl⟩
  have hd : d⁻¹ * y * d ∈ Cyc y := (Subgroup.mem_map_iff_mem Δ.subtype_injective).1 <|
    hmap.ge ((Subgroup.mem_normalizer_iff''.1 he _).1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _))
  obtain ⟨t, rfl⟩ := isConj_iff.1 hy
  have h := AbsoluteGrothendieck.NodalCurveGraphOfGroups.st_norm hS hR b (f := t⁻¹ * d * t)
    (by simpa [mul_assoc] using AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t⁻¹ hd)
  exact hmap.le ⟨d, by simpa [mul_assoc] using AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t h, rfl⟩

omit [IsTopologicalGroup F]
variable {𝒢 : CuspidalGraphOfGroups F k n} {q g : ℕ} [Fact q.Prime]

theorem genus_le (hc : 𝒢.Conn q) (hg : 𝒢.Cnt g) (v) : 𝒢.gv v ≤ g := by
  have h : Function.Injective fun a : Fin (𝒢.r + 1) → ZMod q =>
      (fun e => a (𝒢.vo e) - a (𝒢.vt e), a 0) := fun a b h => funext fun w => by
    obtain ⟨h, h₀⟩ := Prod.mk.inj h
    linear_combination h₀ + hc (fun w _ => a w - b w) (fun _ => .const _) (fun _ _ _ _ => rfl)
      (fun e _ => by linear_combination congrFun h e) w 0 1 1
  have : 𝒢.r + 1 ≤ k + 1 := (Nat.pow_le_pow_iff_right (Fact.out : q.Prime).one_lt).1
    (by simpa [pow_succ] using Fintype.card_le_of_injective _ h)
  have := Finset.single_le_sum (f := 𝒢.gv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  unfold CuspidalGraphOfGroups.Cnt at hg
  omega

theorem connected (hc : 𝒢.Conn q) (φ : Fin (𝒢.r + 1) → F → Prop) (h : ∀ v, IsLocallyConstant (φ v))
    (hD : ∀ v x, ∀ d ∈ 𝒢.D v, (φ v (x * d) ↔ φ v x))
    (ht : ∀ e x, φ (𝒢.vo e) (x * 𝒢.t e) ↔ φ (𝒢.vt e) x) (v w x y) (hx : φ v x) : φ w y := by
  classical
  by_contra hy
  simpa [hx, hy] using hc (fun v x => if φ v x then 1 else 0)
    (fun v => (h v).comp fun p => if p then 1 else 0) (fun v x d hd => if_congr (hD v x d hd) rfl rfl)
    (fun e x => if_congr (ht e x) rfl rfl) v w x y

omit [TopologicalSpace F] in
theorem sum_euler (hg : 𝒢.Cnt g) : ∑ v, (2 * 𝒢.gv v + 𝒢.nv v - 2 : ℤ) = 2 * g + n - 2 := by
  have h : ∑ v, 𝒢.nv v = k * 2 + n := by
    simpa using Fintype.card_congr ((Equiv.sigmaCongrRight 𝒢.ev).trans (Equiv.sigmaFiberEquiv 𝒢.vx))
  unfold CuspidalGraphOfGroups.Cnt at hg
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, Fin.sum_const, nsmul_eq_mul]
  omega

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Nodal
