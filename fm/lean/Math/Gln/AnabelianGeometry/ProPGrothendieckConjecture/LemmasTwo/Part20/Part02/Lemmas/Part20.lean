import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
variable {p : ℕ} [Fact p.Prime]
theorem exists_padic_coordinates_open_subgroup (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) : ∃ (n : ℕ) (x : Fin n → O.toSubgroup) (L : Fin n → O.toSubgroup →* Multiplicative ℤ_[p]), (∀ i, Continuous (L i) ∧ ∀ k, (L i (x k)).toAdd = if i = k then 1 else 0) ∧
    ∀ f : O.toSubgroup →* Multiplicative ℤ_[p], Continuous f → ∀ q, (f q).toAdd = ∑ i, (L i q).toAdd * (f (x i)).toAdd := by
  obtain ⟨h, x, χ, u⟩ := SO.U.u_as universalStatement_holds Y O.toSubgroup O.isOpen
  have ub := VirtuallySolubleAction.ub_of_uv SO.U.proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨L, l1, -, l3, -⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p O.toSubgroup h _ _ ub.2.2.1 u.2.1
  rw [Sum.elim_comp_inl_inr] at l1 l3
  let e := finSumFinEquiv (m := h) (n := h)
  exact ⟨h + h, x ∘ e.symm, L ∘ e.symm, fun i => ⟨(l1 _).1, fun k => by simp [(l1 _).2]⟩, fun f c q => (l3 f c q).trans (Equiv.sum_comp e.symm fun i => (L i q).toAdd * (f (x i)).toAdd).symm⟩
theorem exists_rep_on_characters_open_subgroup (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (α : E →* MulAut Y.Q) (c : Continuous fun z : E × Y.Q => α z.1 z.2) :
    ∃ (E₁ : OpenSubgroup E) (n : ℕ) (ρ : E₁ →* GL (Fin n) ℤ_[p]), Continuous ρ ∧ ∀ s : E₁, ρ s = 1 → ∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s.1)} O.toSubgroup, ∀ y, (c y).1 = α s.1 y := by
  obtain ⟨n, x, L, l1, l3⟩ := exists_padic_coordinates_open_subgroup Y O
  let E₁ : Subgroup E :=
    { carrier := {s | ∀ y, α s y ∈ O ↔ y ∈ O}
      one_mem' := fun y => by simp
      mul_mem' := fun {a b} u v y => by rw [map_mul, MulAut.mul_apply, u, v]
      inv_mem' := fun {a} u y => by rw [← u, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] }
  have o : IsOpen (E₁ : Set E) := by
    have k : ∀ᶠ s in 𝓝 (1 : E), ∀ y ∈ (O : Set Y.Q), α s y ∈ O := O.isClosed.isCompact.eventually_forall_of_forall_eventually fun y m =>
      (c.tendsto (1, y)).eventually (O.isOpen.mem_nhds (by simpa using m))
    have k' := (continuous_inv.tendsto' (1 : E) 1 inv_one).eventually k
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (k.and k') fun s h y => ⟨fun m => ?_, h.1 y⟩)
    simpa [← MulAut.mul_apply, ← map_mul] using h.2 _ m
  let a : E₁ → O.toSubgroup →* O.toSubgroup := fun s => .mk' (fun y => ⟨α s.1 y, (s.2 y).2 y.2⟩) fun u v => Subtype.ext (map_mul (α s.1) u.1 v.1)
  have ca : ∀ s, Continuous (a s) := fun s => (c.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have cs : ∀ y, Continuous fun s => a s y := fun y => (c.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  let N : E₁ → Matrix (Fin n) (Fin n) ℤ_[p] := fun s => .of fun i j => (L i (a s (x j))).toAdd
  have cN : Continuous N := continuous_matrix fun i j => continuous_toAdd.comp ((l1 i).1.comp (cs _))
  have a1 : ∀ y, a 1 y = y := fun y => Subtype.ext (show α (1 : E) y.1 = y.1 by simp)
  have am : ∀ s t y, a (s * t) y = a s (a t y) := fun s t y => Subtype.ext (show α (s.1 * t.1) y.1 = α s.1 (α t.1 y.1) by rw [map_mul]; rfl)
  let ρ : E₁ →* GL (Fin n) ℤ_[p] := MonoidHom.toHomUnits
    { toFun := N
      map_one' := Matrix.ext fun i j => by
        change (L i (a 1 (x j))).toAdd = _
        rw [a1, (l1 i).2, Matrix.one_apply]
      map_mul' := fun s t => Matrix.ext fun i j => by
        change (L i (a (s * t) (x j))).toAdd = _
        rw [am, Matrix.mul_apply]
        exact (l3 ((L i).comp (a s)) ((l1 i).1.comp (ca s)) (a t (x j))).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) }
  refine ⟨⟨E₁, o⟩, n, ρ, Units.continuous_iff.2 ⟨cN, (cN.comp continuous_inv).congr fun s => congrArg Units.val (map_inv ρ s)⟩, fun s h => ⟨a s, ⟨⟨_, rfl, fun _ => rfl⟩, fun l cl y => ?_⟩, fun _ => rfl⟩⟩
  have e : ∀ i k, (L k (a s (x i))).toAdd = if k = i then 1 else 0 := fun i k => (congrFun (congrFun (congrArg Units.val h : N s = 1) k) i).trans (Matrix.one_apply ..)
  refine toAdd.injective ((l3 (l.comp (a s)) (cl.comp (ca s)) y).trans ((Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans (l3 l cl y).symm))
  exact (l3 l cl (a s (x i))).trans (by simp [e])
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
