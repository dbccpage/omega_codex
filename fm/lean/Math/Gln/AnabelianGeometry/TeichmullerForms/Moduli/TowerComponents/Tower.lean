import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer GenericCurve IntermediateField

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

namespace Components

theorem isAlgebraic_of_adjoin {F : Type} [Field F] [Algebra Qbar F] (X₀ : Subfield F)
    {X : IntermediateField Qbar F} (h : adjoin Qbar (X₀ : Set F) = X) [Algebra.IsAlgebraic X F] :
    Algebra.IsAlgebraic X₀ F := by
  have := Algebra.charZero_of_charZero Qbar F
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  let L := algebraicClosure X₀ F
  have le : X.toSubfield ≤ L.toSubfield := h ▸ adjoin_le_subfield _ _
    (Set.range_subset_iff.2 fun c =>
      ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map (algebraMap Qbar F).toRatAlgHom).tower_top (A := X₀))
    fun x hx => L.algebraMap_mem ⟨x, hx⟩
  let _ : Algebra X L := (Subfield.inclusion le).toAlgebra
  have : IsScalarTower X L F := .of_algebraMap_eq' rfl
  have := Algebra.IsAlgebraic.tower_top (K := X) L (A := F)
  exact .trans X₀ L F

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (𝒳 : GenericCurve g P)
include hg hP

theorem isGalois_of_induces (X₀ : Subfield 𝒳.F) [Algebra.IsAlgebraic X₀ 𝒳.F]
    (h : ∀ σ : 𝒳.K ≃+* 𝒳.K, (∀ f ∈ X₀, σ (𝒳.val f) = 𝒳.val f) → ∃ α, 𝒳.curve.Induces 𝒳.curve α σ) :
    IsGalois X₀ 𝒳.F := by
  have := Algebra.charZero_of_charZero Qbar 𝒳.F
  let _ : Algebra 𝒳.F 𝒳.K := 𝒳.val.toRingHom.toAlgebra
  obtain ⟨N, -⟩ := 𝒳.exists_subset_levelField ∅
  have : Algebra.IsAlgebraic 𝒳.F 𝒳.K := by
    have := 𝒳.isAlgebraic_moduliField N hg
    let _ : Algebra (𝒳.moduliField N) 𝒳.F := (inclusion (le_iSup 𝒳.moduliField N)).toRingHom.toAlgebra
    have : IsScalarTower (𝒳.moduliField N) 𝒳.F 𝒳.K := .of_algebraMap_eq' rfl
    exact .tower_top (K := 𝒳.moduliField N) _
  have : IsAlgClosure X₀ 𝒳.K := ⟨inferInstance, .trans X₀ 𝒳.F 𝒳.K⟩
  let j := IsScalarTower.toAlgHom X₀ 𝒳.F 𝒳.K
  have : Normal X₀ j.fieldRange := normal_iff_forall_map_le'.2 fun τ => by
    obtain ⟨α, hα⟩ := h τ.toRingEquiv fun f hf => τ.commutes ⟨f, hf⟩
    obtain ⟨σ, hσ⟩ := 𝒳.exists_restriction hg hP hα
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨σ f, (hσ f).symm⟩
  have : Normal X₀ 𝒳.F := (AlgEquiv.ofInjectiveField j).transfer_normal.2 this
  exact {}

theorem interior_nonempty (h𝒳 : 𝒳.HasPrymLevels p) : 𝒳.interior.Nonempty := by
  obtain ⟨N, -⟩ := h𝒳.index 0
  obtain ⟨-, C, -⟩ := 𝒳.exists_coordinates N hg hP
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel N (Classical.arbitrary _) hg
  have h0 : M.embed M.boundary ≠ 0 := (div_ne_zero_iff.1 (logForm_div_mem hg hP h𝒳 C hM hM).1).2
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := Qbar) (A := M.A)).map M.embed
  obtain ⟨w, hw⟩ := Point.exists_general (s.finite_toSet.insert (M.embed M.boundary))
  have le : M.embed.range ≤ w.subalgebra := by
    rw [← Algebra.map_top, ← hs]
    exact Algebra.adjoin_le fun a ha => (hw a (.inr ha)).1
  exact ⟨w.comap 𝒳.val, N, M, w, (w.eval _ le).comp M.embed.rangeRestrict, fun _ => .rfl,
    fun a => ⟨le ⟨a, rfl⟩, rfl⟩, (hw _ (.inl rfl)).2 h0⟩

end Components

theorem GenericCurve.exists_tower [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    (h : ∀ 𝒳 : GenericCurve g P, 𝒳.HasPrymLevels p) (hM : Rigidity.MochizukiProPIsomorphism p) (𝒳 : GenericCurve g P)
    (h𝒳 : 𝒳.HasBaseLevels p) :
    ∃ (T : Tower p 𝒳.F) (N : _), 𝒳.IsCompactLevel N T.X T.t ∧ T.interior = 𝒳.interior := by
  classical
  obtain ⟨N₀, proP⟩ := 𝒳.exists_proP_level hg hP
  obtain ⟨N, hN, A, hA, finiteClasses, S₁, hS₁, monodromy⟩ := h𝒳 N₀
  obtain ⟨S₂, hS₂, induces⟩ := 𝒳.exists_finset_induces N hg hP
  obtain ⟨S₃, hS₃, equivalent⟩ := 𝒳.exists_finset_equivalent hg hP hA
  obtain ⟨S₄, hS₄⟩ := A.fg
  let s := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ A.isLinearSystem.finite.toFinset
  have hs (U : Set 𝒳.F) : ↑s ⊆ U ↔ ↑S₁ ⊆ U ∧ ↑S₂ ⊆ U ∧ ↑S₃ ⊆ U ∧ ↑S₄ ⊆ U ∧ A.t ⊆ U := by simp [s]
  let X₀ := Subfield.closure (s : Set 𝒳.F)
  obtain ⟨h₁, h₂, h₃, h₄, subset₀⟩ := (hs X₀).1 Subfield.subset_closure
  have adjoin_eq : adjoin Qbar (X₀ : Set 𝒳.F) = A.X := le_antisymm
    (adjoin_le_iff.2 <| (Subfield.closure_le (t := A.X.toSubfield)).2 <|
      (hs _).2 ⟨hS₁, hS₂.trans hA.le, hS₃, adjoin_le_iff.1 hS₄.le, A.isLinearSystem.subset⟩)
    (hS₄.ge.trans (adjoin.mono _ _ _ h₄))
  have := A.isGalois
  have := Components.isAlgebraic_of_adjoin X₀ adjoin_eq
  have isGalois₀ := Components.isGalois_of_induces hg hP 𝒳 X₀ fun σ hσ =>
    (induces σ fun f hf => hσ f (h₂ hf)).imp fun _ => And.left
  refine ⟨{
    toPeriodMap := A, X₀, adjoin_eq, subset₀, isGalois₀, finiteClasses
    interior := 𝒳.interior
    fg₀ := ⟨s, rfl⟩
    map_θ₀ := monodromy X₀ h₁ isGalois₀
    proP := proP _ fun f hf => hA.le (𝒳.moduliField_antitone hN hf)
    interior_nonempty := Components.interior_nonempty hg hP 𝒳 (h 𝒳)
    isOpen _ := hA.isOpen hg hP
    free _ := hA.free hg hP
    ramified _ := hA.ramified hg hP (h 𝒳)
    cofinal S := ?_
    rigid z hz z' hz' hzz' := ?_ }, N, hA, rfl⟩
  · obtain ⟨N₁, hS⟩ := 𝒳.exists_subset_levelField (S ∪ S₄)
    obtain ⟨N', hN', B, hB⟩ := (h 𝒳).exists_periodMap (N₁ ⊓ N)
    have le : ↑(S ∪ S₄) ⊆ (B.X : Set 𝒳.F) := fun f hf =>
      hB.le (𝒳.moduliField_antitone (hN'.trans inf_le_left) (hS hf))
    rw [Finset.coe_union, Set.union_subset_iff] at le
    exact ⟨B, le.1, hA.stalk_eq hg hP hB (hN'.trans inf_le_right) (hS₄.ge.trans (adjoin_le_iff.2 le.2))⟩
  · obtain ⟨w, hw⟩ := exists_liesOver z hg
    obtain ⟨w', hw'⟩ := exists_liesOver z' hg
    obtain ⟨X, ⟨r⟩⟩ := (mem_interior_iff_specialization hg hw).1 hz
    obtain ⟨Y, ⟨r'⟩⟩ := (mem_interior_iff_specialization hg hw').1 hz'
    exact (hA.isomorphic_iff hg hP hw hw' r r').1 <|
      hM g P hg hP X Y (equivalent X₀ h₃ w w' z z' X Y hw hw' r r' hzz')

end MainClauses.AnabelianReciprocity.Forms.Moduli
