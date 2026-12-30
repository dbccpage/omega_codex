import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.Points
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
open Function Polynomial

open AnabelianReciprocityLaw.Layers.Places

variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] {V W : ValuationSubring Ω} {z : Option k}

theorem LiesOver.liesOver_iff (h : LiesOver V z) :
    LiesOver W z ↔ W.comap (algebraMap (RatFunc k) Ω) = V.comap (algebraMap (RatFunc k) Ω) := by
  refine ⟨(·.comap_eq h), fun e => ⟨fun c => ?_, ?_⟩⟩
  · have := h.constants c
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω] at this ⊢
    exact e.ge this
  · have : coordinate Ω z = algebraMap (RatFunc k) Ω (coordinate _ z) := by
      cases z <;> simp only [coordinate, map_inv₀, ← IsScalarTower.algebraMap_apply]
    rw [this, ← valuation_comap_lt_one_iff, e, valuation_comap_lt_one_iff, ← this]
    exact h.vanishes

open IntermediateField in
theorem LiesOver.inertiaAt_eq_decomposition [CharZero k] [Algebra.IsAlgebraic (RatFunc k) Ω] (h : LiesOver V z) :
    inertiaAt k V = {γ : Ω ≃ₐ[RatFunc k] Ω | ∀ x, x ∈ V ↔ γ x ∈ V} := by
  let _ := ((algebraMap k[X] Ω).comp C).toAlgebra
  have : IsScalarTower k k[X] Ω := .of_algebraMap_eq' rfl
  have poly (p : k[X]) : algebraMap k[X] Ω p ∈ k⟮algebraMap k[X] Ω X⟯ := algebra_adjoin_le_adjoin _ _ <| by
    simpa only [aeval_algebraMap_apply, aeval_X_left_apply] using
      aeval_mem_adjoin_singleton (p := p) k (algebraMap k[X] Ω X)
  have algebraic := ProPGrothendieck.isAlgebraic_intermediateField_of_algebraMap_mem (A := RatFunc k) k⟮algebraMap k[X] Ω X⟯ fun f => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective k[X] f
    simpa only [map_div₀, ← IsScalarTower.algebraMap_apply] using div_mem (poly p) (poly q)
  exact Set.ext fun γ => (ProPGrothendieck.mem_iff_map_mem_iff_valuation_sub_lt_one V γ.toRingEquiv (fun c : k => apply_algebraMap γ (C c))
    (ProPGrothendieck.rational_residue_of_isAlgebraic k Ω _ algebraic ⟨V, h.constants, h.ne_top⟩)).symm

variable (k Ω) in
theorem exists_places [Algebra.IsAlgebraic (RatFunc k) Ω] :
    ∃ P : Option k → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (RatFunc k), Bijective P ∧
      ∀ z (V : ValuationSubring Ω), LiesOver V z ↔ V.comap (algebraMap (RatFunc k) Ω) = (P z).1 := by
  choose V hV using exists_liesOver (k := k) (Ω := Ω)
  have const (c : k) : algebraMap (RatFunc k) Ω (algebraMap k _ c) = algebraMap k[X] Ω (C c) :=
    (IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω (C c)).symm
  refine ⟨fun z => ⟨(V z).comap (algebraMap _ Ω), fun c => ?_, fun h => (hV z).ne_top
    (ProPGrothendieck.valuationSubring_eq_top_of_isAlgebraic (A := RatFunc k) _ fun f => h.ge (ValuationSubring.mem_top f))⟩,
    ⟨fun z w h => (hV z).unique ((hV w).liesOver_iff.2 (congrArg Subtype.val h)), fun P => ?_⟩,
    fun z _ => (hV z).liesOver_iff⟩
  · rw [ValuationSubring.mem_comap, const]
    exact (hV z).constants c
  obtain ⟨W, hW⟩ := exists_comap_eq (algebraMap (RatFunc k) Ω) P.1
  obtain ⟨z, hz⟩ := exists_point (V := W) (fun h => P.2.2 (by rw [← hW, h]; rfl))
    fun c : k => by rw [← const]; exact hW.ge (P.2.1 c)
  exact ⟨z, Subtype.ext (((hV z).comap_eq hz).trans hW)⟩

instance riemannLine : RiemannLine := by
  refine ⟨fun k Ω G _ _ _ _ _ _ _ _ _ _ _ _ _ s p μ hp hμ hker => ?_⟩
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  obtain ⟨P, hP, lies⟩ := exists_places k Ω
  have cusp (z) : P z ∈ Set.range (P ∘ p) ↔ z ∈ Set.range p := by rw [Set.range_comp, hP.1.mem_set_image]
  obtain ⟨a, b, c, h, hI⟩ := AnabelianReciprocityLaw.Layers.Riemann.exists_presentation (k := k) (g := 0) inferInstance
    ⟨Algebra.id _, inferInstance, inferInstance, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.w63_G0 k (RatFunc k)).2 ⟨.X, RatFunc.adjoin_X⟩⟩
    (hP.1.comp hp) μ.toMonoidHom μ.continuous hμ fun N hN => by
    rw [hker, hP.2.forall]
    simp only [cusp, AbsoluteGrothendieck.CurveSurfaceGroup.Ine, ← lies]
    exact ⟨fun h z V γ hz hγ =>
      h (inertiaAt_subset_inertiaOff hz hγ.1 (hγ.1.inertiaAt_eq_decomposition.ge hγ.2)),
      fun h => inertiaOff_le hN fun z hz V hV γ hγ => h z V γ hz ⟨hV, hV.inertiaAt_eq_decomposition.le hγ⟩⟩
  rw [Subsingleton.elim a ![], Subsingleton.elim b ![]] at h
  exact ⟨c, h, fun i V hV => (hI i _).1 ⟨V, (lies _ V).1 hV, congrArg _ hV.inertiaAt_eq_decomposition⟩⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
