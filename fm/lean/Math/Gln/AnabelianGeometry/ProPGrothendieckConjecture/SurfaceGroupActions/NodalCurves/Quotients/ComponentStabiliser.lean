import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ) (v : X.V)

def componentStabilizer : Subgroup Γ where
  carrier := {γ | γ ∈ G ∧ A.V γ v = v}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨G.mul_mem ha hb, ?_⟩
    rw [map_mul]
    exact (congrArg (A.V a) hb').trans ha'
  one_mem' := ⟨G.one_mem, by rw [map_one]; rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨G.inv_mem ha, ?_⟩
    rw [map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.2 ha'.symm

theorem mem_componentStabilizer (γ : Γ) : γ ∈ componentStabilizer A G v ↔ γ ∈ G ∧ A.V γ v = v := Iff.rfl

theorem componentStabilizer_le : componentStabilizer A G v ≤ G := fun γ h => ((mem_componentStabilizer A G v γ).1 h).1

theorem exists_algEquiv_stabilizer_action (γ : componentStabilizer A G v) : ∃ T : (X.C v).F ≃ₐ[RatFunc k] (X.C v).F, ∀ f : X.Fn, A.F γ.1 f v = T (f v) :=
  quo_T A γ.1 ((mem_componentStabilizer A G v γ.1).1 γ.2).2

def stabilizerFieldAut (γ : componentStabilizer A G v) : (X.C v).F ≃ₐ[RatFunc k] (X.C v).F := (exists_algEquiv_stabilizer_action A G v γ).choose

theorem stabilizerFieldAut_spec (γ : componentStabilizer A G v) (f : X.Fn) : A.F γ.1 f v = stabilizerFieldAut A G v γ (f v) :=
  (exists_algEquiv_stabilizer_action A G v γ).choose_spec f

def stabilizerFieldAutHom : componentStabilizer A G v →* ((X.C v).F ≃ₐ[RatFunc k] (X.C v).F) :=
  MonoidHom.mk' (stabilizerFieldAut A G v) fun a b => by
    ext c
    have h := stabilizerFieldAut_spec A G v (a * b) (Function.update 0 v c)
    rw [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply, stabilizerFieldAut_spec A G v a, stabilizerFieldAut_spec A G v b] at h
    simpa [AlgEquiv.mul_apply] using h.symm

theorem stabilizerFieldAut_place_iff (γ : componentStabilizer A G v) (P Q : (X.C v).FunctionFieldPlace) :
    (∀ a, stabilizerFieldAut A G v γ a ∈ Q.1 ↔ a ∈ P.1) ↔ A.P γ.1 ⟨v, P⟩ = ⟨v, Q⟩ := by
  rw [quo_P A γ.1 ((mem_componentStabilizer A G v γ.1).1 γ.2).2 P Q]
  constructor
  · intro h f
    rw [stabilizerFieldAut_spec]
    exact h _
  · intro h a
    have := h (Function.update 0 v a)
    rw [stabilizerFieldAut_spec] at this
    simpa using this

theorem finite_nodes_on_component : {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}.Finite :=
  Set.Finite.preimage (f := Sigma.mk v) sigma_mk_injective.injOn (Set.finite_range X.nd)

theorem ncard_halfEdges_eq_ncard_nodes : {η | X.G.s η = v}.ncard = {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}.ncard := by
  have e1 : X.nd '' {η | (X.nd η).1 = v} = {z | z ∈ Set.range X.nd ∧ z.1 = v} := by
    ext z
    constructor
    · rintro ⟨η, h, rfl⟩
      exact ⟨⟨η, rfl⟩, h⟩
    · rintro ⟨⟨η, rfl⟩, h⟩
      exact ⟨η, h, rfl⟩
  have e2 : Sigma.mk v '' {P : (X.C v).FunctionFieldPlace | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd} = {z | z ∈ Set.range X.nd ∧ z.1 = v} := by
    ext ⟨w, P⟩
    constructor
    · rintro ⟨Q, hQ, h⟩
      cases h
      exact ⟨hQ, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨P, h, rfl⟩
  show {η : X.H | (X.nd η).1 = v}.ncard = _
  rw [← Set.ncard_image_of_injective {η | (X.nd η).1 = v} X.inj, e1, ← e2]
  exact Set.ncard_image_of_injective _ sigma_mk_injective

def autCarriesPlace (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) (δ : D) (P Q : M.FunctionFieldPlace) : Prop :=
  ∀ f, δ.1 f ∈ Q.1 ↔ f ∈ P.1

variable [CharZero k] [IsAlgClosed k]

theorem stabilizerFieldAutHom_injective : Function.Injective (stabilizerFieldAutHom A G v) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  have h1 : stabilizerFieldAut A G v γ = 1 := hγ
  have hfix : ∀ P : (X.C v).FunctionFieldPlace, A.P γ.1 ⟨v, P⟩ = ⟨v, P⟩ := fun P =>
    (stabilizerFieldAut_place_iff A G v γ P P).1 fun a => by rw [h1]; rfl
  have := infinite_places₂ (M := X.C v)
  obtain ⟨P, hP⟩ := (finite_nodes_on_component (X := X) v).infinite_compl.nonempty
  rcases A.fr γ.1 _ (hfix P) with h | h
  · exact Subtype.ext h
  · exact absurd h hP

def stabilizerAutImage : Subgroup ((X.C v).F ≃ₐ[RatFunc k] (X.C v).F) := (stabilizerFieldAutHom A G v).range

def stabilizerEquivAutImage : componentStabilizer A G v ≃* stabilizerAutImage A G v := MonoidHom.ofInjective (stabilizerFieldAutHom_injective A G v)

theorem autCarriesPlace_stabilizer_iff (γ : componentStabilizer A G v) (P Q : (X.C v).FunctionFieldPlace) :
    autCarriesPlace (X.C v) (stabilizerAutImage A G v) (stabilizerEquivAutImage A G v γ) P Q ↔ A.P γ.1 ⟨v, P⟩ = ⟨v, Q⟩ :=
  stabilizerFieldAut_place_iff A G v γ P Q

end
end ProPGrothendieck.NodalCurveReduction
