import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.locBdJ
open DworkFamily.St (Fld Qb)

section phi
variable {K K'' : Fld} [Algebra K K'']

def phi (E : IntermediateField K K'') : Fld :=
  Subfield.toIntermediateField (E.toSubfield.map (K''.val : K'' →+* Qb)) fun q => by
    rw [eq_ratCast (algebraMap ℚ Qb) q]
    exact SubfieldClass.ratCast_mem _ q

theorem mem_phi (E : IntermediateField K K'') (x : Qb) : x ∈ phi E ↔ ∃ y : K'', y ∈ E ∧ (y : Qb) = x := by
  show x ∈ E.toSubfield.map (K''.val : K'' →+* Qb) ↔ _
  rw [Subfield.mem_map]
  rfl

theorem phi_le (E : IntermediateField K K'') : phi E ≤ K'' := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (mem_phi E x).1 hx
  exact y.2

theorem phi_mono {E E' : IntermediateField K K''} (h : E ≤ E') : phi E ≤ phi E' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_phi E x).1 hx
  exact (mem_phi E' _).2 ⟨y, h hy, rfl⟩

variable (hal : ∀ x : K, ((algebraMap K K'' x : K'') : Qb) = (x : Qb))
include hal

theorem le_phi (E : IntermediateField K K'') : K ≤ phi E := by
  intro x hx
  exact (mem_phi E x).2 ⟨algebraMap K K'' ⟨x, hx⟩, E.algebraMap_mem _, hal _⟩

theorem phi_bot : phi (⊥ : IntermediateField K K'') = K := by
  refine le_antisymm (fun x hx => ?_) (le_phi hal ⊥)
  obtain ⟨y, hy, rfl⟩ := (mem_phi _ x).1 hx
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.1 hy
  rw [hal]
  exact z.2

omit hal in
theorem phi_top : phi (⊤ : IntermediateField K K'') = K'' :=
  le_antisymm (phi_le _) fun x hx => (mem_phi _ x).2 ⟨⟨x, hx⟩, IntermediateField.mem_top, rfl⟩
end phi

section equiv
variable {K K'' : Fld} [Algebra K K'']

def eqv (E : IntermediateField K K'') : E ≃+* phi E where
  toFun y := ⟨((y : K'') : Qb), (mem_phi E _).2 ⟨y, y.2, rfl⟩⟩
  invFun x := ⟨⟨x, phi_le E x.2⟩, by
    obtain ⟨y, hy, hyx⟩ := (mem_phi E x).1 x.2
    have : y = ⟨x, phi_le E x.2⟩ := Subtype.ext hyx
    exact this ▸ hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def extendScalarsEquivSubfield {E E' : IntermediateField K K''} (h : E ≤ E') : IntermediateField.extendScalars h ≃+* phi E' where
  toFun y := ⟨((y : K'') : Qb), (mem_phi E' _).2 ⟨y, (IntermediateField.mem_extendScalars h).1 y.2, rfl⟩⟩
  invFun x := ⟨⟨x, phi_le E' x.2⟩, by
    obtain ⟨y, hy, hyx⟩ := (mem_phi E' x).1 x.2
    have : y = ⟨x, phi_le E' x.2⟩ := Subtype.ext hyx
    exact (IntermediateField.mem_extendScalars h).2 (this ▸ hy)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem step_phi {E E' : IntermediateField K K''} (h : E ≤ E') (hg : IsGalois E (IntermediateField.extendScalars h))
    (hp : (Module.finrank E (IntermediateField.extendScalars h)).Prime) :
    letI := ArtinGalois.alg (phi_mono h); IsGalois (phi E) (phi E') ∧ (Module.finrank (phi E) (phi E')).Prime := by
  letI := ArtinGalois.alg (phi_mono h)
  have hc : (algebraMap (phi E) (phi E')).comp (eqv E : E →+* phi E) =
      (extendScalarsEquivSubfield h : IntermediateField.extendScalars h →+* phi E').comp (algebraMap E (IntermediateField.extendScalars h)) := by
    ext y; rfl
  refine ⟨IsGalois.of_equiv_equiv hc, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (eqv E) (extendScalarsEquivSubfield h) hc]
  exact hp
end equiv

theorem nf_of_le {A B : Fld} (h : A ≤ B) [NumberField B] : NumberField A := by
  haveI : FiniteDimensional ℚ B := inferInstance
  haveI : FiniteDimensional ℚ A :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
  exact NumberField.mk

theorem chain {K K'' : Fld} (hK : K ≤ K'') (P : Fld → Prop) (htop : P K'')
    (hstep : ∀ F F' : Fld, K ≤ F → ∀ h : F ≤ F', F' ≤ K'' →
      (letI := ArtinGalois.alg h; IsGalois F F' ∧ (Module.finrank F F').Prime) → P F' → P F)
    (ht : letI := ArtinGalois.alg hK; SolubleTowers.IsTower K K'') : P K := by
  letI := ArtinGalois.alg hK
  have hal : ∀ x : K, ((algebraMap K K'' x : K'') : Qb) = (x : Qb) := fun _ => rfl
  unfold SolubleTowers.IsTower at ht
  suffices key : ∀ T, Relation.ReflTransGen (fun E E' : IntermediateField K K'' => ∃ h : E ≤ E',
      IsGalois E (IntermediateField.extendScalars h) ∧ (Module.finrank E (IntermediateField.extendScalars h)).Prime)
      T ⊤ → P (phi T) by
    have := key ⊥ ht
    rwa [phi_bot hal] at this
  intro T hT
  induction hT using Relation.ReflTransGen.head_induction_on with
  | refl => rw [phi_top]; exact htop
  | head hst _ ih =>
    obtain ⟨h, hg, hp⟩ := hst
    exact hstep _ _ (le_phi hal _) (phi_mono h) (phi_le _) (step_phi h hg hp) ih

end ArtinGaloisProofs.locBdJ
