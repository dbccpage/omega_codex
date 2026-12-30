import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part04

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix ProPGrothendieck.SurfaceGroupOuterActions.B
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
theorem vl_toHomUnits_generators_eq (i) : vl (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) i = ρ (M.z i) := by cases i <;> rfl
variable {ρ} in
theorem derivation_relation_eq_zero_iff {D} (d : IsFamilyDerivation ρ D) : D M.x = 0 ↔ RelationDerivative (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) (D ∘ M.z) = 0 := by
  have := onePunctureFamilies_DX_holds _ n _ _ (M.z ∘ .inl) (M.z ∘ .inr) ρ D d.2
  rw [Sum.elim_comp_inl_inr] at this
  rw [OnePunctureMarking.x, M.lop.1]
  exact this ▸ (ρ.toHomUnits _).mul_left_eq_zero
end
theorem general_position_lifting_holds : LF := by
  intro p _ X σ n _ _ _ _ ρ f M ρ' D ⟨f', r, _⟩ sc d x
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have un : ∀ {E E'}, IsFamilyDerivation ρ E → IsFamilyDerivation ρ E' → (∀ i, E (M.z i) = E' (M.z i)) → E = E' := fun {E E'} a b c =>
    ((unipotent_rp_holds.2 p X σ n ρ f).2.2.2.2.1 (E ∘ X.z)).unique ⟨a, rfl⟩ ⟨b, funext fun i => by simpa using (c (M.e.symm i)).symm⟩
  obtain ⟨π, ι, h, q⟩ : ∃ (π : PS p (σ ⊕ X.I × n × n) →+* PS p σ) (ι : _ → _), (∀ a, π (ι a) = a) ∧ ∀ a I, π a I = a (I.mapDomain .inl) :=
    ⟨(MvPowerSeries.killCompl .inl).toRingHom, _, MvPowerSeries.killCompl_rename_app, fun a I => congrArg a (Finsupp.embDomain_eq_mapDomain _ I)⟩
  have e : ∀ y, ρ y = (ρ' y).map π := fun y => Matrix.ext fun k l => funext fun I => (r y k l I).trans (q _ I).symm
  have c : ∀ Z, (∀ i, Z * ρ (M.z i) = ρ (M.z i) * Z) → ∃ s, Z = scalar n s := fun Z z => sc Z fun y => sub_eq_zero.1 <|
    (congrFun (un (innerDerivation_De f Z) (innerDerivation_De f 0) fun i => by simp only [z i, sub_self, mul_zero, zero_mul]) y).trans (by simp)
  simp only [← vl_toHomUnits_generators_eq M ρ] at c
  have := NoZeroDivisors.to_isDomain (PS p σ)
  obtain ⟨s, ζ, s0, a, b⟩ := exists_lift_ker_Lr_smul c o π ι h (fun i => by rw [vl_toHomUnits_generators_eq M ρ, vl_toHomUnits_generators_eq M ρ', e]) _ ((derivation_relation_eq_zero_iff M d).1 x)
  obtain ⟨D', ⟨d', w⟩, -⟩ := (unipotent_rp_holds.2 p X _ n ρ' f').2.2.2.2.1 (ζ ∘ M.e.symm)
  obtain rfl : D' ∘ M.z = ζ := funext fun i => by simpa using congrFun w (M.e i)
  have m : IsFamilyDerivation ρ fun y => (D' y).map π := ⟨fun k l I => by simpa only [map_apply, q] using d'.1 k l _, fun u v => by
    simp only [d'.2, e, Matrix.map_mul, Matrix.map_add _ π.map_add]⟩
  refine ⟨s, D', s0, d', (derivation_relation_eq_zero_iff M d').2 a, fun y k l I => ?_⟩
  exact (congrArg (· y k l I) (un m (repDerivation_De_smul d s) b)).symm.trans (q _ I)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
