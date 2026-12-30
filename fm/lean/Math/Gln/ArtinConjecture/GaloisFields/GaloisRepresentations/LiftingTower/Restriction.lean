import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.PushForward
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.Projectors

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.DeformationLinkStatements

noncomputable section
namespace ArtinGaloisProofs.LiftingTowerInduction
open ArtinGaloisProofs.LiftingIteration (jac_map jac_comap)
open ArtinGaloisProofs.LiftOfSeedRepresentation (mem_gal_adjoin_iff_fixes r_mul)

section ring
variable {n : ℕ} {A : Type} [CommRing A]

theorem finite_ideal {p : ℕ} (h : IsCompleteNoetherianLocal₅ p A) (J : Ideal A) (hJ : Ring.jacobson A * J = ⊥) : Finite J := by
  have := h.noeth
  have := h.fin
  have ht : Module.IsTorsionBySet A J (Ring.jacobson A : Set A) := by
    intro x a
    apply Subtype.ext
    have := Ideal.mul_mem_mul a.2 x.2
    rw [hJ] at this
    simpa using this
  letI : Module (A ⧸ Ring.jacobson A) J := ht.module
  have : IsScalarTower A (A ⧸ Ring.jacobson A) J := ht.isScalarTower
  have : Module.Finite A J := inferInstance
  have : Module.Finite (A ⧸ Ring.jacobson A) J := Module.Finite.of_restrictScalars_finite A _ _
  exact Module.finite_of_finite (A ⧸ Ring.jacobson A)

theorem sq_bot (J : Ideal A) (hJ : Ring.jacobson A * J = ⊥) (hle : J ≤ Ring.jacobson A) : J * J = ⊥ :=
  le_bot_iff.1 ((Ideal.mul_mono_left hle).trans hJ.le)

theorem mat_mul_zero (I J : Ideal A) (h : I * J = ⊥) (X Y : Matrix (Fin n) (Fin n) A)
    (hX : ∀ i j, X i j ∈ I) (hY : ∀ i j, Y i j ∈ J) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := Ideal.mul_mem_mul (hX i k) (hY k j)
  rw [h] at this
  simpa using this

theorem sub_mem_of_mp {I : Ideal A} {Z : GL (Fin n) A}
    (h : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) Z = 1) (i j : Fin n) : (Z.val - 1) i j ∈ I := by
  have h' := congrArg (fun W : GL (Fin n) (A ⧸ I) => W.val i j) h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rw [Matrix.sub_apply, map_sub, sub_eq_zero]
  simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)] using h'

theorem finite_red (J : Ideal A) [Finite J] :
    {Z : GL (Fin n) A | Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Z = 1}.Finite := by
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun Z : {Z : GL (Fin n) A | Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Z = 1} =>
      fun i j => (⟨(Z.1.val - 1) i j, sub_mem_of_mp Z.2 i j⟩ : J)) ?_)
  intro Z W e
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  have := congrArg Subtype.val (congrFun (congrFun e i) j)
  simpa using this

end ring

theorem chi_one {δ : Qb} {F : Fld} {g : G} (hg : g ∈ Gal (kF δ F)) : chi δ g = 1 :=
  if_pos (mem_gal_adjoin_iff_fixes.1 hg).2

theorem locHom_push {p n : ℕ} [Fact p.Prime] {E : Cf p} {D : CompleteNoetherianLocalAlgebra E} {B : Type} [CommRing B] {δ : Qb} {F : Fld}
    {P : Ideal Zb} {σ : Rep n D.R} (h : IsHom (loc (kF δ F) P) σ) (hc : LocalLiftingRing.Cont (loc (kF δ F) P) (Ring.jacobson D.R) σ)
    (f : D.R →+* B) (hf : Function.Surjective f) : LocHom δ (loc (kF δ F) P) (push f σ) := by
  refine ⟨fun a ha b hb => ?_, fun N => ?_⟩
  · rw [chi_one (Subgroup.mem_inf.1 ha).2]
    simp only [th, if_pos rfl, push, h a ha b hb, map_mul]
    rfl
  · obtain ⟨U, hU, h'⟩ := hc N
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    have h1 := Ideal.mem_map_of_mem f (h' g hg hg' i j)
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono (jac_map f hf) N h1
    simpa [push, Matrix.one_apply, apply_ite f] using h2

section restrict
variable {p n : ℕ} {A : Type} [CommRing A] {δ s : Qb} {F F' : Fld}

theorem gal_le (h : F ≤ F') : Gal F' ≤ Gal F := fun _ hg => ArtinGaloisProofs.LiftingIteration.gal_anti h hg

theorem adjoinField_le_adjoinField (h : F ≤ F') : kF δ F ≤ kF δ F' := sup_le_sup_right h _

theorem lift_res {r : Rep n A} (h : ArtinGalois.Lift.IsLift δ s F r) (hF : F ≤ F') : ArtinGalois.Lift.IsLift δ s F' r where
  hom := fun a ha b hb => h.hom a (gal_le hF ha) b (gal_le hF hb)
  cont := fun N => by
    obtain ⟨U, hU, h'⟩ := h.cont N
    exact ⟨U, hU, fun g hg hg' => h' g hg (gal_le hF hg')⟩
  red := fun g hg => h.red g (gal_le hF hg)

theorem std_res {D : Type} [CommRing D] {F₀ : Fld} {V : Finset (Ideal Zb)} {ρl : Ideal Zb → Rep n D}
    {f : D →+* A} {r : Rep n A} (h : ArtinGalois.Lift.Std δ F₀ F V ρl f r) (hF : F ≤ F') :
    ArtinGalois.Lift.Std δ F₀ F' V ρl f r := fun P hP g hg => by
  obtain ⟨X, hX⟩ := h P hP g hg
  exact ⟨X, fun x hx => hX x ⟨hx.1, gal_le (adjoinField_le_adjoinField hF) hx.2⟩⟩

end restrict

end ArtinGaloisProofs.LiftingTowerInduction
