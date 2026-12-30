import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
open AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def incl {E E' : Cf p} (h : E ≤ E') : OE E →+* OE E' :=
  Subring.inclusion (inf_le_inf_right _ (fun _ hx => h hx))

theorem toQl_comp_incl {E E' : Cf p} (h : E ≤ E') : (ArtinGalois.Lift.toPadicAlgClosure E').comp (incl h) = ArtinGalois.Lift.toPadicAlgClosure E := RingHom.ext fun _ => rfl
theorem toOl_comp_incl {E E' : Cf p} (h : E ≤ E') : (ArtinGalois.Lift.toPadicIntegralClosure E').comp (incl h) = ArtinGalois.Lift.toPadicIntegralClosure E := RingHom.ext fun _ => rfl

theorem push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) (r : Rep n A) :
    LocalLiftingRing.push g (LocalLiftingRing.push f r) = LocalLiftingRing.push (g.comp f) r := by
  funext x; ext i j; rfl

theorem jacobson_integers_eq_maximalIdeal (E : Cf p) : Ring.jacobson (OE E) = IsLocalRing.maximalIdeal (OE E) := by
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem incl_jac {E E' : Cf p} (h : E ≤ E') : ∀ a ∈ Ring.jacobson (OE E), incl h a ∈ Ring.jacobson (OE E') := by
  intro a ha
  rw [jacobson_integers_eq_maximalIdeal, LocalLiftingRing.mem_lam] at ha ⊢
  exact ha

theorem map_inverseTranspose_comm {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) := by
  have e : ((Matrix.GeneralLinearGroup.map f X)⁻¹ : GL (Fin n) B) = Matrix.GeneralLinearGroup.map f X⁻¹ :=
    (map_inv _ X).symm
  ext i j
  show f ((X⁻¹).val j i) = ((Matrix.GeneralLinearGroup.map f X)⁻¹).val j i
  rw [e]; rfl

theorem map_th {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : ℤˣ) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th; split_ifs
  · rfl
  · exact map_inverseTranspose_comm f X

theorem isLift_push {δ s : Qb} {F : Fld} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : ∀ a ∈ Ring.jacobson A, f a ∈ Ring.jacobson B) {r : Rep n A} (hr : IsLift δ s F r) :
    IsLift δ s F (LocalLiftingRing.push f r) := by
  have hle : Ideal.map f (Ring.jacobson A) ≤ Ring.jacobson B := Ideal.map_le_iff_le_comap.2 hf
  refine ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩
  · simp only [LocalLiftingRing.push]; rw [hr.hom a ha b hb, map_mul, map_th]
  · obtain ⟨U, hU, hUg⟩ := hr.cont N
    refine ⟨U, hU, fun g hg hgH i j => ?_⟩
    have h1 := hUg g hg hgH i j
    have h2 : ((LocalLiftingRing.push f r g).val - 1) i j = f (((r g).val - 1) i j) := by
      simp [LocalLiftingRing.push, Matrix.sub_apply, Matrix.one_apply] <;> split_ifs <;> simp
    rw [h2]
    have h3 : f (((r g).val - 1) i j) ∈ Ideal.map f (Ring.jacobson A ^ N) := Ideal.mem_map_of_mem f h1
    rw [Ideal.map_pow] at h3
    exact Ideal.pow_right_mono hle N h3
  · have h1 := hr.red g hg i j
    have h2 : (LocalLiftingRing.push f r g).val i j - sg n B (chi s g) i j = f ((r g).val i j - sg n A (chi s g) i j) := by
      simp [LocalLiftingRing.push, sg, Matrix.diagonal_apply] <;> split_ifs <;> simp
    show _ ∈ _
    rw [h2]; exact hf _ h1

end ArtinGaloisProofs.B3pre2
