import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.TrivialOnInertia
set_option autoImplicit false
open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.TrivialOnInertia₂
variable {p : ℕ} [Fact p.Prime]

def TwistedConjugateConst {A : Type} [CommRing A] (δ : Qb) (X : GL (Fin p) A) (ρ : (ℕ → G) → GL (Fin p) A) (c : G) : GL (Fin p) A :=
  X * ρ (fun _ => c) * th (ultralimitQuadraticCharacter δ fun _ => c) X⁻¹
def RelativeDifferenceMatrix {A : Type} [CommRing A] (δ : Qb) (X : GL (Fin p) A) (ρ ρ' : (ℕ → G) → GL (Fin p) A) (c : G) :
    Matrix (Fin p) (Fin p) A :=
  ((ρ' fun _ => c).val - (TwistedConjugateConst δ X ρ c).val) * (TwistedConjugateConst δ X ρ c)⁻¹.val
def zOf {E : Cf p} {A : Type} [CommRing A] [Algebra E A] (η : A) (w : Matrix (Fin p) (Fin p) A) :
    Matrix (Fin p) (Fin p) E :=
  fun a b => if h : ∃ e : E, w a b = η * algebraMap E A e then h.choose else 0
def zDef (E : Cf p) {A : Type} [CommRing A] [Algebra E A] (F : Fld) (δ : Qb) (η : A) (X : GL (Fin p) A)
    (ρ ρ' : (ℕ → G) → GL (Fin p) A) : G → Matrix (Fin p) (Fin p) E :=
  fun c => if c ∈ Gal F then zOf η (RelativeDifferenceMatrix δ X ρ ρ' c) else 0

theorem eta_res {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] (hJ : Jet E A) (η : A)
    (hη : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) (w : A) (hw : w ∈ Ideal.span {η}) :
    ∃ e : E, w = η * algebraMap E A e := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  obtain ⟨e, he⟩ := hJ.res y
  refine ⟨e, ?_⟩
  have h := hη _ he
  rw [mul_sub] at h
  rw [mul_comm]
  exact sub_eq_zero.1 h

theorem zOf_spec {E : Cf p} {A : Type} [CommRing A] [Algebra E A] (η : A) (w : Matrix (Fin p) (Fin p) A)
    (hw : ∀ a b, ∃ e : E, w a b = η * algebraMap E A e) :
    (zOf (E := E) η w).map (fun x => η * algebraMap E A x) = w := by
  ext a b
  simp only [Matrix.map_apply, zOf]
  rw [dif_pos (hw a b)]
  exact (hw a b).choose_spec.symm

theorem etaPart_spec_of_modEta {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] (hJ : Jet E A) (F : Fld)
    (δ : Qb) (η : A) (hη : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) (X : GL (Fin p) A)
    (ρ ρ' : (ℕ → G) → GL (Fin p) A) (hM : ArtinGaloisProofs.RigidityModEta.ModEta F δ η X ρ ρ') :
    ArtinGaloisProofs.RigidityModEta.IsSocleCocycle F δ η X ρ ρ' (zDef E F δ η X ρ ρ') := by
  intro c hc
  have hcU : (fun _ : ℕ => c) ∈ EventuallyGaloisSequences F := Filter.Eventually.of_forall fun _ => hc
  have hW : ∀ a b, ∃ e : E, RelativeDifferenceMatrix δ X ρ ρ' c a b = η * algebraMap E A e := by
    intro a b
    apply eta_res hJ η hη
    simp only [RelativeDifferenceMatrix, Matrix.mul_apply]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
    simpa [TwistedConjugateConst] using hM _ hcU a k
  have hz : (zDef E F δ η X ρ ρ' c).map (fun x => η * algebraMap E A x) = RelativeDifferenceMatrix δ X ρ ρ' c := by
    simp only [zDef, if_pos hc]
    exact zOf_spec η _ hW
  show _ = (1 + _) * (TwistedConjugateConst δ X ρ c).val
  rw [hz, RelativeDifferenceMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
    add_sub_cancel]

theorem seqChi_const_mul_of_fixes (δ : Qb) (g u : G) (hu : u δ = δ) : ultralimitQuadraticCharacter δ (fun _ => g * u) = ultralimitQuadraticCharacter δ (fun _ => g) := by
  simp only [ultralimitQuadraticCharacter, AlgEquiv.mul_apply, hu]

theorem zDef_unr {E : Cf p} {A : Type} [CommRing A] [Algebra E A] (F : Fld) (δ : Qb) (η : A) (X : GL (Fin p) A)
    (ρ ρ' : (ℕ → G) → GL (Fin p) A) (g u : G) (hg : g ∈ Gal F) (hu : u ∈ Gal F)
    (h1 : ρ (fun _ => g * u) = ρ (fun _ => g)) (h2 : ρ' (fun _ => g * u) = ρ' (fun _ => g)) (hδ : u δ = δ) :
    zDef E F δ η X ρ ρ' (g * u) = zDef E F δ η X ρ ρ' g := by
  have hM : TwistedConjugateConst δ X ρ (g * u) = TwistedConjugateConst δ X ρ g := by
    simp only [TwistedConjugateConst, h1, seqChi_const_mul_of_fixes δ g u hδ]
  have hW : RelativeDifferenceMatrix δ X ρ ρ' (g * u) = RelativeDifferenceMatrix δ X ρ ρ' g := by
    simp only [RelativeDifferenceMatrix, hM, h2]
  simp only [zDef, if_pos (mul_mem hg hu), if_pos hg, hW]
