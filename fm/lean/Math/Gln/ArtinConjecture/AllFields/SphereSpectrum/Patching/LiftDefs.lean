import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SpectraAxioms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LinearDiagrams
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable (p : ℕ) {ι κ G J : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)]
  [CommRing κ] [CommGroup G] [Algebra (ZMod p) κ] [SmallCategory J] (β : ∀ i, B i →* A i) (γ : G →* κ) (ξ : (∀ i, A i) →+* κ)

def withZero {A B : Type} [CommRing A] [CommGroup B] (β : B →* A) : WithZero B →* A := (WithZero.lift' β).toMonoidHom

def piZero : (∀ i, WithZero (B i)) →* ∀ i, A i := MonoidHom.piMap fun i => withZero (β i)

def mon : Submonoid ((∀ i, WithZero (B i)) × G) := ((ξ.toMonoidHom.comp (piZero β)).comp (.fst _ _)).eqLocusM (γ.comp (.snd _ _))

def pullbackMonoidFst : mon β γ ξ →* ∀ i, WithZero (B i) := (MonoidHom.fst _ _).comp (mon β γ ξ).subtype

def pullbackMonoidSnd : mon β γ ξ →* G := (MonoidHom.snd _ _).comp (mon β γ ξ).subtype

def pullbackMonoidToRings : mon β γ ξ →* ∀ i, A i := (piZero β).comp (pullbackMonoidFst β γ ξ)

def monAt (i : ι) : mon β γ ξ →* WithZero (B i) := (Pi.evalMonoidHom _ i).comp (pullbackMonoidFst β γ ξ)

theorem map_pullbackMonoidToRings (s) : ξ (pullbackMonoidToRings β γ ξ s) = γ (pullbackMonoidSnd β γ ξ s) := s.2

theorem LinearComplexDiagram.action_complex_eq_smul {R B : Type} [CommRing R] [Algebra (ZMod p) R] [Monoid B] (X : LinearComplexDiagram R J) (β : B →* R) (j : J × SingleObj B) (b : B) (x : X.obj j.1) :
    act (X.cx p β) j b x = β b • x := congrArg (β b • ·) (X.map_id j.1 x)

theorem LinearComplexDiagram.scalar (X : LinearComplexDiagram κ J) : Scalar γ (X.cx p γ) := fun c h j x => by
  simp only [X.action_complex_eq_smul p γ, ← smul_assoc, Finsupp.sum, ← Finset.sum_smul] at h ⊢
  rw [h, zero_smul]

section
variable (M : ∀ i, DGModule (A i))

theorem pat.exists_semi {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {φ : (∀ i, A i) →+* R} (q : ℤ → (∀ i, M i) →ₛₗ[φ] V) :
    ∃ g : Patched (.id _) M →ₛₗ[φ] V, ∀ n (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → g (mk _ M n x) = q n x := by
  let _ : Module (∀ i, A i) V := .compHom _ φ
  obtain ⟨g, h⟩ := exists_lift (ξ := .id _) (M := M) (V := V) fun n => ⟨(q n).toAddHom, (q n).map_smulₛₗ⟩
  exact ⟨⟨g.toAddHom, g.map_smul⟩, h⟩

def pat.ofPi : Patched (.id _) M →ₛₗ[ξ] Patched ξ M := (exists_semi M (mk ξ M)).choose

def pat.ev (i : ι) : (∀ i, M i) →ₛₗ[Pi.evalRingHom A i] M i := ⟨⟨(· i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def pat.proj (i : ι) : Patched (.id _) M →ₛₗ[Pi.evalRingHom A i] M i := (exists_semi M fun _ => ev M i).choose

variable {M} {n : ℤ} {x : ∀ i, M i}

theorem pat.ofPi_mk (m : ∀ i, x i ∈ DifferentialGrading.X n) : ofPi ξ M (mk _ M n x) = mk ξ M n x := (exists_semi M (mk ξ M)).choose_spec n x m

theorem pat.proj_mk (i : ι) (m : ∀ i, x i ∈ DifferentialGrading.X n) : proj M i (mk _ M n x) = x i := (exists_semi M fun _ => ev M i).choose_spec n x m
end

abbrev productLiftComplex (X : ∀ i, LinearComplexDiagram (A i) J) : Cx p (J × SingleObj (mon β γ ξ)) := (LinearComplexDiagram.pat (.id _) X).cx p (pullbackMonoidToRings β γ ξ)

abbrev patchedComplex (X : ∀ i, LinearComplexDiagram (A i) J) : Cx p (J × SingleObj G) := (LinearComplexDiagram.pat ξ X).cx p γ

def Patchable : Prop := ∀ (J : Type) [SmallCategory J] (X : ∀ i, LinearComplexDiagram (A i) J), (∀ i j, Module.Projective (A i) ((X i).obj j)) →
  ∀ N, Scalar γ N → Univ (sc J (pullbackMonoidSnd β γ ξ)) (productLiftComplex p β γ ξ X) (patchedComplex p γ ξ X) N fun j => pat.ofPi ξ fun i => (X i).obj j.1

variable {p β} [StableData p]

def IsLiftPatch {X : ∀ i, LinearComplexDiagram (A i) J} (a : ∀ i, Lift ((X i).cx p (β i))) (b : Lift (patchedComplex p γ ξ X)) : Prop :=
  ∃ (a₀ : ∀ i, Lift ((X i).cx p (withZero (β i)))) (c : Lift (productLiftComplex p β γ ξ X)), (∀ i, Sph (sc J WithZero.coeMonoidHom) (a i) (a₀ i) 0 fun _ x => x) ∧
    (∀ i, Sph (sc J (monAt β γ ξ i)) c (a₀ i) 0 fun j => pat.proj (fun i => (X i).obj j.1) i) ∧
    Sph (sc J (pullbackMonoidSnd β γ ξ)) c b 0 fun j => pat.ofPi ξ fun i => (X i).obj j.1

def mono (D P : Type) [CommGroup D] [CommRing P] : D × Pˣ →* MonoidAlgebra P D where
  toFun b := .single b.1 b.2
  map_one' := rfl
  map_mul' _ _ := (MonoidAlgebra.single_mul_single _ _ _ _).symm

end ArtinAllFields.SphereSpectrum.Pat
