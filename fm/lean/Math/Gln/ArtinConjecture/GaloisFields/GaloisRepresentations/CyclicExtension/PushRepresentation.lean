import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.SquareRoots
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.ExtensionToCompletion
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_2
open ArtinGalois.ReciprocityTheoremAssembly

def push {G n R S : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (r : G →* Matrix n n R) : G →* Matrix n n S := f.mapMatrix.toMonoidHom.comp r

@[simp] theorem push_apply {G n R S : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (r : G →* Matrix n n R) (g : G) : push f r g = (r g).map f := rfl

def cj {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] (x : (Matrix n n R)ˣ)
    (r : G →* Matrix n n R) : G →* Matrix n n R where
  toFun g := x.val * r g * x⁻¹.val
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

theorem spans_push {G n R S : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (r : G →* Matrix n n R) (hr : Spans r) : Spans (push f r) := by
  have key : ∀ x : Matrix n n R, x.map f ∈ Submodule.span S (Set.range (push f r)) := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range r) := hr ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add x z _ _ hx hz => simpa [Matrix.map_add] using add_mem hx hz
    | smul a x _ hx =>
      have : (a • x).map f = f a • x.map f := by ext i j; simp
      rw [this]; exact Submodule.smul_mem _ _ hx
  refine eq_top_iff.2 fun y _ => ?_
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have h := Submodule.smul_mem _ (y i j) (key (Matrix.single i j 1))
  simpa [Matrix.map_single, Matrix.smul_single] using h

theorem nonunit_conj {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [IsLocalRing R] (A B M : Matrix n n R)
    (h : ∀ i j, M i j ∈ nonunits R) (i j : n) : (A * M * B) i j ∈ nonunits R := by
  have h' : ∀ i j, M i j ∈ maximalIdeal R := h
  show _ ∈ maximalIdeal R
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => Ideal.mul_mem_right _ _ (sum_mem fun l _ => Ideal.mul_mem_left _ _ (h' _ _))

theorem trace_eq {G n A B : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] [CommRing B]
    (ρ : Det G n A) (r : G →* Matrix n n B) (f : A →+* B) (h : Det.of r = ρ.map f) (g : G) :
    (r g).trace = f (ρ.trace g) := by
  have e := congrArg (fun d : Det G n B => (d.poly g).coeff 1) h
  simp only [Det.of_poly, Det.map_poly, coeff_charpolyRev_eq_neg_trace, Polynomial.coeff_map] at e
  rw [Det.trace, map_neg, ← e, neg_neg]

theorem cnl_quotient (hB : HatBasic) (hF : HatFinite) {A : Type} [CommRing A] (hA : IsCompleteNoetherianLocal₆ A) (I : Ideal A) (hI : I ≠ ⊤) :
    IsCompleteNoetherianLocal₆ (A ⧸ I) := by
  obtain ⟨hN, hl, hc⟩ := hA
  have hn : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hlq : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hfin : Module.Finite A (A ⧸ I) := inferInstance
  exact ⟨inferInstance, hlq, ArtinGaloisProofs.FrameExistenceUniqueness.complete_of_finite (S := A) hB hF⟩

end ArtinGaloisProofs.r14_2
