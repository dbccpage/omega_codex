import Gln.ArtinConjecture.GaloisFields.Families.Approximation.EtaleSections
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.ConvergentSequences
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.SequenceOfPoints
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.UnobstructedTransport
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_73r
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem choose_ev {α : ℕ → Type} (hne : ∀ n, Nonempty (α n)) (Q : ∀ n, α n → Prop) {F : Filter ℕ}
    (h : ∀ᶠ n in F, ∃ a, Q n a) : ∃ f : ∀ n, α n, ∀ᶠ n in F, Q n (f n) := by
  refine ⟨fun n => if hn : ∃ a, Q n a then hn.choose else Classical.choice (hne n), h.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec

theorem exists_heckeAlgebra_hom_extension {K : Type} [Field K] (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* K) :
    ∃ f : AbstractLevelHeckeAlgebra D c n →+* K, f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := by
  let E : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →+* K := MvPolynomial.eval₂Hom g fun _ => 1
  have hE : heckeRelationIdeal D c n ≤ RingHom.ker E := by
    rw [Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    simp [E, RingHom.mem_ker]
  refine ⟨Ideal.Quotient.lift (heckeRelationIdeal D c n) E fun a ha => RingHom.mem_ker.1 (hE ha), ?_⟩
  ext s
  change Ideal.Quotient.lift (heckeRelationIdeal D c n) E (fun a ha => RingHom.mem_ker.1 (hE ha)) (Ideal.Quotient.mk _ (MvPolynomial.C s)) = g s
  exact (Ideal.Quotient.lift_mk (heckeRelationIdeal D c n) E _).trans (by simp [E])

def sgT (n : ℕ) (u : AbstractLevelHeckeAlgebra D c n) : bT D c := (Pi.single n u : ∀ m, AbstractLevelHeckeAlgebra D c m)
def sgS (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : bS D c := (Pi.single n s : ∀ m, LevelWeightDiamondAlgebra D c m)

theorem sgT_mul (n : ℕ) (u v : AbstractLevelHeckeAlgebra D c n) : sgT n (u * v) = sgT n u * sgT n v := Pi.single_mul n u v
theorem sgT_add (n : ℕ) (u v : AbstractLevelHeckeAlgebra D c n) : sgT n (u + v) = sgT n u + sgT n v := Pi.single_add n u v
theorem sgT_zero (n : ℕ) : sgT (D := D) (c := c) n 0 = 0 := Pi.single_zero n

theorem levelwiseAlgebraMap_sgS (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : levelwiseAlgebraMap D c (sgS n s) = sgT n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) := by
  funext m
  change algebraMap (LevelWeightDiamondAlgebra D c m) (AbstractLevelHeckeAlgebra D c m) ((Pi.single n s : ∀ m, LevelWeightDiamondAlgebra D c m) m) =
    (Pi.single n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) : ∀ m, AbstractLevelHeckeAlgebra D c m) m
  by_cases hm : m = n
  · subst hm; simp
  · simp [Pi.single_eq_of_ne hm]

theorem mul_sgT_one (n : ℕ) (t : bT D c) : t * sgT n 1 = sgT n (t n) := by
  funext m
  change t m * (Pi.single n (1 : AbstractLevelHeckeAlgebra D c n) : ∀ m, AbstractLevelHeckeAlgebra D c m) m = (Pi.single n (t n) : ∀ m, AbstractLevelHeckeAlgebra D c m) m
  by_cases hm : m = n
  · subst hm; simp
  · simp [Pi.single_eq_of_ne hm]

theorem sgS_apply_self (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : sgS n s n = s := Pi.single_eq_same n s
theorem prT_sgT (n : ℕ) (u : AbstractLevelHeckeAlgebra D c n) : prT D c n (sgT n u) = u := Pi.single_eq_same n u

theorem point_of {K : Type} [Field K] (z : bT D c →+* K) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* K)
    (hz : ∀ x : bS D c, z (levelwiseAlgebraMap D c x) = g (x n)) :
    ∃ f : AbstractLevelHeckeAlgebra D c n →+* K, z = f.comp (prT D c n) ∧ f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := by
  have h1 : z (sgT n 1) = 1 := by
    rw [← map_one (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)), ← levelwiseAlgebraMap_sgS, hz, sgS_apply_self, map_one]
  let f : AbstractLevelHeckeAlgebra D c n →+* K :=
    { toFun := fun u => z (sgT n u)
      map_one' := h1
      map_mul' := fun u v => by simp only [sgT_mul, map_mul]
      map_zero' := by simp only [sgT_zero, map_zero]
      map_add' := fun u v => by simp only [sgT_add, map_add] }
  refine ⟨f, ?_, ?_⟩
  · ext t
    show z t = z (sgT n (t n))
    rw [← mul_sgT_one, map_mul, h1, mul_one]
  · ext s
    show z (sgT n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) = g s
    rw [← levelwiseAlgebraMap_sgS, hz, sgS_apply_self]

theorem inE_iff_vanishingIdeal {H : Type} (C : Cx D c H) {L : Type} [Field L] (z : bT D c →+* L) :
    C.InE z ↔ ∀ a ∈ PrimeSpectrum.vanishingIdeal C.EisensteinPointSet, z a = 0 := by
  unfold Cx.InE
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  exact ⟨fun h a ha => RingHom.mem_ker.1 (h ha), fun h a ha => RingHom.mem_ker.2 (h a ha)⟩

end ArtinGaloisProofs.f7_73r
