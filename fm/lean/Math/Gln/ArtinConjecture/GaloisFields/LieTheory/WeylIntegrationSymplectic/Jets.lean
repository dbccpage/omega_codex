import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.TraceDerivative
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

instance grpBorel (n : ℕ) : BorelSpace (grp n False) := ⟨rfl⟩
instance grpCompact (n : ℕ) : CompactSpace (grp n False) := ArtinGaloisProofs.A6Grp.cpt n False

lemma oneParameterSubgroup_zero₃ {X : OddComplexMatrix n} (hX : IsLie X) : eg hX 0 = 1 := by
  apply Subtype.ext; apply Subtype.ext; rw [oneParameterSubgroup_val, ex_zero]; rfl

lemma bdd_of_cont {F : grp n False → ℂ} (hF : Continuous F) : ∃ C, ∀ g, ‖F g‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact ⟨C, fun g => hC _ ⟨g, rfl⟩⟩

lemma integrable_of_cont (μ : Measure (grp n False)) [IsProbabilityMeasure μ] {F : grp n False → ℂ}
    (hF : Continuous F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := bdd_of_cont hF
  exact Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

section analytic
variable (μ : Measure (grp n False)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem int_deriv {X : OddComplexMatrix n} (hX : IsLie X) {F F' : grp n False → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ g, HasDerivAt (fun t => F (eg hX t * g)) (F' g) 0) : ∫ g, F' g ∂μ = 0 := by
  obtain ⟨C, hC⟩ := bdd_of_cont hF'
  have hdt : ∀ g (t : ℝ), HasDerivAt (fun s => F (eg hX s * g)) (F' (eg hX t * g)) t := by
    intro g t
    have h := hd (eg hX t * g)
    have e : (fun u : ℝ => F (eg hX u * (eg hX t * g))) = fun u => F (eg hX (u + t) * g) := by
      funext u; rw [eg_add_eq_mul, mul_assoc]
    rw [e] at h
    have h2 := HasDerivAt.comp_sub_const (f := fun u => F (eg hX (u + t) * g)) t t (by rw [sub_self]; exact h)
    simp only [sub_add_cancel] at h2
    exact h2
  have hcF : ∀ t : ℝ, Continuous fun g => F (eg hX t * g) := fun t => hF.comp (continuous_const_mul _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun t g => F (eg hX t * g)) (F' := fun t g => F' (eg hX t * g)) (bound := fun _ => C)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
    (integrable_of_cont μ (hcF 0))
    (hF'.comp (continuous_const_mul _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g t _ => hC _)
    (integrable_const C)
    (Filter.Eventually.of_forall fun g t _ => hdt g t)
  have hconst : (fun t : ℝ => ∫ g, F (eg hX t * g) ∂μ) = fun _ => ∫ g, F g ∂μ :=
    funext fun t => integral_mul_left_eq_self (fun g => F g) (eg hX t)
  have h2 := key.2
  rw [hconst] at h2
  have := h2.unique (hasDerivAt_const _ _)
  simpa [oneParameterSubgroup_zero₃] using this

end analytic

structure Jet {X : OddComplexMatrix n} (hX : IsLie X) (F F1 F2 : grp n False → ℂ) : Prop where
  c0 : Continuous F
  c1 : Continuous F1
  c2 : Continuous F2
  d1 : ∀ g, HasDerivAt (fun t => F (eg hX t * g)) (F1 g) 0
  d2 : ∀ g, HasDerivAt (fun t => F1 (eg hX t * g)) (F2 g) 0

namespace Jet
variable {X : OddComplexMatrix n} {hX : IsLie X}

lemma const (c : ℂ) : Jet hX (fun _ => c) 0 0 :=
  ⟨continuous_const, continuous_const, continuous_const, fun g => by simpa using hasDerivAt_const (0 : ℝ) c,
    fun g => by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩

lemma add {F F1 F2 G G1 G2 : grp n False → ℂ} (hF : Jet hX F F1 F2) (hG : Jet hX G G1 G2) :
    Jet hX (F + G) (F1 + G1) (F2 + G2) :=
  ⟨hF.c0.add hG.c0, hF.c1.add hG.c1, hF.c2.add hG.c2, fun g => (hF.d1 g).add (hG.d1 g),
    fun g => (hF.d2 g).add (hG.d2 g)⟩

lemma smul {F F1 F2 : grp n False → ℂ} (c : ℂ) (hF : Jet hX F F1 F2) : Jet hX (c • F) (c • F1) (c • F2) :=
  ⟨hF.c0.const_smul c, hF.c1.const_smul c, hF.c2.const_smul c, fun g => (hF.d1 g).const_mul c,
    fun g => (hF.d2 g).const_mul c⟩

lemma mul {F F1 F2 G G1 G2 : grp n False → ℂ} (hF : Jet hX F F1 F2) (hG : Jet hX G G1 G2) :
    Jet hX (F * G) (F1 * G + F * G1) (F2 * G + F1 * G1 + (F1 * G1 + F * G2)) := by
  refine ⟨hF.c0.mul hG.c0, (hF.c1.mul hG.c0).add (hF.c0.mul hG.c1),
    ((hF.c2.mul hG.c0).add (hF.c1.mul hG.c1)).add ((hF.c1.mul hG.c1).add (hF.c0.mul hG.c2)), fun g => ?_, fun g => ?_⟩
  · have := (hF.d1 g).mul (hG.d1 g)
    simp only [oneParameterSubgroup_zero₃, one_mul] at this
    exact this
  · have := ((hF.d2 g).mul (hG.d1 g)).add ((hF.d1 g).mul (hG.d2 g))
    simp only [oneParameterSubgroup_zero₃, one_mul] at this
    exact this

lemma conj {F F1 F2 : grp n False → ℂ} (hF : Jet hX F F1 F2) :
    Jet hX (fun g => star (F g)) (fun g => star (F1 g)) (fun g => star (F2 g)) :=
  ⟨hF.c0.star, hF.c1.star, hF.c2.star, fun g => (hF.d1 g).star, fun g => (hF.d2 g).star⟩

lemma int2 (μ : Measure (grp n False)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {F F1 F2 : grp n False → ℂ} (hF : Jet hX F F1 F2) : ∫ g, F2 g ∂μ = 0 :=
  int_deriv μ hX hF.c1 hF.c2 hF.d2

end Jet

end ArtinGaloisProofs.SymplecticWeylMoments
