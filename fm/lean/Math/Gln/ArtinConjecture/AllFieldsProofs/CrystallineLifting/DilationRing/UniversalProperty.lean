import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.StepRingGenerators
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.IntegralExtensions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open IsLocalRing
namespace ArtinAllFieldsProofs.LiftingRingDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem local_alg {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) : IsLocalHom f.toRingHom :=
  ((local_hom_TFAE f.toRingHom).out 1 2).2 (by
    rintro _ ⟨r, hr, rfl⟩
    exact LocalLiftingRing.A.map_max f hr)

theorem isLift_map {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R)
    {x : G → Mat n A.R} (h : IsLift x) : IsLift fun g => (x g).map f := by
  haveI := local_alg f
  refine ⟨fun g g' => ?_, ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra.isCont_map h.cont f.toRingHom, fun g i k hu => h.res g i k ?_⟩
  · show (x (g * g')).map f = (x g).map f * (x g').map f
    rw [h.mul]
    exact Matrix.map_mul
  · refine isUnit_of_map_unit f.toRingHom _ ?_
    convert hu using 1
    by_cases e : i = k <;> simp [e]

theorem unif_dvd_p {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) : ϖ ∣ (p : LocalLiftingRing.OE E) := by
  refine hϖ.2 _ ?_
  have : (((p : LocalLiftingRing.OE E) : PadicAlgCl p)) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
  rw [this, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem unif_cancel {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (tf : ∀ b : B.R, (p : B.R) * b = 0 → b = 0)
    {x y : B.R} (h : algebraMap (LocalLiftingRing.OE E) B.R ϖ * x = algebraMap (LocalLiftingRing.OE E) B.R ϖ * y) : x = y := by
  obtain ⟨o, ho⟩ := unif_dvd_p hϖ
  have hp : (p : B.R) = algebraMap (LocalLiftingRing.OE E) B.R o * algebraMap (LocalLiftingRing.OE E) B.R ϖ := by
    rw [← map_mul, mul_comm, ← ho, map_natCast]
  refine sub_eq_zero.1 (tf _ ?_)
  rw [hp, mul_sub, mul_assoc, mul_assoc, h, sub_self]

theorem mem_spanAlgebraMapPow_mul_maximalIdeal_iff {ϖ : LocalLiftingRing.OE E} {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x : B.R} :
    x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R ↔ ∃ w ∈ maximalIdeal B.R, algebraMap (LocalLiftingRing.OE E) B.R ϖ * w = x := by
  rw [FramedDeformation.spanAlgebraMapPow, pow_one, Ideal.mem_span_singleton_mul]

variable {C : Const p} {𝒦 : PField p} {I : Type}

def dilationSet {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (wA : A.R) (ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A.R) (zA : I → Fin C.N → A.R) : Set A.R :=
  insert wA (Set.range (fun q : I × Fin C.N => zA q.1 q.2 - 1) ∪
    Set.range (fun q : I × 𝒦.fixingSubgroup × Fin (2 * C.b + 1) × Fin (2 * C.b + 1) => (ρA q.1 q.2.1 - 1) q.2.2.1 q.2.2.2))

theorem map_sub_one {m : ℕ} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (v : A.R →ₐ[LocalLiftingRing.OE E] B.R) (M : Matrix (Fin m) (Fin m) A.R)
    (i j : Fin m) : v ((M - 1) i j) = (M.map v - 1) i j := by
  by_cases e : i = j <;> simp [e]

end ArtinAllFieldsProofs.LiftingRingDilation
