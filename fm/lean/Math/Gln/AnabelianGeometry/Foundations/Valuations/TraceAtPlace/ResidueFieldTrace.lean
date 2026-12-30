import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.MultiplicationMatrices
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.Residues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def residueTraceOver {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
    (O' : ValuationSubring L) (c : L) : IsLocalRing.ResidueField A :=
  if h : O'.comap (algebraMap F L) = A then
    letI := (residueFieldMapOver₂ A O' h).toAlgebra
    Algebra.trace (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O') (residueOrZero₂ O' c)
  else 0

theorem residue_trace_eq_sum_residueTraceOver {F L : Type} [Field F] [Field L] [Algebra F L]
    (A : ValuationSubring F) (S : Finset (ValuationSubring L))
    (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A)
    (e : ValuationSubring L → ℕ) {n : ℕ} (b : Module.Basis (Fin n) F L) (blk : Fin n → ℕ)
    (o : ℕ → ValuationSubring L)
    (hint : ∀ c : L, (∀ O' ∈ S, c ∈ O') → ∀ i j, Algebra.leftMulMatrix b c i j ∈ A)
    (ho : ∀ i, o (blk i) ∈ S)
    (hcard : ∀ O' ∈ S, ((Finset.univ.image blk).filter (fun m => o m = O')).card = e O')
    (hblk : ∀ i (h : o (blk i) ∈ S), letI := (residueFieldMapOver₂ A (o (blk i)) ((hS _).1 h)).toAlgebra
      ∃ β : Module.Basis {j // blk j = blk i} (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField (o (blk i))),
        ∀ c : L, (∀ O' ∈ S, c ∈ O') →
          (Matrix.of fun i j => residueOrZero₂ A (Algebra.leftMulMatrix b c i j)).toSquareBlock
            blk (blk i) = Algebra.leftMulMatrix β (residueOrZero₂ (o (blk i)) c))
    (c : L) (hc : ∀ O' ∈ S, c ∈ O') :
    residueOrZero₂ A (Algebra.trace F L c) =
      ∑ O' ∈ S, (e O' : IsLocalRing.ResidueField A) * residueTraceOver A O' c := by
  let M : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A) :=
    Matrix.of fun i j => residueOrZero₂ A (Algebra.leftMulMatrix b c i j)
  have h1 : residueOrZero₂ A (Algebra.trace F L c) = ∑ i, M i i := by
    rw [Algebra.trace_eq_matrix_trace b]
    show residueOrZero₂ A (∑ i, Algebra.leftMulMatrix b c i i) = _
    rw [residueOrZero_sum A _ _ (fun i => hint c hc i i)]
    rfl
  have h2 : ∀ i, ∑ j : {j // blk j = blk i}, M j j = residueTraceOver A (o (blk i)) c := by
    intro i
    letI := (residueFieldMapOver₂ A (o (blk i)) ((hS _).1 (ho i))).toAlgebra
    obtain ⟨β, hβ⟩ := hblk i (ho i)
    have h3 := congrArg Matrix.trace (hβ c hc)
    rw [residueTraceOver, dif_pos ((hS _).1 (ho i))]
    rw [← Algebra.trace_eq_matrix_trace] at h3
    rw [← h3]
    rfl
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ.image blk)
    (fun i _ => Finset.mem_image_of_mem blk (Finset.mem_univ i))]
  have h4 : ∀ m ∈ Finset.univ.image blk, ∑ i ∈ Finset.univ.filter (fun i => blk i = m), M i i =
      residueTraceOver A (o m) c := by
    intro m hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    rw [← h2 i]
    exact Finset.sum_subtype _ (fun j => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun j => M j j)
  rw [Finset.sum_congr rfl h4]
  rw [← Finset.sum_fiberwise_of_maps_to (g := o) (t := S)
    (fun m hm => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm; exact ho i)]
  refine Finset.sum_congr rfl (fun O' hO' => ?_)
  rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2]), Finset.sum_const,
    hcard O' hO', nsmul_eq_mul]

theorem finrank_eq_one_of_algebraMap_surjective {k k1 : Type} [Field k] [Field k1] [Algebra k k1]
    (hs : Function.Surjective (algebraMap k k1)) : Module.finrank k k1 = 1 := by
  have e : k ≃ₗ[k] k1 := LinearEquiv.ofBijective (Algebra.linearMap k k1)
    ⟨(algebraMap k k1).injective, hs⟩
  rw [← e.finrank_eq, Module.finrank_self]

theorem algebraMap_trace_eq_trace_of_surjective {k k1 L : Type} [Field k] [Field k1] [Field L] [Algebra k k1] [Algebra k1 L]
    [Algebra k L] [IsScalarTower k k1 L] [Finite L]
    (hs : Function.Surjective (algebraMap k k1)) (y : L) :
    algebraMap k k1 (Algebra.trace k L y) = Algebra.trace k1 L y := by
  have : Finite k1 := Finite.of_injective _ (algebraMap k1 L).injective
  have : Module.Finite k1 L := Module.Finite.of_finite
  have : Module.Finite k k1 := Module.Finite.of_finite
  rw [← Algebra.trace_trace (S := k1)]
  obtain ⟨w, hw⟩ := hs (Algebra.trace k1 L y)
  rw [← hw, Algebra.trace_algebraMap, finrank_eq_one_of_algebraMap_surjective hs, one_smul]

theorem finrank_eq_finrank_of_algebraMap_surjective {k k1 L : Type} [Field k] [Field k1] [Field L] [Algebra k k1] [Algebra k1 L]
    [Algebra k L] [IsScalarTower k k1 L]
    (hs : Function.Surjective (algebraMap k k1)) :
    Module.finrank k L = Module.finrank k1 L := by
  rw [← Module.finrank_mul_finrank k k1 L, finrank_eq_one_of_algebraMap_surjective hs, one_mul]
