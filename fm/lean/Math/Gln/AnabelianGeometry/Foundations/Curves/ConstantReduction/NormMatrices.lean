import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.RationalFunctionBaseChange
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace DeterminantScalingNorm
theorem det_scale {E A ι : Type} [Field E] [CommRing A] [Fintype ι] [DecidableEq ι] (ev : A[X] →+* E) {m : ℕ} (N : Fin m → Matrix ι ι E)
    (P : Fin m → Matrix ι ι A[X]) (s : Fin m → A) (e : E) (hN : ∀ q i j, N q i j * e = ev (P q i j)) :
    (∑ q, ev (C (s q)) • N q).det * e ^ Fintype.card ι = ev (∑ q, C (s q) • P q).det := by
  rw [RingHom.map_det, mul_comm, ← Matrix.det_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hN]; ring
theorem den {k F' : Type} [Field k] [Field F'] [Algebra k F'] (t : F') (ht : Transcendental k t) (S : Finset F') (hS : ∀ x ∈ S, x ∈ k⟮t⟯) :
    ∃ h : k[X], h ≠ 0 ∧ ∀ x ∈ S, ∃ p : k[X], x * aeval t h = aeval t p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S ha ih =>
    obtain ⟨h, hh, hS'⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    obtain ⟨r, s, hs, hrs⟩ := BasisBaseChange.rep (K := k) ht (hS a (Finset.mem_insert_self a S))
    refine ⟨s * h, mul_ne_zero hs hh, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨r * h, by rw [map_mul, map_mul, ← mul_assoc, hrs]⟩
    · obtain ⟨p, hp⟩ := hS' x hx
      exact ⟨s * p, by rw [map_mul, map_mul, mul_left_comm, hp]⟩
end DeterminantScalingNorm

namespace DeterminantScalingNorm
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem nrm_F (t : F') {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k⟮t⟯ F') {m : ℕ} (g : Fin m → F') (v : Fin m → k) :
    algebraMap k⟮t⟯ F' (Algebra.norm k⟮t⟯ (∑ q, v q • g q)) =
      (∑ q, algebraMap k F' (v q) • (Algebra.leftMulMatrix b (g q)).map (algebraMap k⟮t⟯ F')).det := by
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← algebraMap_smul k⟮t⟯ (v q) (g q), map_smul, Matrix.smul_apply, Algebra.smul_def, map_mul, smul_eq_mul]
  rfl
theorem nrm_L (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (hE : PadicSections.V.IsConstantFieldExtension k F' K L)
    (t : F') (ht : Transcendental k t) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k⟮t⟯ F') [FiniteDimensional k⟮t⟯ F']
    {m : ℕ} (g : Fin m → F') (a : Fin m → K) :
    algebraMap K⟮algebraMap F' L t⟯ L (Algebra.norm K⟮algebraMap F' L t⟯ (∑ q, a q • algebraMap F' L (g q))) =
      (∑ q, algebraMap K L (a q) • (Algebra.leftMulMatrix b (g q)).map (fun x => ((BasisBaseChange.iota hc t x : K⟮algebraMap F' L t⟯) : L))).det := by
  rw [Algebra.norm_eq_matrix_det (BasisBaseChange.bup hc hE t ht b), RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← algebraMap_smul K⟮algebraMap F' L t⟯ (a q) (algebraMap F' L (g q)), map_smul, Matrix.smul_apply,
    Algebra.leftMulMatrix_eq_repr_mul, BasisBaseChange.basisBaseChange_apply, ← map_mul, BasisBaseChange.repr_up, Algebra.smul_def, map_mul, smul_eq_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  rfl
end DeterminantScalingNorm

namespace DeterminantScalingNorm
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem pairF (t : F') {d : ℕ} (b : Module.Basis (Fin d) k⟮t⟯ F') {m : ℕ} (g : Fin m → F') (h : k[X])
    (B : Fin m → Matrix (Fin d) (Fin d) k[X]) (hB : ∀ q i j, ((Algebra.leftMulMatrix b (g q) i j : k⟮t⟯) : F') * aeval t h = aeval t (B q i j))
    (v : Fin m → k) : algebraMap k⟮t⟯ F' (Algebra.norm k⟮t⟯ (∑ q, v q • g q)) * aeval t h ^ d = aeval t (∑ q, C (v q) • B q).det := by
  have hd : aeval t h ^ d = aeval t h ^ Fintype.card (Fin d) := by rw [Fintype.card_fin]
  rw [nrm_F t b g v, AlgHom.map_det, mul_comm, hd, ← Matrix.det_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, map_sum, smul_eq_mul, map_mul,
    Finset.mul_sum, aeval_C, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hB]
  simp only [IntermediateField.algebraMap_apply]
  ring
end DeterminantScalingNorm

namespace DeterminantScalingNorm
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem norm_mul_pow_eq_aeval_det (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (hE : PadicSections.V.IsConstantFieldExtension k F' K L)
    (t : F') (ht : Transcendental k t) {d : ℕ} (b : Module.Basis (Fin d) k⟮t⟯ F') [FiniteDimensional k⟮t⟯ F'] {m : ℕ} (g : Fin m → F')
    (h : k[X]) (B : Fin m → Matrix (Fin d) (Fin d) k[X])
    (hB : ∀ q i j, ((Algebra.leftMulMatrix b (g q) i j : k⟮t⟯) : F') * aeval t h = aeval t (B q i j)) (a : Fin m → K) :
    algebraMap K⟮algebraMap F' L t⟯ L (Algebra.norm K⟮algebraMap F' L t⟯ (∑ q, a q • algebraMap F' L (g q))) *
      aeval (algebraMap F' L t) (h.map (algebraMap k K)) ^ d =
      aeval (algebraMap F' L t) (∑ q, C (a q) • (B q).map (mapRingHom (algebraMap k K))).det := by
  have hd : aeval (algebraMap F' L t) (h.map (algebraMap k K)) ^ d =
      aeval (algebraMap F' L t) (h.map (algebraMap k K)) ^ Fintype.card (Fin d) := by rw [Fintype.card_fin]
  rw [nrm_L hc hE t ht b g a, AlgHom.map_det, mul_comm, hd, ← Matrix.det_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, map_sum, smul_eq_mul, map_mul,
    Finset.mul_sum, aeval_C, coe_mapRingHom]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ((BasisBaseChange.iota hc t (Algebra.leftMulMatrix b (g q) i j) : K⟮algebraMap F' L t⟯) : L) *
      aeval (algebraMap F' L t) (h.map (algebraMap k K)) = aeval (algebraMap F' L t) ((B q i j).map (algebraMap k K)) := by
    rw [BasisBaseChange.aeval_map hc, BasisBaseChange.aeval_map hc, BasisBaseChange.iota_val, ← map_mul, hB]
  rw [← e]; ring
theorem den' {k F' ι : Type} [Field k] [Field F'] [Algebra k F'] [Fintype ι] [DecidableEq ι] (t : F') (ht : Transcendental k t)
    (x : ι → F') (hx : ∀ i, x i ∈ k⟮t⟯) : ∃ h : k[X], h ≠ 0 ∧ ∀ i, ∃ p : k[X], x i * aeval t h = aeval t p := by
  choose r s hs hrs using fun i => BasisBaseChange.rep (K := k) ht (hx i)
  refine ⟨∏ j, s j, Finset.prod_ne_zero_iff.2 fun j _ => hs j, fun i => ⟨r i * ∏ j ∈ Finset.univ.erase i, s j, ?_⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, hrs i]
theorem nrm_pair (t : F') (ht : Transcendental k t) {m : ℕ} (g : Fin m → F') {d : ℕ} (b : Module.Basis (Fin d) k⟮t⟯ F') :
    ∃ (h : k[X]) (B : Fin m → Matrix (Fin d) (Fin d) k[X]), h ≠ 0 ∧
      (∀ q i j, ((Algebra.leftMulMatrix b (g q) i j : k⟮t⟯) : F') * aeval t h = aeval t (B q i j)) := by
  obtain ⟨h, hh, hp⟩ := den' t ht (fun x : Fin m × Fin d × Fin d => ((Algebra.leftMulMatrix b (g x.1) x.2.1 x.2.2 : k⟮t⟯) : F'))
    (fun x => SetLike.coe_mem _)
  choose B hB using hp
  exact ⟨h, fun q i j => B (q, i, j), hh, fun q i j => hB (q, i, j)⟩
end DeterminantScalingNorm
end PadicSections.G.LocalCurveModels
