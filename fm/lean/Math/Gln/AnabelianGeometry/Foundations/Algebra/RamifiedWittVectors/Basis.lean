import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.AdicCompleteness

namespace PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

noncomputable section

open TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k]

def bas (hE : E.Monic) : Module.Basis (Fin E.natDegree) (WittVector p k) (RamifiedWittVector p E k) :=
  Algebra.TensorProduct.basis (WittVector p k) (AdjoinRoot.powerBasis' hE).basis

theorem bas_apply (hE : E.Monic) (i : Fin E.natDegree) : bas p E k hE i = pw p E k ^ (i : ℕ) := by
  unfold bas
  erw [Algebra.TensorProduct.basis_apply]
  erw [PowerBasis.coe_basis]
  rw [AdjoinRoot.powerBasis'_gen, pw, Algebra.TensorProduct.tmul_pow, one_pow]

theorem natCast_eq : (p : RamifiedWittVector p E k) = algebraMap (WittVector p k) (RamifiedWittVector p E k) (p : WittVector p k) :=
  (map_natCast _ _).symm

theorem dvd_iff (hE : E.Monic) (x : RamifiedWittVector p E k) (n : ℕ) : (p : RamifiedWittVector p E k) ^ n ∣ x ↔
    ∀ i, (p : WittVector p k) ^ n ∣ (bas p E k hE).repr x i := by
  have hc : (p : RamifiedWittVector p E k) ^ n = algebraMap (WittVector p k) (RamifiedWittVector p E k) ((p : WittVector p k) ^ n) := by
    rw [map_pow, natCast_eq]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [hc, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose y hy using h
    refine ⟨(bas p E k hE).equivFun.symm y, ?_⟩
    rw [hc, ← Algebra.smul_def, ← LinearEquiv.map_smul]
    apply (bas p E k hE).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp [Module.Basis.equivFun_apply, hy i]

variable [CharP k p] [PerfectRing k p]

theorem ptf (hE : E.Monic) (x : RamifiedWittVector p E k) (h : (p : RamifiedWittVector p E k) * x = 0) : x = 0 := by
  apply (bas p E k hE).repr.injective
  ext i : 1
  rw [natCast_eq, ← Algebra.smul_def] at h
  have := congrArg (fun z => (bas p E k hE).repr z i) h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at this
  simp only [map_zero, Finsupp.zero_apply]
  exact WittVector.eq_zero_of_p_mul_eq_zero ((bas p E k hE).repr x i) (by rw [mul_comm]; exact this)

theorem pcomp (hE : E.Monic) : IsAdicComplete (Ideal.span {(p : RamifiedWittVector p E k)}) (RamifiedWittVector p E k) := by
  have hW := (isAdicComplete_span_singleton_iff₂ (p : WittVector p k)).1 inferInstance
  refine (isAdicComplete_span_singleton_iff₂ _).2 ⟨fun x hx => ?_, fun f hf => ?_⟩
  · apply (bas p E k hE).repr.injective
    ext i : 1
    simp only [map_zero, Finsupp.zero_apply]
    exact hW.1 _ fun n => (dvd_iff p E k hE x n).1 (hx n) i
  · have : ∀ i, ∃ L : WittVector p k, ∀ n, (p : WittVector p k) ^ n ∣
        (bas p E k hE).repr (f n) i - L := fun i =>
      hW.2 (fun n => (bas p E k hE).repr (f n) i) (fun m n hmn => by
        have := (dvd_iff p E k hE (f n - f m) m).1 (hf m n hmn) i
        simpa using this)
    choose L hL using this
    refine ⟨(bas p E k hE).equivFun.symm L, fun n => (dvd_iff p E k hE _ n).2 fun i => ?_⟩
    have h2 := congrFun ((bas p E k hE).equivFun.apply_symm_apply L) i
    rw [Module.Basis.equivFun_apply] at h2
    rw [map_sub, Finsupp.sub_apply, h2]
    exact hL i n

theorem natCast_mem_jacobson_bot (hE : E.Monic) : (p : RamifiedWittVector p E k) ∈ (⊥ : Ideal (RamifiedWittVector p E k)).jacobson := by
  have := pcomp p E k hE
  exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)

end

end PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction
