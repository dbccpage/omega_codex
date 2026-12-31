import Mathlib
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {r n : ℕ}

def plucker₂ (a : Matrix (Fin r) (Fin n) R) (I : Fin r ↪o Fin n) : R := (a.submatrix id I).det

def IsPure (v : (Fin r ↪o Fin n) → R) : Prop :=
  ∀ P : MvPolynomial (Fin r ↪o Fin n) ℤ, P.aeval (plucker₂ (mvPolynomialX (Fin r) (Fin n) ℤ)) = 0 → P.aeval v = 0

variable {v : (Fin r ↪o Fin n) → R}

namespace Vec
theorem pluckerVector_map (f : R →+* R') (a : Matrix (Fin r) (Fin n) R) : plucker₂ (a.map f) = f ∘ plucker₂ a :=
  funext fun I => (f.map_det (a.submatrix id I)).symm

theorem pluckerVector_mul_eq_det_smul (P : Matrix (Fin r) (Fin r) R) (a : Matrix (Fin r) (Fin n) R) : plucker₂ (P * a) = P.det • plucker₂ a :=
  funext fun I => det_mul P (a.submatrix id I)

theorem exists_smul_pluckerVector_eq (hr : 0 < r) (t : R) (a : Matrix (Fin r) (Fin n) R) : ∃ b, t • plucker₂ a = plucker₂ b :=
  ⟨diagonal (Pi.mulSingle (⟨0, hr⟩ : Fin r) t) * a, by simp [pluckerVector_mul_eq_det_smul]⟩

theorem aeval_comp {σ : Type} (f : R →+* R') (v : σ → R) (P : MvPolynomial σ ℤ) : P.aeval (f ∘ v) = f (P.aeval v) :=
  (MvPolynomial.comp_aeval_apply v f.toIntAlgHom P).symm

theorem minor_mem [Algebra ℤ R] (a : Matrix (Fin r) (Fin n) R) (s : Fin r → Fin n) :
    ∃ P : MvPolynomial _ ℤ, P.aeval (plucker₂ a) = (a.submatrix id s).det := by
  by_cases h : Function.Injective s
  · let I := OrderEmbedding.ofStrictMono _ ((Tuple.monotone_sort s).strictMono_of_injective (h.comp (Equiv.injective _)))
    refine ⟨((Equiv.Perm.sign (Tuple.sort s).symm : ℤ) : MvPolynomial _ ℤ) * .X I, ?_⟩
    rw [_root_.map_mul, map_intCast, MvPolynomial.aeval_X, plucker₂, ← det_permute']
    congr 1; ext; simp [I]
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 h
    exact ⟨0, by rw [map_zero, det_zero_of_column_eq ne (by simp [e])]⟩

theorem alt_sum {V N : Type} [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N] (Y : V [⋀^Fin r]→ₗ[R] N) (e : Fin n → V)
    (a : Matrix (Fin r) (Fin n) R) : (Y fun i => ∑ t, a i t • e t) = ∑ I, plucker₂ a I • Y (e ∘ I) := by
  classical
  have := congrArg (exteriorPower.alternatingMapLinearEquiv (Y.compLinearMap (Fintype.linearCombination R e)))
    (((Pi.basisFun R (Fin n)).exteriorPower r).sum_repr (exteriorPower.ιMulti R r fun i j => a i j))
  rw [← Set.powersetCard.ofFinEmbEquiv.sum_comp] at this
  simp only [map_sum, map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Equiv.symm_apply_apply,
    AlternatingMap.compLinearMap_apply] at this
  refine this.symm.trans (Finset.sum_congr rfl fun I _ => ?_)
  congr 2
  ext; simp

theorem exists_alt {m κ ι : Type} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (B : m → m ⊕ κ ⊕ ι → R) (L : ι → m ⊕ κ ⊕ ι → R) :
    ∃ Y : (m ⊕ κ ⊕ ι → R) [⋀^κ]→ₗ[R] R, ∀ x, Y x = detRowAlternating (Sum.elim B (Sum.elim x L)) :=
  ⟨{ toFun := fun x => detRowAlternating.toMultilinearMap.currySum B |>.currySum x L
     map_update_add' := fun _ _ _ _ => by rw [MultilinearMap.map_update_add]; rfl
     map_update_smul' := fun _ _ _ _ => by rw [MultilinearMap.map_update_smul]; rfl
     map_eq_zero_of_eq' := fun x i j h ne =>
      detRowAlternating.map_eq_zero_of_eq (Sum.elim B (Sum.elim x L)) (i := .inr (.inl i)) (j := .inr (.inl j)) h (by simpa) }, fun _ => rfl⟩
end Vec
open Vec

theorem IsPure.map (h : IsPure v) (f : R →+* R') : IsPure (f ∘ v) := fun P hP => by rw [aeval_comp, h P hP, map_zero]

theorem IsPure.of_map {f : R →+* R'} (h : IsPure (f ∘ v)) (hf : Function.Injective f) : IsPure v :=
  fun P hP => hf (by rw [← aeval_comp, h P hP, map_zero])

theorem isPure_pluckerVector (a : Matrix (Fin r) (Fin n) R) : IsPure (plucker₂ a) := by
  have : IsPure (plucker₂ (mvPolynomialX (Fin r) (Fin n) ℤ)) := fun P h => by
    rw [MvPolynomial.aeval_def] at h ⊢
    exact (congrArg (MvPolynomial.eval₂ · _ P) (Subsingleton.elim _ _)).trans h
  convert this.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun t => a t.1 t.2)
  rw [← pluckerVector_map]; congr 1; ext; simp

theorem IsPure.exists_eq (h : IsPure v) (hr : 0 < r) (hv : v = 0 ∨ ∃ I, IsUnit (v I)) : ∃ a, v = plucker₂ a := by
  obtain rfl | ⟨I, hI⟩ := hv
  · simpa using exists_smul_pluckerVector_eq (n := n) hr (0 : R) 0
  unfold IsPure at h
  generalize mvPolynomialX (Fin r) (Fin n) ℤ = X at h
  choose P hP using fun i j => minor_mem X (Function.update I i j)
  have e : (of P).map (MvPolynomial.aeval (R := ℤ) (plucker₂ X)).toRingHom = (X.submatrix id I).adjugate * X := by
    refine Matrix.ext fun i j => Eq.trans (hP i j) (Eq.trans (b := (X.submatrix id I).cramer (fun k => X k j) i) ?_ ?_)
    · rw [cramer_apply]; congr 1
      refine Matrix.ext fun a b => ?_
      by_cases e : b = i <;> simp [e]
    · rw [cramer_eq_adjugate_mulVec]; rfl
  have k : plucker₂ ((of P).map (MvPolynomial.aeval (R := ℤ) v).toRingHom) = v I ^ (r - 1) • v := funext fun J => by
    have e := congr(plucker₂ $e J)
    rw [pluckerVector_map, pluckerVector_mul_eq_det_smul, det_adjugate, Fintype.card_fin] at e
    have := h (plucker₂ (of P) J - .X I ^ (r - 1) * .X J)
    simp only [map_sub, _root_.map_mul, map_pow, MvPolynomial.aeval_X, sub_eq_zero] at this
    rw [pluckerVector_map]; exact this e
  obtain ⟨t, ht⟩ := (hI.pow (r - 1)).exists_left_inv
  rw [← one_smul R v, ← ht, mul_smul, ← k]
  exact exists_smul_pluckerVector_eq hr _ _

end ArtinSoluble.L.Rep
