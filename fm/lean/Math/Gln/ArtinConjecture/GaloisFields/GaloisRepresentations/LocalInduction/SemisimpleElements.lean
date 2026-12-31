import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.TrivialOnInertia
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam

theorem of_pow_diag {n N : ℕ} (hN : 0 < N) (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0)
    (hM : M ^ N = Matrix.diagonal d) : Module.End.IsSemisimple M.mulVecLin := by
  set S := Finset.univ.image d
  set Q : ℂ[X] := ∏ c ∈ S, (X ^ N - C c)
  have hS : ∀ c ∈ S, c ≠ 0 := by
    intro c hc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc; exact hd i
  have hsep : Q.Separable := by
    refine separable_prod' (fun x hx y hy hxy => ?_) (fun x hx => separable_X_pow_sub_C x (by exact_mod_cast hN.ne') (hS x hx))
    refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
    have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have : C (y - x)⁻¹ * C (y - x) = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hne, C_1]
    rw [← this, C_sub]; ring
  have hQ : aeval M Q = 0 := by
    set q : ℂ[X] := ∏ c ∈ S, (X - C c)
    have hq : Q = q.comp (X ^ N) := by
      simp only [Q, q, Polynomial.prod_comp, sub_comp, X_comp, C_comp]
    rw [hq, Polynomial.aeval_comp, map_pow, aeval_X, hM]
    have e1 : Matrix.diagonal d = Matrix.diagonalAlgHom ℂ d := rfl
    rw [e1, Polynomial.aeval_algHom_apply]
    have e2 : aeval d q = 0 := by
      funext i
      have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i) d q
      have h' : (aeval d q) i = aeval (d i) q := this.symm
      rw [h', Pi.zero_apply]
      simp only [q, map_prod, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Pi.evalAlgHom_apply]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (sub_self _)
    rw [e2, map_zero]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  have h3 := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom M Q
  rw [hQ, map_zero] at h3
  exact h3

variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def piF (g : AbsGaloisRat) (b : Fin B.p) : Fin B.p :=
  if h : ∃ a, (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then h.choose else b

theorem piF_spec {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (b : Fin B.p) : (A.t (piF A g b))⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) := by
  have h := col_ex A hg b
  simp only [piF, dif_pos h]; exact h.choose_spec

theorem piF_mul {g h : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hh : h ∈ Gal D.kF) (b : Fin B.p) :
    piF A (g * h) b = piF A g (piF A h b) := by
  refine col_uniq A (piF_spec A (mul_mem hg hh) b) ?_
  have := mul_mem (piF_spec A hg (piF A h b)) (piF_spec A hh b)
  convert this using 1; group

theorem piF_injective {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : Function.Injective (piF A g) := by
  intro b b' hbb
  apply (cosets_kF A).2.1
  have h1 := piF_spec A hg b
  have h2 := piF_spec A hg b'
  rw [hbb] at h1
  have := mul_mem (inv_mem h1) h2
  convert this using 1; group

theorem piF_pow {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (k : ℕ) (b : Fin B.p) : piF A (g ^ k) b = (piF A g)^[k] b := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id]
    exact col_uniq A (piF_spec A (Subgroup.one_mem _) b) (by rw [mul_one, inv_mul_cancel]; exact Subgroup.one_mem _)
  | succ k ih =>
    rw [pow_succ, piF_mul A (pow_mem hg k) hg, ih, Function.iterate_succ_apply]

theorem piF_pow_factorial {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (b : Fin B.p) : piF A (g ^ (B.p).factorial) b = b := by
  rw [piF_pow A hg]
  set σ : Equiv.Perm (Fin B.p) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (piF_injective A hg))
  have h1 : σ ^ (B.p).factorial = 1 := by
    have := pow_card_eq_one (G := Equiv.Perm (Fin B.p)) (x := σ)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h2 : ∀ k : ℕ, (piF A g)^[k] b = (σ ^ k) b := by
    intro k; rw [Equiv.Perm.coe_pow]; rfl
  rw [h2, h1]; rfl

theorem Am_pow {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (k : ℕ) : InducedCharacterMatrix A η (g ^ k) = InducedCharacterMatrix A η g ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Am_one]
  | succ k ih => rw [pow_succ, Am_mul A η hg, ih, pow_succ]

theorem inducedCharacterMatrix_isSemisimple {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : Module.End.IsSemisimple ((InducedCharacterMatrix A η g).map B.iC).mulVecLin := by
  set N := (B.p).factorial
  have hgN : g ^ N ∈ Gal D.kF := pow_mem hg N
  refine of_pow_diag (n := B.p) (N := N) (Nat.factorial_pos B.p) _ (fun b => B.iC (fE A η ((A.t b)⁻¹ * g ^ N * A.t b)))
    (fun b => by simpa using fE_ne_zero A η _) ?_
  have hpow : ((InducedCharacterMatrix A η g).map B.iC) ^ N = ((InducedCharacterMatrix A η g) ^ N).map B.iC :=
    (map_pow (B.iC.toRingHom.mapMatrix) (InducedCharacterMatrix A η g) N).symm
  rw [hpow, ← Am_pow A η hg]
  ext a b
  simp only [Matrix.map_apply, InducedCharacterMatrix, Matrix.diagonal_apply]
  have hb := piF_spec A hgN b
  rw [piF_pow_factorial A hg b] at hb
  by_cases hab : a = b
  · subst hab; rw [if_pos hb, if_pos rfl]
  · rw [if_neg hab, if_neg (fun h => hab (col_uniq A h hb))]; simp

end ArtinGaloisProofs.LocalInductionOfCharacter
