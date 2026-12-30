import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.Integrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem vecMul_triangular_apply_zero {r : ℕ} (hr : 0 < r) (b : Tri r → Q.y.K) (v : Fin r → Q.y.K) :
    Matrix.vecMul v (OneSubScaledSquare Q b) ⟨0, hr⟩ = v ⟨0, hr⟩ := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · rw [Tb_apply_diag_eq_one, mul_one]
  · intro k _ hk
    rw [Tb_apply_eq_zero_of_lt Q b k ⟨0, hr⟩ (by rw [Fin.lt_def]; have := Fin.val_ne_of_ne hk; simp only at this ⊢; omega), mul_zero]
  · simp

theorem sum_Th {n r : ℕ} (h : r < n) (hr : 0 < r) (b : Tri r → Q.y.K) (xr : Fin r → Q.y.K)
    (p1 : Fin (n - r - 1) × Fin r → Q.y.K) (u : Tri (n - r) → Q.y.K) :
    (∑ p : Tri n, if p.1.1.val + 1 = p.1.2.val then ConjugatedQuotientCoords Q h.le b u (Matrix.of (Xof p1 xr)) p else 0) =
      (∑ q : Tri r, if q.1.1.val + 1 = q.1.2.val then b q else 0) +
        ((∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then u q else 0) + -xr ⟨0, hr⟩) := by
  rw [← Asm_Sh Q h, ← (idx h).sum_comp]
  simp only [Fintype.sum_sum_type, Asm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, BlockShearMap]
  simp only [idx, Equiv.coe_fn_mk, Equiv.sumPiEquivProdPi_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∀ q : Tri r, (q.1.1.val + (n - r) + 1 = q.1.2.val + (n - r)) ↔ (q.1.1.val + 1 = q.1.2.val) :=
    fun q => by omega
  have e2 : ∀ c : Fin r, (n - r - 1 + 1 = c.val + (n - r)) ↔ c = ⟨0, hr⟩ :=
    fun c => by rw [Fin.ext_iff]; simp only; omega
  have e3 : ∀ ic : Fin (n - r - 1) × Fin r, ¬ (ic.1.val + 1 = ic.2.val + (n - r)) := fun ic => by have := ic.1.2; omega
  simp only [e1, e2, e3, if_false, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.neg_apply, vecMul_triangular_apply_zero Q hr]
  ring

def SuperdiagonalSum₆ {s : ℕ} (u : Tri s → Q.y.K) : Q.y.K := ∑ q : Tri s, if q.1.1.val + 1 = q.1.2.val then u q else 0

def WhittakerIntegrandInCoords {n r : ℕ} (h : r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K)
    (w : Par n r Q.y.K) : ℂ :=
  Φ (Q.act 1 (Q.unipotentQuotientRepresentative (Asm Q h (BlockShearMap Q w)) * M)) * conj (Q.inertBaseUnipotentCharacter (Asm Q h (BlockShearMap Q w)))

theorem Hf_eq {n r : ℕ} (h : r < n) (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g : Matrix (Fin r) (Fin r) Q.x.K)
    (b : Tri r → Q.y.K) (xr : Fin r → Q.y.K) (p1 : Fin (n - r - 1) × Fin r → Q.y.K) (u : Tri (n - r) → Q.y.K) :
    WhittakerIntegrandInCoords Q h Φ (Q.ww n r * Q.ul n g) (b, (xr, (p1, u))) =
      Φ (Q.act (Q.sX n r (Xof p1 xr)) (Q.lrU n r u * Q.ul n (Q.unipotentQuotientRepresentative b * g))) *
        (conj (Q.inertBaseUnipotentCharacter b) * (conj (Q.Dy.ψ (SuperdiagonalSum₆ Q u) : ℂ) * (Q.Dy.ψ (xr ⟨0, hr⟩) : ℂ))) := by
  simp only [WhittakerIntegrandInCoords]
  rw [Asm_Sh Q h, point Q h.le]
  congr 1
  simp only [QL.inertBaseUnipotentCharacter]
  rw [sum_Th Q h hr, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj, SuperdiagonalSum₆]

end ArtinGaloisProofs.a5_x2
