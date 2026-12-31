import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.CharacterPart
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem det_upperLeft {n r : ℕ} (h : r ≤ n) (A : Matrix (Fin r) (Fin r) Q.x.K) : (Q.ul n A).det = A.det := by
  rw [← det_submatrix_equiv_self (eqv h), ul_submatrix_eq_fromBlocks, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem M_unit {n r : ℕ} (h : r ≤ n) (g : Q.x.G r) : IsUnit (Q.ww n r * Q.ul n g.val).det := by
  rw [det_mul, det_upperLeft Q h]
  refine IsUnit.mul ?_ (Matrix.isUnits_det_units g)
  rw [weylElement_eq_permMatrix₂ Q h, det_permutation]; exact (Units.isUnit _).map (Int.castRingHom Q.x.K)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem main_gen {n r : ℕ} (h : r < n) (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hΦ : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s)
    (hc : HasCompactSupport Φ) (g : Q.x.G r) :
    ∫ B, Φ (Q.act 1 (Q.unipotentQuotientRepresentative B * (Q.ww n r * Q.ul n g.val))) * conj (Q.inertBaseUnipotentCharacter B) ∂(Measure.pi fun _ => Q.Dy.dx) =
      ∫ b, ∫ xr, ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K),
        Φ (Q.act (Q.sX n r (Xof p.1 xr)) (Q.lrU n r p.2 * Q.ul n (Q.unipotentQuotientRepresentative b * g.val))) *
          (conj (Q.inertBaseUnipotentCharacter b) * (conj (Q.Dy.ψ (SuperdiagonalSum₆ Q p.2) : ℂ) * (Q.Dy.ψ (xr ⟨0, hr⟩) : ℂ)))
        ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx))
        ∂(Measure.pi fun _ => Q.Dy.dx) ∂(Measure.pi fun _ => Q.Dy.dx) := by
  have hM := M_unit Q h.le g
  have hFi := Fn_int Q Φ hΦ hc _ hM
  have hΨ := (Asm_mp Q h).comp (Sh_mp Q (n := n) (r := r))
  have e1 := integral_map (μ := ParameterProductMeasure Q n r) hΨ.measurable.aemeasurable
    (f := fun B : Tri n → Q.y.K => Φ (Q.act 1 (Q.unipotentQuotientRepresentative B * (Q.ww n r * Q.ul n g.val))) * conj (Q.inertBaseUnipotentCharacter B))
    (by rw [hΨ.map_eq]; exact hFi.1)
  rw [hΨ.map_eq] at e1
  have hHi : Integrable (WhittakerIntegrandInCoords Q h Φ (Q.ww n r * Q.ul n g.val)) (ParameterProductMeasure Q n r) := (hΨ.integrable_comp hFi.1).2 hFi
  rw [e1]
  change ∫ w, WhittakerIntegrandInCoords Q h Φ (Q.ww n r * Q.ul n g.val) w ∂(ParameterProductMeasure Q n r) = _
  rw [ParameterProductMeasure, integral_prod _ hHi]
  refine integral_congr_ae ?_
  filter_upwards [hHi.prod_right_ae] with b hb
  rw [integral_prod _ hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xr => integral_congr_ae
    (Filter.Eventually.of_forall fun p => ?_))
  exact Hf_eq Q h hr Φ g.val b xr p.1 p.2

theorem eFirst_dot {r : ℕ} (hr : 0 < r) (xr : Fin r → Q.y.K) : xr ⬝ᵥ Q.eFirst r = xr ⟨0, hr⟩ := by
  simp only [dotProduct, QL.eFirst]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro i _ hi
    rw [if_neg (fun h => hi (Fin.ext h)), mul_zero]
  · simp

theorem inertOrbital_rightSide_eq {n r : ℕ} (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g : Matrix (Fin r) (Fin r) Q.x.K)
    (b : Tri r → Q.y.K) :
    LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral n r Φ (Q.unipotentQuotientRepresentative b * g)) (Q.eFirst r) * conj (Q.inertBaseUnipotentCharacter b) =
      ((‖g.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
        ∫ xr, ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K),
          Φ (Q.act (Q.sX n r (Xof p.1 xr)) (Q.lrU n r p.2 * Q.ul n (Q.unipotentQuotientRepresentative b * g))) *
            (conj (Q.inertBaseUnipotentCharacter b) * (conj (Q.Dy.ψ (SuperdiagonalSum₆ Q p.2) : ℂ) * (Q.Dy.ψ (xr ⟨0, hr⟩) : ℂ)))
          ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx)) ∂(Measure.pi fun _ => Q.Dy.dx) := by
  have hdet : (Q.unipotentQuotientRepresentative b * g).det = g.det := by rw [det_mul, det_pureUnipotent, one_mul]
  simp only [LocalCorrespondence.hat, QL.InertPartialOrbitalIntegral, hdet, eFirst_dot Q hr]
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xr => ?_)
  simp only
  rw [mul_assoc, mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  unfold Xof SuperdiagonalSum₆
  ring

end ArtinGaloisProofs.a5_x2
