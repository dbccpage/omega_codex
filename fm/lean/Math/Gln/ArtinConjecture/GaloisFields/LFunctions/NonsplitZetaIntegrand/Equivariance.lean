import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.EquivarianceAlgebra
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.ZetaIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.RowSubstitution
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem prod_row {l r : ℕ} {B : Type} [Fintype B] (h : Q.y.G r)
    (f : (Fin l × Fin r → Q.y.K) × (B → Q.y.K) → ℂ) :
    ∫ p, f (fun c => ((fun d => p.1 (c.1, d)) ᵥ* h.val) c.2, p.2)
        ∂((Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : B => Q.Dy.dx)) =
      (((‖h.val.det‖ ^ l)⁻¹ : ℝ) : ℂ) *
        ∫ p, f p ∂((Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : B => Q.Dy.dx)) := by
  have := Q.Dy.haar
  let H := ArtinGaloisProofs.LocalRankinSelbergIntegrals.rowBlockDiagonalGL l h
  let E := (ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMulHomeomorph H).prodCongr (Homeomorph.refl (B → Q.y.K))
  have hv := ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx Q.Dy H
  have hm : ((Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : B => Q.Dy.dx)).map E =
      ENNReal.ofReal ‖H.val.det‖⁻¹ •
        ((Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : B => Q.Dy.dx)) := by
    rw [show (E : _ → _) = Prod.map (fun v => v ᵥ* H.val) id from rfl,
      ← Measure.map_prod_map _ _ (show Measurable fun v : Fin l × Fin r → Q.y.K => v ᵥ* H.val from
        (ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMulHomeomorph H).continuous.measurable) measurable_id, Measure.map_id]
    rw [show (Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).map (fun v => v ᵥ* H.val) = _ from hv,
      Measure.prod_smul_left]
  have hi := E.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := (Measure.pi fun _ : Fin l × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : B => Q.Dy.dx)) f
  rw [show (E.toMeasurableEquiv : _ → _) = E from rfl, hm, integral_smul_measure] at hi
  have e : ∀ p, E p = (fun c => ((fun d => p.1 (c.1, d)) ᵥ* h.val) c.2, p.2) := fun p =>
    Prod.ext (ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMul_rowBlockDiagonal l h.val p.1) rfl
  simp only [e] at hi
  rw [← hi, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  simp [H, ArtinGaloisProofs.LocalRankinSelbergIntegrals.rowBlockDiagonalGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, ArtinGaloisProofs.LocalRankinSelbergIntegrals.det_rowBlockDiagonal]

theorem weight {n r : ℕ} (hr : r < n) (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    ((t ^ 2 * u : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) * (((t ^ (n - r - 1))⁻¹ : ℝ) : ℂ) =
      (u : ℂ) ^ (((n : ℂ) - r - 1) / 2) := by
  have hl : (((n - r - 1 : ℕ) : ℂ)) = (n : ℂ) - r - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : ((t ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) = (t : ℂ) ^ (n - r - 1) := by
    rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le ht.le, ← Complex.cpow_add _ _ t0, add_halves, ← hl,
      Complex.cpow_natCast]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hu, e, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp

theorem Fa_up_mul {n r : ℕ} (hr : r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (h : Q.y.G r)
    (a : Matrix (Fin r) (Fin r) Q.x.K) (xr : Fin r → Q.y.K) :
    Q.InertPartialOrbitalIntegral n r Φ (Q.up h.val * a) xr = Q.InertPartialOrbitalIntegral n r Φ a (xr ᵥ* h.val) := by
  let K : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K) → ℂ := fun p =>
    Φ (Q.act (Q.sX n r (fun i => if hi : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, hi⟩, c)) else xr ᵥ* h.val))
      (Q.lrU n r p.2 * Q.ul n a)) *
    conj ((Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
  have hd : ‖(Q.up h.val * a).det‖ = ‖h.val.det‖ ^ 2 * ‖a.det‖ := by
    rw [Matrix.det_mul, norm_mul, QL.up, ← ArtinGaloisProofs.InertUnramifiedVector.norm_e Q, RingHom.map_det, RingHom.mapMatrix_apply]
  have hp : ∀ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K),
      Φ (Q.act (Q.sX n r (fun i => if hi : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, hi⟩, c)) else xr))
        (Q.lrU n r p.2 * Q.ul n (Q.up h.val * a))) *
      conj ((Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ)) =
      K (fun c => ((fun d => p.1 (c.1, d)) ᵥ* h.val) c.2, p.2) := fun p => by
    simp only [K]
    rw [upperLeftEmbedding_mul₂ Q hr.le, ← Matrix.mul_assoc, lrU_mul_ul_comm, Matrix.mul_assoc, act_mul, act_sX_ul_up Q hr.le]
    congr 4
    funext i
    split_ifs <;> rfl
  have ht : 0 < ‖h.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero h)
  unfold QL.InertPartialOrbitalIntegral
  rw [integral_congr_ae (Filter.Eventually.of_forall hp), prod_row Q h K, hd, ← mul_assoc,
    weight hr _ _ ht (norm_nonneg _)]

end ArtinGaloisProofs.RowSubstitution

theorem ArtinGalois.EllipticWhittakerLocal.orbitalFamilyEquivarianceAllFields_holds : ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyEquivarianceAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyEquivarianceAllFields ArtinGalois.EllipticWhittakerLocal.OrbitalFamilyEquivariance
  intro F k _ _ _ _ _ G m r' hm Q ω Φ _ h a xr
  exact ArtinGaloisProofs.RowSubstitution.Fa_up_mul Q (by omega) Φ h a xr
