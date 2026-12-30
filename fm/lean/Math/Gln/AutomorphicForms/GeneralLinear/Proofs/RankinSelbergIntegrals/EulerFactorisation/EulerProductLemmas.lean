import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem emb_uni {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (y : GL (Fin n) A) (h : Uni y) :
    Uni (emb ι y) := by
  intro a b hab
  have e : (emb ι y).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (y.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl
  rw [e, h a b hab, Matrix.one_apply, Matrix.one_apply]; simp

theorem inv_diagonal_eq_diagonal_inv₂ {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl

theorem diagonalGL_conj_unipotent {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) (t : Fin n → Rˣ) (y : GL (Fin n) R) (hy : IsUnipotentTrivialColumns₂ 0 y) :
    IsUnipotentTrivialColumns₂ 0 (dg t * y * (dg t)⁻¹) := by
  have := hm.dg.2.2.2 0 t⁻¹ y hy
  rwa [← inv_diagonal_eq_diagonal_inv₂, inv_inv] at this

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem unipotentInvariant_diagonalGL_translate (hm : MatApi (Ad k) m) (H : G k m → ℂ) (hH : IsInvariantUnipotentTrivialColumns 0 H) (t : Fin m → (Ad k)ˣ) :
    IsInvariantUnipotentTrivialColumns 0 (fun g => H (dg t * g)) := by
  intro y g hy
  have := hH (dg t * y * (dg t)⁻¹) (dg t * g) (diagonalGL_conj_unipotent hm t y hy)
  show H (dg t * (y * g)) = H (dg t * g)
  rw [← this]; congr 1; group

theorem ideleLogNorm_one₄ (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logNormDet_eq_zero_of_unipotentStep (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) m) (y : G k m) (hy : IsUnipotentTrivialColumns₂ 0 y) : lnd y = 0 := by
  have h1 : Uni y := (hm.z0 y).2.1.2 hy
  unfold lnd
  rw [(hm.z0 y).2.2.2.2.2.2 h1, ideleLogNorm_one₄ hl]

theorem norm_unif (hb : AdeleComponentProperties k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by
  have := ((hb.nrm v ϖ.val).2.1 1).1 h
  rw [this, _root_.zpow_neg, zpow_one]

theorem logNormDet_embedding (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hl : IdeleLogNormProperties k) (v : Pl k) (hq : 0 < q v) (ϖ : (v.adicCompletion k)ˣ)
    (h : Unif v ϖ) (l : Fin m → ℤ) :
    lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k m) = -((∑ j, l j : ℤ) : ℝ) * Real.log (q v) := by
  set d : GL (Fin m) (v.adicCompletion k) := dg fun j => ϖ ^ l j with hd
  have key : ∀ (R' : Type) [CommRing R'] (f : Ad k →+* R') (g : G k m),
      f (GeneralLinearGroup.det g).val = (GeneralLinearGroup.map f g).val.det := by
    intro R' _ f g
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl
  unfold lnd
  rw [hl.fin _ {v}, Finset.sum_singleton]
  · rw [key _ (pv v)]
    have e : GeneralLinearGroup.map (pv v) (finitePlaceEmbedding v d : G k m) = d := (hc.jF v d).2.1
    rw [e, hd]
    have e2 : (dg fun j => ϖ ^ l j : GL (Fin m) (v.adicCompletion k)).val = diagonal fun j => ((ϖ ^ l j : (v.adicCompletion k)ˣ) : v.adicCompletion k) := rfl
    rw [e2, det_diagonal, norm_prod]
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif hb v ϖ h]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ (inv_ne_zero hq.ne'))]
    simp only [Real.log_zpow, Real.log_inv]
    push_cast
    rw [← Finset.sum_mul]; ring
  · rw [key _ pinf]
    have e : GeneralLinearGroup.map pinf (finitePlaceEmbedding v d : G k m) = 1 := (hc.jF v d).1
    rw [e]; simp
  · intro w hw
    rw [key _ (pv w)]
    have e : GeneralLinearGroup.map (pv w) (finitePlaceEmbedding v d : G k m) = 1 := (hc.jF v d).2.2 w (by simpa using hw)
    rw [e]; simp
end

end GeneralLinearForms.Proofs₂.IntegralEulerProduct
