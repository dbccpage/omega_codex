import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ModulusCharacterTriangular
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] {n : ℕ}

theorem diagonalUnit_val₉ (t : Fin n → Kˣ) : (dg t).val = diagonal fun i => (t i).val := rfl
theorem diagonalUnit_inv_val₃ (t : Fin n → Kˣ) : ((dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl

theorem uni_mul (hm : MatApi K n) {y y' : GL (Fin n) K} (h : Uni y) (h' : Uni y') : Uni (y * y') :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ (((hm.z0 _).2.1).1 h) (((hm.z0 _).2.1).1 h'))

theorem uni_inv (hm : MatApi K n) {y : GL (Fin n) K} (h : Uni y) : Uni y⁻¹ :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.2 _ (((hm.z0 _).2.1).1 h))

theorem uni_conj (t : Fin n → Kˣ) {y : GL (Fin n) K} (h : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hab
  simp only [Units.val_mul, diagonalUnit_val₉, diagonalUnit_inv_val₃, mul_diagonal, diagonal_mul]
  rw [h a b hab]
  split_ifs with e
  · subst e; simp
  · simp

theorem diag_entry (t t' : Fin n → Kˣ) {u : GL (Fin n) K} (h : Uni u) (i : Fin n) :
    ((dg t')⁻¹ * u * dg t).val i i = ((t' i)⁻¹).val * (t i).val := by
  simp only [Units.val_mul, diagonalUnit_val₉, diagonalUnit_inv_val₃, mul_diagonal, diagonal_mul]
  rw [h i i le_rfl]; simp

theorem norm_le (hm : MatApi K n) (J : Subgroup (GL (Fin n) K)) (hJ : ∀ κ ∈ J, HasEntriesBoundedBy 1 κ)
    {y y' κ κ' : GL (Fin n) K} {t t' : Fin n → Kˣ} (hy : Uni y) (hy' : Uni y') (hκ : κ ∈ J) (hκ' : κ' ∈ J)
    (e : y * dg t * κ = y' * dg t' * κ') (i : Fin n) : ‖(t i).val‖ ≤ ‖(t' i).val‖ := by
  have hc : κ' * κ⁻¹ = (dg t')⁻¹ * (y'⁻¹ * y) * dg t := by
    have h0 : y * dg t = y' * dg t' * κ' * κ⁻¹ := by rw [← e]; group
    calc κ' * κ⁻¹ = (dg t')⁻¹ * y'⁻¹ * (y' * dg t' * κ' * κ⁻¹) := by group
      _ = _ := by rw [← h0]; group
  have h1 := (hJ _ (J.mul_mem hκ' (J.inv_mem hκ)) i i).1
  rw [hc, diag_entry t t' (uni_mul hm (uni_inv hm hy') hy) i] at h1
  rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv] at h1
  have hp : 0 < ‖(t' i).val‖ := norm_pos_iff.2 (t' i).ne_zero
  rwa [inv_mul_le_iff₀ hp, mul_one] at h1

theorem torusModulus_congr {t t' : Fin n → Kˣ} (h : ∀ i, ‖(t i).val‖ = ‖(t' i).val‖) : dh t = dh t' := by
  unfold dh
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

theorem torusModulus_pos (t : Fin n → Kˣ) : 0 < dh t :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (t i).ne_zero) _

theorem torusModulus_mul (t t' : Fin n → Kˣ) : dh (t * t') = dh t * dh t' := by
  unfold dh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem torusModulus_eq_of_iwasawa_eq (hm : MatApi K n) (J : Subgroup (GL (Fin n) K)) (hJ : ∀ κ ∈ J, HasEntriesBoundedBy 1 κ)
    {y y' κ κ' : GL (Fin n) K} {t t' : Fin n → Kˣ} (hy : Uni y) (hy' : Uni y') (hκ : κ ∈ J) (hκ' : κ' ∈ J)
    (e : y * dg t * κ = y' * dg t' * κ') : dh t = dh t' :=
  torusModulus_congr fun i => le_antisymm (norm_le hm J hJ hy hy' hκ hκ' e i) (norm_le hm J hJ hy' hy hκ' hκ e.symm i)

theorem rules (hm : MatApi K n) (J : Subgroup (GL (Fin n) K))
    (hdec : ∀ g : GL (Fin n) K, ∃ y t κ, Uni y ∧ κ ∈ J ∧ g = y * dg t * κ)
    (D : GL (Fin n) K → ℝ) (hD : IsIwasawaHalfModulus J D) (g : GL (Fin n) K) :
    0 < D g ∧ (∀ κ ∈ J, D (g * κ) = D g) ∧
      ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ), Uni y → D (y * dg t * g) = dh t * D g := by
  obtain ⟨y', t', κ', hy', hκ', rfl⟩ := hdec g
  have e0 := hD.2 y' t' κ' hκ' hy'
  refine ⟨e0 ▸ torusModulus_pos t', fun κ hκ => ?_, fun y t hy => ?_⟩
  · rw [e0, mul_assoc]
    exact hD.2 y' t' _ (J.mul_mem hκ' hκ) hy'
  · have e1 : y * dg t * (y' * dg t' * κ') = (y * (dg t * y' * (dg t)⁻¹)) * dg (t * t') * κ' := by
      rw [hm.dg.1]; group
    rw [e1, e0, hD.2 _ _ κ' hκ' (uni_mul hm hy (uni_conj t hy')), torusModulus_mul]

end GeneralLinearForms.GodementJacquet.ModulusCharacterTriangular
