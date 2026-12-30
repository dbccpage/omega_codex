import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.ExponentUniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithFormComponentLift
open Matrix Finset

theorem diag_perm {R : Type} [CommRing R] {n : ℕ} (A C : Matrix (Fin n) (Fin n) R) (f : Fin n → R)
    (π : Equiv.Perm (Fin n)) :
    A * diagonal f * C = A.submatrix id π * diagonal (f ∘ π) * C.submatrix π id := by
  ext i k
  simp only [mul_apply, diagonal_apply, submatrix_apply, id, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (Equiv.sum_comp π fun m => A i m * f m * C m k).symm

theorem perm_unit {R : Type} [CommRing R] {n : ℕ} (U : GL (Fin n) R) (π : Equiv.Perm (Fin n)) :
    ∃ U' : GL (Fin n) R, U'.val = U.val.submatrix id π := by
  refine ⟨⟨U.val.submatrix id π, U⁻¹.val.submatrix π id, ?_, ?_⟩, rfl⟩
  · rw [← submatrix_mul _ _ _ _ _ π.bijective, Units.mul_inv, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp only [Units.inv_mul, submatrix_one_equiv]

theorem perm_unit' {R : Type} [CommRing R] {n : ℕ} (V : GL (Fin n) R) (π : Equiv.Perm (Fin n)) :
    ∃ V' : GL (Fin n) R, V'.val = V.val.submatrix π id := by
  refine ⟨⟨V.val.submatrix π id, V⁻¹.val.submatrix id π, ?_, ?_⟩, rfl⟩
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp only [Units.mul_inv, submatrix_one_equiv]
  · rw [← submatrix_mul _ _ _ _ _ π.bijective, Units.inv_mul, submatrix_id_id]

theorem smith_exp {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] {d : R}
    (hnf : ∀ x : R, x ≠ 0 → ∃ (k : ℕ) (u : Rˣ), x = d ^ k * u) {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : M.det ≠ 0) :
    ∃ (U V : GL (Fin n) R) (μ : Fin n → ℕ), Antitone μ ∧ M = U.val * diagonal (fun l => d ^ μ l) * V.val := by
  obtain ⟨U, V, e, he⟩ := DeRhamReciprocity.FlagRescalingStatements.smithV_holds R n M
  have e0 : ∀ l, e l ≠ 0 := by
    intro l hl; apply hM
    rw [he, det_mul, det_mul, det_diagonal, prod_eq_zero (mem_univ l) hl, mul_zero, zero_mul]
  choose k u hku using fun l => hnf (e l) (e0 l)
  let D : GL (Fin n) R := ⟨diagonal fun l => (u l).val, diagonal fun l => (u l)⁻¹.val, by simp, by simp⟩
  let π := Tuple.sort (fun l => -(k l : ℤ))
  have hπ : Monotone ((fun l => -(k l : ℤ)) ∘ π) := Tuple.monotone_sort _
  obtain ⟨U', hU'⟩ := perm_unit (U * D) π
  obtain ⟨V', hV'⟩ := perm_unit' V π
  refine ⟨U', V', k ∘ π, fun x y hxy => by have := hπ hxy; simp only [Function.comp_apply] at this; show k (π y) ≤ k (π x); omega, ?_⟩
  have hd : diagonal e = diagonal (fun l => (u l).val) * diagonal (fun l => d ^ k l) := by
    rw [diagonal_mul_diagonal]; congr 1; funext l; rw [hku, mul_comm]
  rw [he, hd, ← Matrix.mul_assoc, show U.val * diagonal (fun l => (u l).val) = (U * D).val from rfl,
    diag_perm _ _ _ π, hU', hV']
  rfl

theorem smith_tau {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] {d : R}
    (hnf : ∀ x : R, x ≠ 0 → ∃ (k : ℕ) (u : Rˣ), x = d ^ k * u) {n : ℕ} (ι : R →+* PadicHodge.BdRPlus p) (w : (PadicHodge.BdRPlus p)ˣ)
    (hd : ι d = PadicHodge.G.xiBdRPlus p * w.val) (𝒜τ : Matrix (Fin n) (Fin n) R) (lam : Fin n → ℕ) (hl : Antitone lam)
    (M0 M0' : GL (Fin n) (PadicHodge.BdRPlus p))
    (e1 : 𝒜τ.map ι = M0.val * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ lam l) * M0'.val) :
    ∃ P Q : GL (Fin n) R, 𝒜τ = P.val * diagonal (fun l => d ^ lam l) * Q.val := by
  have uM : ∀ K : GL (Fin n) (PadicHodge.BdRPlus p), IsUnit K.val.det := fun K => (Matrix.isUnit_iff_isUnit_det _).1 K.isUnit
  have hdet : 𝒜τ.det ≠ 0 := by
    intro h0
    have h1 := congrArg ι h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e1, det_mul, det_mul, det_diagonal, map_zero] at h1
    exact mul_ne_zero (mul_ne_zero (uM M0).ne_zero
      (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ PadicHodge.G.xB_ne_zero)) (uM M0').ne_zero h1
  obtain ⟨U, V, μ, hμ, hUV⟩ := smith_exp hnf 𝒜τ hdet
  suffices eμ : μ = lam by subst eμ; exact ⟨U, V, hUV⟩
  obtain ⟨Dw, hDw⟩ : ∃ D : GL (Fin n) (PadicHodge.BdRPlus p), D.val = diagonal fun l => (w : PadicHodge.BdRPlus p) ^ μ l :=
    ⟨⟨diagonal fun l => (w : PadicHodge.BdRPlus p) ^ μ l, diagonal fun l => ((w⁻¹ : (PadicHodge.BdRPlus p)ˣ) : PadicHodge.BdRPlus p) ^ μ l, by
        rw [diagonal_mul_diagonal]; simp [← mul_pow], by
        rw [diagonal_mul_diagonal]; simp [← mul_pow]⟩, rfl⟩
  obtain ⟨Ui, hUi⟩ : ∃ Ui : GL (Fin n) (PadicHodge.BdRPlus p), Ui.val = U.val.map ι :=
    ⟨Matrix.GeneralLinearGroup.map ι U, rfl⟩
  obtain ⟨Vi, hVi⟩ : ∃ Vi : GL (Fin n) (PadicHodge.BdRPlus p), Vi.val = V.val.map ι :=
    ⟨Matrix.GeneralLinearGroup.map ι V, rfl⟩
  have e2 : (Ui * Dw).val * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ μ l) * Vi.val =
      M0.val * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ lam l) * M0'.val := by
    rw [← e1, hUV, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), Units.val_mul, hDw, hUi, hVi]
    simp only [map_pow, hd, mul_pow]
    rw [show (diagonal fun m => PadicHodge.G.xiBdRPlus p ^ μ m * (w : PadicHodge.BdRPlus p) ^ μ m) =
        diagonal (fun l => (w : PadicHodge.BdRPlus p) ^ μ l) * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ μ l) by
      rw [diagonal_mul_diagonal]; congr 1; funext l; ring]
    simp only [Matrix.mul_assoc]
  have e3 : diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ μ l) =
      ((Ui * Dw)⁻¹ * M0).val * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ lam l) * (M0' * Vi⁻¹).val := by
    calc diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ μ l)
        = (Ui * Dw)⁻¹.val * ((Ui * Dw).val * diagonal (fun l => PadicHodge.G.xiBdRPlus p ^ μ l) * Vi.val) * Vi⁻¹.val := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = _ := by
          rw [e2]
          simp only [Units.val_mul, Matrix.mul_assoc]
  exact exp_unique PadicHodge.G.xB_ne_zero PadicHodge.G.prime_xB.not_isUnit hμ hl _ _ e3

end ArtinAllFieldsProofs.SmithFormComponentLift
