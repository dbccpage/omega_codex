import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GaloisTwistOfDatum
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime]

theorem gDat {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (hA : Coef p A) {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) (g : Γ p)
    (hA0 : δ.A0.val.map (mσ A g).B = δ.A0.val) (hγ : δ.γ.val.map (gD A g) = δ.γ.val)
    (V : GL (Fin n) (BdRPlusWithCoefficients p A)) (hV : V.val * (Del lam o).map (gD A g) = Del lam o) :
    ∃ δ' : Dat lam o, δ'.P = δ.P.map (mσ A g).B ∧ δ'.A0 = δ.A0 ∧ δ'.γ = δ.γ := by
  have hc := PadicHodge.coord A hA
  have hM := PadicHodge.max A hA
  have hD := PadicHodge.drs A hA
  set u : BmaxPlusWithCoefficients p A := (rB p A) ((aR p A) (cyclotomicCharacterUnits₃ A g).val) with hu
  set w : BmaxPlusWithCoefficients p A := (rB p A) ((aR p A) (cyclotomicCharacterUnits₃ A g)⁻¹.val) with hw
  have huw : u * w = 1 := by
    rw [hu, hw, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hPQ : δ.P.map (mσ A g).B * (w ^ δ.c • δ.Q.map (mσ A g).B) = tB p A ^ δ.c • 1 := by
    have e := congrArg (·.map (mσ A g).B) δ.PQ
    simp only [Matrix.map_mul, map_smul_one, map_pow, σ_t hc hM,
      Matrix.map_one _ (map_zero _) (map_one _)] at e
    rw [Matrix.mul_smul, e, smul_smul, ← mul_pow]
    congr 1; congr 1
    linear_combination (tB p A) * huw
  have hphi : (δ.P.map (mσ A g).B).map (mφ p A).B = δ.P.map (mσ A g).B * δ.A0.val := by
    have e := congrArg (·.map (mσ A g).B) δ.phi
    simp only [Matrix.map_mul, Matrix.map_map, hA0] at e
    rw [Matrix.map_map, ← e]
    congr 1; funext y; exact (σB_φB g y).symm
  have hDel : (Del lam o).map (gD A g) = V⁻¹.val * Del lam o := by
    conv_rhs => rw [← hV]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hlat : (δ.P.map (mσ A g).B).map (iota p A) * δ.γ.val =
      (Matrix.GeneralLinearGroup.map (gD A g) δ.M * V⁻¹).val * Del lam o := by
    have e := congrArg (·.map (gD A g)) δ.lat
    simp only [Matrix.map_mul, Matrix.map_map, hγ, hDel] at e
    have h1 : (iota p A ∘ (mσ A g).B) = (gD A g ∘ iota p A) := funext fun y => hD.iota_σ g y
    rw [Matrix.map_map, Units.val_mul, Matrix.mul_assoc, h1, e]
    rfl
  exact ⟨⟨δ.P.map (mσ A g).B, w ^ δ.c • δ.Q.map (mσ A g).B, δ.c, hPQ, δ.A0, hphi, δ.sm, δ.γ,
    Matrix.GeneralLinearGroup.map (gD A g) δ.M * V⁻¹, hlat⟩, rfl, rfl, rfl⟩

end ArtinAllFieldsProofs.GaloisTwistOfDatum
