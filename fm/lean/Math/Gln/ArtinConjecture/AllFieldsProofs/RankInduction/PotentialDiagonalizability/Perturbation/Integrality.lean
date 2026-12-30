import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.GaloisTwist
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumIntegrality.IntegralityKey
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumIntegrality.MatrixIdentity
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumIntegrality.Lemmas
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_congruent_one_mul_map_eq (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat (liftLam lam) o) (h : ℕ) :
    ∃ s : ℕ, ∀ (H : Subgroup (Γ p)), Rational B.𝒦 B.M ϖ δ H → ∀ (δ' : Dat (liftLam lam) o) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), δ'.A0 = δ.A0 →
      (∀ i j, IsPowMultipleOfAmax p A s (X i j)) →
      (tB p A ^ h • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) + X) * δ'.P = tB p A ^ h • δ.P →
      (∀ g ∈ H, δ'.γ.val.map (gD A g) = δ'.γ.val) → ∀ g ∈ H, ∃ r : GL (Fin n) A,
        (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ'.P.map (mσ A g).B = δ'.P := by
  have hM : T.AmaxCoefficientProperties p A := PadicHodge.max A hA
  obtain ⟨c₀, hc₀⟩ := hM.fs3 h
  refine ⟨1 + c₀, ?_⟩
  intro H hR δ' X hA0 hX hrel hγ g hg
  have hg𝒦 : g ∈ B.𝒦.fixingSubgroup := hR.le hg
  have hA0' : δ'.A0.val.map (mσ A g).B = δ'.A0.val := by rw [hA0]; exact hR.fixA0 g hg𝒦
  obtain ⟨c, c', k, hcc, hPc⟩ := l6Twist B lam hA δ' g hg𝒦 hA0' (hγ g hg)
  obtain ⟨r, hr1, hrP⟩ := hR.res g hg
  obtain ⟨U, U', hσt, hU, hUm, hU'm⟩ := ArtinAllFieldsProofs.MatrixIdentityNearUnits.gal_t hM g h
  have hpu : ∀ j : ℕ, IsUnit ((p : BmaxPlusWithCoefficients p A) ^ j) := fun j => IsUnit.pow j (isUnit_p_bmaxPlus (p := p) (A := A))
  have h1 : c.map ((rB p A).comp (aR p A)) * c'.map ((rB p A).comp (aR p A)) =
      (p : BmaxPlusWithCoefficients p A) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) := by
    rw [← Matrix.map_mul, hcc, ArtinAllFieldsProofs.MatrixIdentityNearUnits.map_smul_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨v, hv⟩ : ∃ v : BmaxPlusWithCoefficients p A, v * (p : BmaxPlusWithCoefficients p A) ^ (2 * k) = 1 :=
    ⟨((hpu (2 * k)).unit⁻¹ : (BmaxPlusWithCoefficients p A)ˣ), (hpu (2 * k)).val_inv_mul⟩
  have h2 : c.map ((rB p A).comp (aR p A)) * (v • c'.map ((rB p A).comp (aR p A))) = 1 := by
    rw [Matrix.mul_smul, h1, smul_smul, hv, one_smul]
  have h3 := mul_eq_one_comm.mp h2
  have h4 : c'.map ((rB p A).comp (aR p A)) * c.map ((rB p A).comp (aR p A)) =
      (p : BmaxPlusWithCoefficients p A) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) := by
    have e := congrArg (((p : BmaxPlusWithCoefficients p A) ^ (2 * k)) • ·) h3
    simp only [Matrix.smul_mul, smul_smul, mul_comm _ v, hv, one_smul] at e
    exact e
  have hK : (p : BmaxPlusWithCoefficients p A) ^ k • δ'.P.map (mσ A g).B = c'.map ((rB p A).comp (aR p A)) * δ'.P := by
    have e := congrArg (c'.map ((rB p A).comp (aR p A)) * ·) hPc
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.one_mul] at e
    rw [two_mul, pow_add, ← smul_smul] at e
    exact ((hpu k).smul_left_cancel.mp e).symm
  have hg' := ArtinAllFieldsProofs.MatrixIdentityNearUnits.map_rel (mσ A g).B (tB p A ^ h) X δ.P δ'.P hrel
  rw [hσt] at hg'
  have hinv : ((r⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).map ((rB p A).comp (aR p A)) *
      (r : Matrix (Fin n) (Fin n) A).map ((rB p A).comp (aR p A)) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hstar := ArtinAllFieldsProofs.MatrixIdentityNearUnits.star (tB p A ^ h) U ((p : BmaxPlusWithCoefficients p A) ^ k) X (X.map (mσ A g).B) δ.P δ'.P
    (δ.P.map (mσ A g).B) (δ'.P.map (mσ A g).B) ((r : Matrix (Fin n) (Fin n) A).map ((rB p A).comp (aR p A)))
    (((r⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).map ((rB p A).comp (aR p A)))
    (c'.map ((rB p A).comp (aR p A))) hrel hg' hrP hK hinv
    (ArtinAllFieldsProofs.MatrixIdentityNearUnits.cancel_right hM δ'.P δ'.Q δ'.c δ'.PQ)
  obtain ⟨d, hd, hdR⟩ := ArtinAllFieldsProofs.MatrixIdentityNearUnits.integral hc₀ U U' hU hU'm hUm
    ((r⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) c' X (X.map (mσ A g).B) hX
    (fun i j => ArtinAllFieldsProofs.MatrixIdentityNearUnits.small_galois g (hX i j)) k hstar
  obtain ⟨r', hr'd, hdr', hr'r⟩ := ArtinAllFieldsProofs.MatrixIdentityNearUnits.unit_near (p : A) hA.2 (r : Matrix (Fin n) (Fin n) A)
    ((r⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) d (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hdR
  refine ⟨⟨r', d, hr'd, hdr'⟩, fun i j => ?_, ?_⟩
  · have hϖp : o ϖ ∣ (p : A) := by
      have := map_dvd o (ArtinAllFieldsProofs.MatrixIdentityNearUnits.unif_dvd_p hE.unif)
      rwa [map_natCast] at this
    have e : (r' - 1) i j = (r' - (r : Matrix (Fin n) (Fin n) A)) i j + ((r : Matrix (Fin n) (Fin n) A) - 1) i j := by
      simp only [Matrix.sub_apply]; ring
    show o ϖ ∣ (r' - 1) i j
    rw [e]
    exact dvd_add (hϖp.trans (hr'r i j)) (hr1 i j)
  ·
    have hgP : δ'.P.map (mσ A g).B = d.map ((rB p A).comp (aR p A)) * δ'.P := by
      rw [hd, ArtinAllFieldsProofs.MatrixIdentityNearUnits.map_smul_pow, Matrix.smul_mul] at hK
      exact (hpu k).smul_left_cancel.mp hK
    show r'.map ((rB p A).comp (aR p A)) * δ'.P.map (mσ A g).B = δ'.P
    rw [hgP, ← Matrix.mul_assoc, ← Matrix.map_mul, hr'd, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end ArtinAllFieldsProofs.PotentialDiagonalisability
