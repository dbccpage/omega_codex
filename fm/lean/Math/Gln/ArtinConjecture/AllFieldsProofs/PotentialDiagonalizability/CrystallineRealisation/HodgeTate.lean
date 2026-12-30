import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix
open scoped TensorProduct Classical
namespace ArtinAllFieldsProofs.HodgeTateCrystallineRealisation
noncomputable section
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hasHT_of_datum (hB : T.BdRPlusProperties p) (𝒦 : PadicCoeffField p) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (ϖ : OE E)
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E'))
    [FiniteDimensional ℚ_[p] E'] (hg : ArtinAllFieldsProofs.PotentialDiagonalisability.GalOnK 𝒦 ϖ δ H ρ)
    (γ : Γ p) (σ : Sg E) (hσ : ∀ a : E, γ (σ a) = a) :
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ)) := by
  obtain ⟨t, ht, htσ, -⟩ := hB.t
  rw [← coe_algClosureToBdRPlus] at htσ
  have t0 : t ≠ 0 := ht.ne_zero_iff.2 xB_ne_zero
  obtain ⟨u, hu⟩ := ht
  have hA := integers_isCoefficientRing E'
  obtain ⟨U, hU, hUf⟩ := open_fix E'
  let τ : Sg E' := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E'.val
  have hτ : τ.comp (IntermediateField.inclusion h) = σ := AlgHom.ext fun a => γ.symm_apply_eq.2 (hσ a).symm
  have hD : (Del lam (inc h)).map (piD τ) = diagonal fun l => xiBdRPlus p ^ lam σ l := by
    rw [Del, diagonal_map (map_zero _)]
    congr 1; ext l
    simp [deRhamProj_coeffInclusion, hτ, deRhamProj_embeddingIdempotent, deRhamProj_xi]
  let N := δ.M.val.map (piD τ) * diagonal fun l => u.val ^ lam σ l
  have hN : (δ.M.val * Del lam (inc h)).map (piD τ) = N * diagonal fun l => t ^ lam σ l := by
    rw [Matrix.map_mul, hD, Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [← mul_pow, mul_comm u.val, hu]
  have hcont : Continuous (MulAut.conj γ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine hasHT_of_invariant_columns γ hg.op (isRepL_of hg.op hg.hom hg.cont).2.1 hU
    (fun v hv g _ => Matrix.ext fun i j => hUf v hv _ ((ρ g).val i j).2.1)
    (H' := H ⊓ U.comap (MulAut.conj γ).toMonoidHom) (hg.op.inter (hU.preimage hcont)) inf_le_left
    (N.map (thD p)) (IsUnit.map (thD p).mapMatrix ((δ.M.isUnit.map (piD τ).mapMatrix).mul ?_)) _ fun g hgH l => ?_
  · rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.prod_iff.2 fun l _ => u.isUnit.pow _
  have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp τ = τ := AlgHom.ext fun a => by
    have := hUf _ (show γ * g * γ⁻¹ ∈ U from hgH.2) a a.2
    exact γ.eq_symm_apply.2 this
  have e2 : ∀ y, piD τ (gD _ g y) = σDp g (piD τ y) := fun y => by
    conv_lhs => rw [← e1, deRhamProj_galois]
  have e3 : (ρ g).val.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ.M.val * Del lam (inc h)).map (gD _ g) =
      δ.M.val * Del lam (inc h) := by
    rw [← δ.lat, Matrix.map_mul, hg.fixγ g hgH.1, ← Matrix.mul_assoc, ← coe_bmaxToDeRham_eq_iota hA]
    have a1 : ∀ y, io hA ((mσ _ g).B y) = gD _ g (io hA y) := fun y => io_naturality hA hA _ _ y
    refine congrArg (· * δ.γ.val) ?_
    conv_rhs => rw [← hg.inv g hgH.1, Matrix.map_mul]
    exact congrArg₂ (· * ·) (Matrix.ext fun i j => (io_rB_eq_rD hA _).symm) (Matrix.ext fun i j => (a1 _).symm)
  have e4 := congrArg (·.map (piD τ)) e3
  simp only [hN] at e4
  have e7 : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (gD _ g)).map (piD τ) = (X.map (piD τ)).map (σDp g) :=
    fun X => Matrix.ext fun i j => e2 _
  rw [Matrix.map_mul, e7, hN, Matrix.map_mul, ← Matrix.mul_assoc, diagonal_map (map_zero _)] at e4
  ext i
  have e5 := congrFun (congrFun e4 i) l
  rw [mul_diagonal, mul_diagonal, map_pow, htσ, mul_pow, ← mul_assoc] at e5
  have e6 := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ t0) e5)
  simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois, RingHom.comp_apply,
    deRhamProj_coeff] at e6
  rw [mul_comm] at e6
  simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact e6

theorem realCrys (𝒦 : PadicCoeffField p) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (ϖ : OE E)
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E'))
    [hE : FiniteDimensional ℚ_[p] E'] (hg : ArtinAllFieldsProofs.PotentialDiagonalisability.GalOnK 𝒦 ϖ δ H ρ) : Crys H (toL ρ) :=
  (PadicHodge.W.crysMax n E' H ρ hE (isRepL_of hg.op hg.hom hg.cont)).2
    ⟨E', le_rfl, δ.P, δ.Q, δ.c, 0, hE, δ.PQ, fun g hh => by rw [pow_zero, one_smul]; exact hg.inv g hh⟩

end
end ArtinAllFieldsProofs.HodgeTateCrystallineRealisation
