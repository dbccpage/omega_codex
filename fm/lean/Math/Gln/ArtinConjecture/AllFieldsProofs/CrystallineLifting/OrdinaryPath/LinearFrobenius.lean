import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

section
variable {N : ℕ}

theorem map_alg_mul (T : EichlerShimuraIwahori.BQ p →ₐ[PadicHodge.Qp p] EichlerShimuraIwahori.BQ p) (M M' : Matrix (Fin N) (Fin N) (EichlerShimuraIwahori.BQ p)) :
    (M * M').map T = M.map T * M'.map T :=
  Matrix.map_mul (f := T.toRingHom)

theorem map_alg_fix (T : EichlerShimuraIwahori.BQ p →ₐ[PadicHodge.Qp p] EichlerShimuraIwahori.BQ p) (M : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) :
    (M.map (algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p))).map T = M.map (algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p)) := by
  ext i j
  simp only [Matrix.map_apply]
  exact T.commutes _

theorem map_gl_mul_inv {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (X : GL (Fin N) R) :
    X.val.map ι * (X⁻¹ : GL (Fin N) R).val.map ι = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ι) (map_one ι)]

theorem frobeniusMatrix_conj₂ {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p N} {f : ℕ} {A : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)}
    (X : GL (Fin N) (PadicAlgCl p)) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H (fun g => X⁻¹ * ρ g * X) f A := by
  obtain ⟨W, hW, h2⟩ := h
  let ι := algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p)
  let Y : GL (Fin N) (EichlerShimuraIwahori.BQ p) := Units.map (RingHom.mapMatrix ι).toMonoidHom X⁻¹
  have hY : (Y : Matrix (Fin N) (Fin N) (EichlerShimuraIwahori.BQ p)) = (X⁻¹ : GL (Fin N) (PadicAlgCl p)).val.map ι := rfl
  have hXY : X.val.map ι * (Y : Matrix (Fin N) (Fin N) (EichlerShimuraIwahori.BQ p)) = 1 := by rw [hY]; exact map_gl_mul_inv ι X
  refine ⟨Y * W, fun g hg => ?_, ?_⟩
  · have e := hW g hg
    unfold PadicHodge.act at e ⊢
    change (X⁻¹ * ρ g * X).val.map ι * (Y.val * W.val).map (PadicHodge.algClosureTensorMap (PadicHodge.σB g)) = Y.val * W.val
    change (ρ g).val.map ι * W.val.map (PadicHodge.algClosureTensorMap (PadicHodge.σB g)) = W.val at e
    rw [map_alg_mul, hY, map_alg_fix, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    rw [← hY, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (X.val.map ι), hXY, Matrix.one_mul, e]
  · rw [← AlgHom.coe_pow] at h2 ⊢
    change (Y.val * W.val).map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ f) = Y.val * W.val * A.map ι
    change W.val.map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ f) = W.val * A.map ι at h2
    rw [map_alg_mul, hY, map_alg_fix, h2, Matrix.mul_assoc]

theorem frobeniusMatrix_pow {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p N} {f : ℕ} {A : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (k : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ (f * k) (A ^ k) := by
  obtain ⟨W, hW, h2⟩ := h
  let ι := algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p)
  refine ⟨W, hW, ?_⟩
  rw [← AlgHom.coe_pow] at h2 ⊢
  change W.val.map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ f) = W.val * A.map ι at h2
  change W.val.map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ (f * k)) = W.val * (A ^ k).map ι
  induction k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.mul_one]
    ext i j; rfl
  | succ k ih =>
    have hm : W.val.map ⇑((PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ (f * k) * PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ f :
          EichlerShimuraIwahori.BQ p →ₐ[PadicHodge.Qp p] EichlerShimuraIwahori.BQ p)) =
        (W.val.map ⇑(PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ f)).map ⇑(PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB ^ (f * k)) := by
      ext i j; rfl
    rw [Nat.mul_succ, pow_add, hm, h2, map_alg_mul, ih, map_alg_fix, Matrix.mul_assoc, ← Matrix.map_mul, pow_succ]
end

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
