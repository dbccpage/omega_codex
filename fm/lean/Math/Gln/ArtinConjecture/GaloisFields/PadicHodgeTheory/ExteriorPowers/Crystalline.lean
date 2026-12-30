import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.CrystallineQuotientTwist
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.RestrictionOfScalars
set_option autoImplicit false
open scoped Matrix Classical
open DworkFamily.St Matrix
noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistOverAlgebra

theorem LE_exteriorPower_zero_eq_one {E A : Type} [Field E] [CommRing A] [Algebra E A] {m n : ℕ} (b : Module.Basis (Fin m) E A)
    (M : Matrix (Fin n) (Fin n) A) : RestrictScalarsMatrix₂ b (exM 0 M) = 1 := by
  ext ⟨I, a⟩ ⟨J, c⟩
  have hIJ : I = J := by
    apply Subtype.ext
    have h1 : (I : Finset (Fin n)).card = 0 := I.2
    have h2 : (J : Finset (Fin n)).card = 0 := J.2
    rw [Finset.card_eq_zero.1 h1, Finset.card_eq_zero.1 h2]
  subst hIJ
  simp [RestrictScalarsMatrix₂, exM, one_apply]

end ArtinGaloisProofs.ExteriorTwistOverAlgebra

namespace ArtinGalois.AutomorphyLiftingGlobalData
open ArtinGaloisProofs.ExteriorTwistOverAlgebra

theorem exteriorTwistCrystallineAlgebra_holds : ExteriorTwistCrystallineAlgebra := by
  intro p n i c _ E A _ _ _ H U e W _ hU he hW
  obtain ⟨m, b, σ, hσ, hσe⟩ := hU
  let f := algebraMap E (Ql p)
  let eV : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let toPC : {I : Finset (Fin n) // I.card = i} ≃ SubsetsOfCard₂ n i :=
    ⟨fun I => ⟨I.1, I.2⟩, fun I => ⟨I.1, I.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eR : Fin (Fintype.card {I : Finset (Fin n) // I.card = i} * m) ≃ SubsetsOfCard₂ n i × Fin m :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr ((Fintype.equivFin _).symm.trans toPC) (Equiv.refl _))
  let Λ : Γ p → Matrix (Fin (Fintype.card {I : Finset (Fin n) // I.card = i} * m))
      (Fin (Fintype.card {I : Finset (Fin n) // I.card = i} * m)) (PadicAlgClosure p) :=
    fun g => ((RestrictScalarsMatrix₂ b (exM i (U g).val)).submatrix eR eR).map f
  have hσv : ∀ g ∈ H, ∀ x y : Fin (n * m), (σ g).val x y = f (RestrictScalarsMatrix₂ b (U g).val (eV x) (eV y)) := by
    intro g hg x y
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨l, d⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [hσe g hg]
    simp [eV, ArtinGaloisProofs.ExteriorTwistOverAlgebra.RestrictScalarsMatrix₂, f]
  have key : ∃ (a : ℕ) (ρ : LocalGaloisMatrixFunction p a) (q : Matrix (Fin (Fintype.card {I : Finset (Fin n) // I.card = i} * m))
      (Fin a) (PadicAlgClosure p)) (s : Matrix (Fin a) (Fin (Fintype.card {I : Finset (Fin n) // I.card = i} * m)) (PadicAlgClosure p)),
      IsCrystallineRep H ρ ∧ q * s = 1 ∧ ∀ g ∈ H, q * (ρ g).val = Λ g * q := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · refine ⟨_, 1, 1, 1, ((PadicHodge.local_admissibility_laws p).triv _ H hσ.1.1).1, Matrix.mul_one 1, fun g _ => ?_⟩
      have : Λ g = 1 := by
        simp only [Λ]
        subst hi
        rw [LE_exteriorPower_zero_eq_one, submatrix_one_equiv, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [this]
      simp
    · let eT : Fin ((n * m) ^ i) ≃ (Fin i → Fin n × Fin m) := (ff (n * m) i).trans (Equiv.piCongrRight fun _ => eV)
      obtain ⟨s0, hs0⟩ := surj b (n := n) i hi
      refine ⟨_, tp σ i, ((exteriorQuotientMatrix b n i).submatrix eR eT).map f, (s0.submatrix eT eR).map f, crystalline_tensorPower hσ i, ?_, ?_⟩
      · rw [← Matrix.map_mul, submatrix_mul_equiv, hs0, submatrix_one_equiv, Matrix.map_one _ (map_zero _) (map_one _)]
      · intro g hg
        have hρv : (tp σ i g).val = ((KroneckerPower₂ i (RestrictScalarsMatrix₂ b (U g).val)).submatrix eT eT).map f := by
          ext x y
          rw [tensorPower_val_apply]
          simp only [Matrix.map_apply, submatrix_apply, KroneckerPower₂, map_prod, hσv g hg]
          rfl
        rw [hρv]
        simp only [Λ, ← Matrix.map_mul, submatrix_mul_equiv, core]
  obtain ⟨a, ρ, q, s, hρ, hs, hΛ⟩ := key
  obtain ⟨τ, hτ, hτv⟩ := desc hρ q s hs Λ hΛ c
  refine ⟨m, b, τ, hτ, fun g hg I J a' c' => ?_⟩
  rw [hτv g hg, hW g hg]
  simp only [Λ, Matrix.smul_apply, Matrix.map_apply, submatrix_apply, smul_eq_mul, eR, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, ArtinGaloisProofs.ExteriorTwistOverAlgebra.RestrictScalarsMatrix₂, map_smul, f]
  rw [IntermediateField.coe_mul, he g]
  rfl

end ArtinGalois.AutomorphyLiftingGlobalData
