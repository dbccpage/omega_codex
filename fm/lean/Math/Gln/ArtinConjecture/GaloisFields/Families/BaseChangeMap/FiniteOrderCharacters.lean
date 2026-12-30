import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ShiftStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumTransfer
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem det_sum {V : LocalCorrespondence.WD x n} {U : Fin n → LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.IsSum U 0 V) (u : x.W) :
    (V.ρ u).det = ∏ i, (U i).ρ u 0 0 := by
  obtain ⟨-, j, hj, hji⟩ := h
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a i => j i a 0
  have hsur : Function.Surjective M.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨Pi.single i (z 0), by ext a; simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hM : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.1 hsur
  have hc : V.ρ u * M = M * Matrix.diagonal fun i => (U i).ρ u 0 0 := by
    ext a i
    have e0 : LocalCorrespondence.LF.nrm (0 : ℂ) u = 1 := by simp [LocalCorrespondence.LF.nrm]
    have := congrFun (congrFun ((hji i).2 u) a) 0
    simp only [Pi.zero_apply, e0, one_smul, Matrix.mul_apply, Fin.sum_univ_one] at this
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, M, Matrix.of_apply]
    exact this
  have hX : M = (hM.unit : GL (Fin n) ℂ).val := rfl
  rw [hX] at hc
  rw [ArtinGaloisProofs.F8B_hk2.det_conj hM.unit hc, Matrix.det_diagonal]

theorem last_eq {V : LocalCorrespondence.WD x n} {U U' : Fin n → LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.IsSum U 0 V) (h' : LocalCorrespondence.WD.IsSum U' 0 V)
    (L : Fin n) (hu : ∀ i, i ≠ L → (U i).Unr) (hu' : ∀ i, i ≠ L → (U' i).Unr) {g : x.W} (hg : LocalCorrespondence.LF.deg g = 0) :
    (U L).ρ g 0 0 = (U' L).ρ g 0 0 := by
  have h1 := det_sum h g
  have h2 := det_sum h' g
  rw [Finset.prod_eq_single L (fun i _ hi => by rw [ArtinGaloisProofs.F8B_lev.rho_one (hu i hi) hg]; rfl) (by simp)] at h1
  rw [Finset.prod_eq_single L (fun i _ hi => by rw [ArtinGaloisProofs.F8B_lev.rho_one (hu' i hi) hg]; rfl) (by simp)] at h2
  exact h1.symm.trans h2

end wd

variable {B : Base} {D : Datum B}

theorem mu_mk_atv_eq_of_isOfFinOrder (χ : Arith D) (h : IsOfFinOrder χ.μ) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) :
    (χ.μ (QuotientGroup.mk (atv v x)) : Ql B.p) = χ.χ v x := by
  rw [χ.eq v x]
  have e : ∀ σ : Emb (D := D) v.1, σ.1 ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^
      (-(χ.m σ.res : ℤ)) = 1 := fun σ => by rw [ArtinGaloisProofs.f7_71.m_zero χ h σ.res]; simp
  rw [finprod_congr e, finprod_one, mul_one]

theorem mu_eq_of {χ₁ χ₂ : Arith D} (h₁ : IsOfFinOrder χ₁.μ) (h₂ : IsOfFinOrder χ₂.μ)
    (hk : ∀ v x, χ₁.χ v x = χ₂.χ v x) (g : WeightGroup D) : χ₁.μ g = χ₂.μ g := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  have : Finite D.P := ArtinGaloisProofs.F8R_S.finite_P D
  have := Fintype.ofFinite D.P
  have e : ∀ χ : Arith D, χ.μ (QuotientGroup.mk f) = ∏ v, χ.μ (QuotientGroup.mk (atv v (f v))) := by
    intro χ
    conv_lhs => rw [← Finset.univ_prod_mulSingle f]
    rw [← QuotientGroup.mk'_apply, map_prod, map_prod]
    rfl
  rw [e, e]
  refine Finset.prod_congr rfl fun v _ => Units.ext ?_
  rw [mu_mk_atv_eq_of_isOfFinOrder χ₁ h₁, mu_mk_atv_eq_of_isOfFinOrder χ₂ h₂, hk]

end ArtinGaloisProofs.ShiftedDatumTransfer
