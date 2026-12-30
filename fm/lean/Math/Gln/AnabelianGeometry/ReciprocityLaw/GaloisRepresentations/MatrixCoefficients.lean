import Gln.AnabelianGeometry.ReciprocityLaw.ProofDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Matrix Polynomial

variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

theorem Galois.exists_trace_eq_of_constituent {A : AbelianCuspForms.AbelianVariety K}
    {φ : A.Centre → PadicAlgCl ℓ} {d : ℕ} {t : AbelianCuspForms.Rep K ℓ N}
    (h : AbelianCuspForms.Constituent A φ d t) :
    ∃ (T : AbelianCuspForms.Tate ℓ A) (B : Matrix (Fin T.N) (Fin T.N) (PadicAlgCl ℓ)), ∀ σ,
      (t σ).val.trace = (B * (T.ρ σ).val.map (algebraMap _ _)).trace := by
  obtain ⟨hd, -, T, j, hj, hσ, -⟩ := h
  let i := j ∘ₗ LinearMap.pi fun _ : Fin d => LinearMap.id
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y e => congrFun (hj e) ⟨0, hd⟩)
  refine ⟨T, i.toMatrix' * π.toMatrix', fun σ => ?_⟩
  rw [← trace_mul_cycle]
  congr 1
  refine ext_iff_mulVec.2 fun x => ?_
  simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exact (LinearMap.congr_fun hπ _).symm.trans (congrArg π (hσ σ fun _ => x))

theorem IsAbelian.isTateCoefficient {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} (h : IsAbelian ρ) :
    IsTateCoefficient ρ := by
  obtain ⟨r, P, n, d, s, hs, hρ⟩ := h
  choose T B hB using fun i => Galois.exists_trace_eq_of_constituent (hs i)
  refine ⟨r, _, T, B, fun σ => ?_⟩
  simp only [← hB]
  simp only [trace_eq_neg_charpoly_nextCoeff, hρ, Finset.sum_neg_distrib]
  rw [Monic.nextCoeff_prod _ _ fun i _ => charpoly_monic _]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
