import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Assembly
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingsInducingPlace
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
open DworkFamily.St (Fld Qb Zb Ql)

variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J}

def inducedIdeal (τ : D.K →+* Ql J.p) : Ideal (𝓞 D.K) where
  carrier := {x | ‖τ x‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖τ ((a : D.K) + (b : D.K))‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖τ ((c : D.K) * (x : D.K))‖ < 1
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right
      (ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_int (c.isIntegral_coe.map τ.toIntAlgHom)) (norm_nonneg _) hx

theorem inducedIdeal_isPrime (τ : D.K →+* Ql J.p) : (inducedIdeal τ).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : ‖τ ((1 : 𝓞 D.K) : D.K)‖ < 1 := (h ▸ Submodule.mem_top : (1 : 𝓞 D.K) ∈ inducedIdeal τ)
    simp at this
  · have hab' : ‖τ ((a : D.K) * (b : D.K))‖ < 1 := hab
    rw [map_mul, norm_mul] at hab'
    by_contra hc
    push Not at hc
    exact absurd hab' (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 hc.1) (not_lt.1 hc.2)))

theorem p_mem_inducedIdeal (τ : D.K →+* Ql J.p) : (J.p : 𝓞 D.K) ∈ inducedIdeal τ := by
  show ‖τ ((J.p : 𝓞 D.K) : D.K)‖ < 1
  simp only [map_natCast]
  exact ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_p_lt

def placeOfEmbedding₅ (τ : D.K →+* Ql J.p) : ArtinGalois.Fam.PlP D :=
  ⟨⟨inducedIdeal τ, inducedIdeal_isPrime τ, fun h => by
    have h1 := p_mem_inducedIdeal τ
    rw [h, Ideal.mem_bot] at h1
    exact J.fp.out.ne_zero (by exact_mod_cast h1)⟩, p_mem_inducedIdeal τ⟩

theorem res_surj (τ : D.K →+* Ql J.p) : ∃ i : ArtinGalois.Fam.Fac D, i.res = τ := by
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.PlaceEmbeddingCount.exists_cres_eq_of_induces_place (A := D.K) (v := (placeOfEmbedding₅ τ).1) (τ := τ) (fun _ => Iff.rfl)
  exact ⟨⟨placeOfEmbedding₅ τ, σ⟩, hσ⟩

theorem facEmb : ArtinGalois.CoefficientLatticeShape.FacEmb := by
  intro J B D hF
  let φ0 : ArtinGalois.Fam.Fac D → (D.K →+* ℂ) := fun i => J.iC.toRingHom.comp i.res
  have hbij : Function.Bijective φ0 := by
    refine ⟨fun i j h => ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective ?_, fun σ => ?_⟩
    · ext x
      exact J.iC.injective (DFunLike.congr_fun h x)
    · obtain ⟨i, hi⟩ := res_surj (J.iC.symm.toRingHom.comp σ)
      refine ⟨i, ?_⟩
      ext x
      simp [φ0, hi]
  let φ := Equiv.ofBijective φ0 hbij
  let e0 : ArtinGalois.Fam.Fac D → FiniteAdeles₈ D.K →+* ℂ_[J.p] := fun i =>
    (algebraMap (PadicAlgCl J.p) ℂ_[J.p]).comp (i.2.1.comp (RestrictedProduct.evalRingHom _ i.1.1))
  refine ⟨φ, fun σ => e0 (φ.symm σ), fun σ => ⟨?_, fun x => ?_⟩, fun i g => ?_⟩
  · exact (UniformSpace.Completion.continuous_coe _).comp
      ((φ.symm σ).2.2.comp (RestrictedProduct.continuous_eval _))
  · have h1 : σ = φ0 (φ.symm σ) := (φ.apply_symm_apply σ).symm
    conv_rhs => rw [h1]
    show (((φ.symm σ).2.1 (algebraMap D.K _ x) : PadicAlgCl J.p) : ℂ_[J.p]) = B.ι (J.iC ((φ.symm σ).res x))
    rw [hF.ι]
    rfl
  · show Matrix.GeneralLinearGroup.map (e0 (φ.symm (φ i))) g = _
    rw [φ.symm_apply_apply]
    exact Matrix.GeneralLinearGroup.ext fun a b => rfl

end ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
