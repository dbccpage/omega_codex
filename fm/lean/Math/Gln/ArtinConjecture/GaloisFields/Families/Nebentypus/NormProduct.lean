import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam

variable {B : Base} {D : Datum B}

theorem finite_Emb (v : RamanujanSelberg.Pl D.F) : Finite (Emb (D := D) v) := by
  have hK : Finite (D.F →+* Ql B.p) := by
    haveI : Finite (D.F →ₐ[ℚ] Ql B.p) := inferInstance
    refine Finite.of_injective (fun φ : D.F →+* Ql B.p => (φ.toRatAlgHom : D.F →ₐ[ℚ] Ql B.p)) ?_
    intro a b h
    ext x
    exact congrArg (fun g : D.F →ₐ[ℚ] Ql B.p => g x) h
  refine Finite.of_injective (fun σ : Emb (D := D) v => σ.res) ?_
  intro σ σ' h
  apply Subtype.ext
  have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 D.F) D.F v
  exact RingHom.ext (congrFun (hd.equalizer σ.2 σ'.2 (funext fun x => RingHom.congr_fun h x)))

def below {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} (hov : PlaceLiesAbove w v) (σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}) :
    Emb (D := D) v :=
  haveI := ArtinGaloisProofs.LocalNormPrimesOver.liesOver D v w hov
  ⟨σ.1.comp (ArtinGaloisProofs.LocalNormPrimesOver.ext (k := D.F) (L := D.K) v w),
    σ.2.comp (ArtinGaloisProofs.LocalNormPrimesOver.continuous_ext (k := D.F) (L := D.K) v w)⟩

theorem below_res {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} (hov : PlaceLiesAbove w v)
    (σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}) :
    (below hov σ).res = rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K))) := by
  haveI := ArtinGaloisProofs.LocalNormPrimesOver.liesOver D v w hov
  ext f
  show σ.1 (ArtinGaloisProofs.LocalNormPrimesOver.ext (k := D.F) (L := D.K) v w (algebraMap D.F (v.adicCompletion D.F) f)) = _
  rw [ArtinGaloisProofs.LocalNormPrimesOver.ext_coe (k := D.F) (L := D.K) v w f]
  show σ.1 (algebraMap D.F (w.adicCompletion D.K) f) = σ.1 (algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K f))
  rw [← IsScalarTower.algebraMap_apply D.F D.K (w.adicCompletion D.K)]

theorem below_iff {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} (hov : PlaceLiesAbove w v)
    (σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}) (τ : Emb (D := D) v) :
    rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K))) = τ.res ↔ below hov σ = τ := by
  constructor
  · intro h
    apply Subtype.ext
    have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 D.F) D.F v
    refine RingHom.ext (congrFun (hd.equalizer (below hov σ).2 τ.2 (funext fun x => ?_)))
    have := RingHom.congr_fun ((below_res hov σ).trans h) x
    exact this
  · rintro rfl
    exact (below_res hov σ).symm

theorem normProd {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} (hov : PlaceLiesAbove w v) (a : (D.F →+* Ql B.p) → ℤ)
    {x : w.adicCompletion D.K} {y : v.adicCompletion D.F} (hN : IsNorm (D := D) x y) :
    ∏ᶠ τ : Emb (D := D) v, τ.1 y ^ a τ.res = ∏ᶠ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
      σ.1 x ^ a (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) := by
  haveI := finite_Emb (D := D) v
  haveI := ArtinGaloisProofs.NebentypusWeightPart.finite_continuous_embeddings (D := D) w
  letI := Fintype.ofFinite (Emb (D := D) v)
  letI := Fintype.ofFinite {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ}
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  have hr : ∀ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
      σ.1 x ^ a (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) = σ.1 x ^ a (below hov σ).res := by
    intro σ; rw [below_res]
  rw [Finset.prod_congr rfl (fun σ _ => hr σ), ← Finset.prod_fiberwise Finset.univ (below hov)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [hN τ, finprod_eq_prod_of_fintype]
  have e1 : ∀ σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ},
      (∏ᶠ (_ : rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K))) = τ.res), σ.1 x) =
        if below hov σ = τ then σ.1 x else 1 := by
    intro σ
    rw [finprod_eq_if]
    exact if_congr (below_iff hov σ τ) rfl rfl
  rw [Finset.prod_congr rfl (fun σ _ => e1 σ), ← Finset.prod_filter, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  rw [(Finset.mem_filter.1 hσ).2]

end ArtinGaloisProofs.LowestWeightNebentypus
