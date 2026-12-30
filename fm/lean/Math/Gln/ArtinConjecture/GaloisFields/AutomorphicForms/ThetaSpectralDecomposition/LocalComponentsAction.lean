import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.SplitPlaceAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section comps
variable {k : Fld} [NumberField k] {N : ℕ}

theorem mem_integralGL_of_inv_entries_mem (v : RamanujanSelberg.Pl k) (M : GL (Fin N) (v.adicCompletion k))
    (h1 : ∀ a b, M.val a b ∈ v.adicCompletionIntegers k) (h2 : ∀ a b, (M⁻¹).val a b ∈ v.adicCompletionIntegers k) :
    M ∈ RamanujanSelberg.KO v N := by
  let A : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨M.val a b, h1 a b⟩
  let B : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨(M⁻¹).val a b, h2 a b⟩
  have hmap : ∀ X : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k),
      X.map (v.adicCompletionIntegers k).subtype = fun a b => (X a b : v.adicCompletion k) := fun X => rfl
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (A * B).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.mul_inv
  have hBA : B * A = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (B * A).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.inv_mul
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext rfl⟩

theorem eventually_localComponent_mem_integralGL (s : RamanujanSelberg.G k N) : ∀ᶠ v in Filter.cofinite, cpt v s ∈ RamanujanSelberg.KO v N := by
  have hent : ∀ (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)), ∀ᶠ v in Filter.cofinite,
      ∀ a b, (M a b).2 v ∈ v.adicCompletionIntegers k := by
    intro M
    simp only [Filter.eventually_all]
    intro a b
    exact (M a b).2.2
  filter_upwards [hent s.val, hent (s⁻¹).val] with v h1 h2
  exact mem_integralGL_of_inv_entries_mem v (cpt v s) (fun a b => h1 a b) (fun a b => by rw [← map_inv]; exact h2 a b)
end comps

section barj
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem iw_snd_apply_of_ne (w v : RamanujanSelberg.Pl k) (z : w.adicCompletion k) (h : v ≠ w) : (adeleSingleAtPlace w z).2 v = 0 :=
  RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h)

theorem bar_jFin_cpt (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w v : RamanujanSelberg.Pl k) (Y : GL (Fin N) (w.adicCompletion k))
    (hv : conjOf v ≠ w) : cpt v (g.bar (RamanujanSelberg.finitePlaceEmbedding w Y)) = 1 := by
  have hc := (hCS k g.c g.hc).2
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [cpt_apply]
  show (g.c ((RamanujanSelberg.finitePlaceEmbedding w Y).val a b)).2 v = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion k)) a b
  have e : (RamanujanSelberg.finitePlaceEmbedding w Y).val a b = (if a = b then (1 : RamanujanSelberg.Ad k) else 0) +
      adeleSingleAtPlace w (Y.val a b - if a = b then 1 else 0) := by
    simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply]
    rfl
  have hz : ∀ z : w.adicCompletion k, (g.c (adeleSingleAtPlace w z)).2 v = 0 := by
    intro z
    have := hc (adeleSingleAtPlace w z) v
    rw [iw_snd_apply_of_ne w (conjOf v) z hv, norm_zero] at this
    exact norm_eq_zero.1 this
  have hR : ∀ p q : RamanujanSelberg.Ad k, (p + q).2 = p.2 + q.2 := fun p q => rfl
  rw [e, map_add, hR, Matrix.one_apply]
  change _ + (g.c (adeleSingleAtPlace w _)).2 v = _
  rw [hz, add_zero]
  split_ifs
  · rw [map_one]; rfl
  · rw [map_zero]; rfl
end barj

section actc
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem act_cpt (g : GlobalChoices k) (v : RamanujanSelberg.Pl k) (s J : RamanujanSelberg.G k N) :
    cpt v (g.act s J) = (cpt v J)⁻¹ * cpt v s * cpt v (g.bar J) := by
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_inv]

theorem act_cpt_w (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (s : RamanujanSelberg.G k N)
    (Y : GL (Fin N) (w.adicCompletion k)) : cpt w (g.act s (RamanujanSelberg.finitePlaceEmbedding w Y)) = Y⁻¹ * cpt w s := by
  rw [act_cpt, bar_jFin_cpt hCS g w w Y hw, cpt_jFin_self, mul_one]

theorem act_cpt_other (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w v : RamanujanSelberg.Pl k) (hv : v ≠ w) (hv' : conjOf v ≠ w)
    (s : RamanujanSelberg.G k N) (Y : GL (Fin N) (w.adicCompletion k)) : cpt v (g.act s (RamanujanSelberg.finitePlaceEmbedding w Y)) = cpt v s := by
  rw [act_cpt, bar_jFin_cpt hCS g w v Y hv', cpt_jFin' w v Y hv, inv_one, one_mul, mul_one]
end actc

end ArtinGaloisProofs.ThetaSpectralExpansion
