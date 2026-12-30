import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.LocalComponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FixedVectors
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section gen
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
def sd (M : Matrix (Fin N) (Fin N) R) : R := ∑ i : Fin N, ∑ j : Fin N, if (i : ℕ) + 1 = j then M i j else 0

theorem sd_map (φ : R →+* S) (M : Matrix (Fin N) (Fin N) R) : φ (sd M) = sd (M.map φ) := by
  unfold sd
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact map_zero φ
end gen

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem chi_eq (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (g.Z N).χ (uH g N r b) = ((g.ψ (sd (uH g N r b).val) : Circle) : ℂ) := by
  unfold Fix.χ sd; rw [(g.hψ.1 N)]

theorem splitLocalCharacter_eq_superdiagSum (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (g.Qs v h).x.K) :
    (g.Qs v h).splitSuperdiagonalCharacter M = ((g.ψ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (sd M)) : Circle) : ℂ) := by
  unfold QS.splitSuperdiagonalCharacter; rw [(g.hs v h).2.2.2]; rfl

theorem sd_w (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (sd (uH g N r b).val).2 (g.Qs v h).w = sd ((g.Qs v h).splitLocalYElement N r (prS g v h b).1.1 (prS g v h b).1.2) := by
  rw [← splitComponent_adelicUnipotent]
  exact sd_map (pw (g.Qs v h).w) _

theorem conj_superdiagSum_adelicUnipotent_snd (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (g.c (sd (uH g N r b).val)).2 (g.Qs v h).w =
      sd ((g.Qs v h).splitLocalYElement N r (-(prS g v h b).1.1) (prS g v h b).2) := by
  rw [← splitComponent_conj_adelicUnipotent]
  exact sd_map ((pw (g.Qs v h).w).comp g.c.toRingHom) _

def RemoveTwoComponents (w w' : RamanujanSelberg.Pl k) (t : RamanujanSelberg.Ad k) : RamanujanSelberg.Ad k :=
  t - ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (t.2 w) - ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w' (t.2 w')

theorem psi_split (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (t : RamanujanSelberg.Ad k) :
    (g.ψ t)⁻¹ = (g.ψ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (t.2 w)))⁻¹ * g.ψ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w ((g.c t).2 w)) *
      (g.ψ (RemoveTwoComponents w (conjOf w) t))⁻¹ := by
  have e1 : t = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (t.2 w) + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (t.2 (conjOf w)) + RemoveTwoComponents w (conjOf w) t := by
    unfold RemoveTwoComponents; abel
  have e2 : g.ψ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w ((g.c t).2 w)) = (g.ψ (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (t.2 (conjOf w))))⁻¹ := by
    rw [c_apply, ← conj_single_conjugatePlace, psi_c]
  conv_lhs => rw [e1]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, e2, mul_inv, mul_inv]

theorem w_ne (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : (g.Qs v h).w ≠ conjOf (g.Qs v h).w := by
  rw [(g.hs v h).1]; exact fun e => h e.symm

theorem Rm_eq_of_components_eq (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {t t' : RamanujanSelberg.Ad k} (h1 : t.1 = t'.1)
    (h2 : ∀ w' ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, t.2 w' = t'.2 w') :
    RemoveTwoComponents (g.Qs v h).w (conjOf (g.Qs v h).w) t = RemoveTwoComponents (g.Qs v h).w (conjOf (g.Qs v h).w) t' := by
  have hne := w_ne g v h
  refine Prod.ext ?_ ?_
  · show t.1 - 0 - 0 = t'.1 - 0 - 0
    rw [h1]
  · apply RestrictedProduct.ext
    intro w'
    show t.2 w' - (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (t.2 (g.Qs v h).w)).2 w' -
        (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf (g.Qs v h).w) (t.2 (conjOf (g.Qs v h).w))).2 w' =
      t'.2 w' - (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (t'.2 (g.Qs v h).w)).2 w' -
        (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf (g.Qs v h).w) (t'.2 (conjOf (g.Qs v h).w))).2 w'
    by_cases ha : w' = (g.Qs v h).w
    · subst ha
      rw [singleAdele_snd_same, singleAdele_snd_same, singleAdele_snd_of_ne₂ _ hne, singleAdele_snd_of_ne₂ _ hne]
      simp only [sub_self, sub_zero]
    · by_cases hb : w' = conjOf (g.Qs v h).w
      · subst hb
        rw [singleAdele_snd_same, singleAdele_snd_same, singleAdele_snd_of_ne₂ _ hne.symm, singleAdele_snd_of_ne₂ _ hne.symm, sub_zero, sub_zero, sub_self, sub_self]
      · have hT : w' ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
          unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄; rw [dif_pos h]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb⟩
        rw [singleAdele_snd_of_ne₂ _ ha, singleAdele_snd_of_ne₂ _ ha, singleAdele_snd_of_ne₂ _ hb, singleAdele_snd_of_ne₂ _ hb, h2 w' hT]

theorem sd_congr (g : GlobalChoices k) (v : (places k).V) {N : ℕ} {X X' : RamanujanSelberg.G k N} (hA : AgreeOffPlacesAbove g v X X') :
    (sd X.val).1 = (sd X'.val).1 ∧ ∀ w' ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, (sd X.val).2 w' = (sd X'.val).2 w' := by
  refine ⟨?_, fun w' hw' => ?_⟩
  · have e1 := sd_map (pf (k := k)) X.val
    have e2 := sd_map (pf (k := k)) X'.val
    have e3 := congrArg (fun Y : GL (Fin N) (InfiniteAdeleRing k) => sd Y.val) hA.1
    exact e1.trans (e3.trans e2.symm)
  · have e1 := sd_map (pw w') X.val
    have e2 := sd_map (pw w') X'.val
    have e3 := congrArg (fun Y : GL (Fin N) (w'.adicCompletion k) => sd Y.val) (hA.2 w' hw')
    exact e1.trans (e3.trans e2.symm)

theorem eventually_cpt_mem_KO {N : ℕ} (X : RamanujanSelberg.G k N) : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, cpt w X ∈ RamanujanSelberg.KO w N :=
  ArtinGaloisProofs.B3fin.eventually_proj_mem_integral X

theorem notMem_placesAbove_of_ne (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {v' : (places k).V} (hv : v' ≠ v) :
    v'.1 ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄; rw [dif_pos h, (g.hs v h).1]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun e => hv (Subtype.ext e), fun e => ?_⟩
  have h2 : ArtinGalois.PW.Chosen (conjOf v.1) := e ▸ v'.2
  have h3 := ArtinGaloisProofs.g1true.conjOf_of_chosen v.2 h2
  exact hv (Subtype.ext (e.trans h3))

end
end ArtinGaloisProofs.SplitIntegrandFactorisation
