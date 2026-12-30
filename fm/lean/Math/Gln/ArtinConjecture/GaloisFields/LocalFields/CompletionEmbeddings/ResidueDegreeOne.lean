import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.IntegerCongruence
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem ArtinGalois.Fam.resOne_holds : ArtinGalois.Fam.ResOne := by
  unfold ArtinGalois.Fam.ResOne
  intro B D j n w hw X hX
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.ResidueDegreeOne.dens w X hX
  obtain ⟨y, b, hb, hab⟩ := ArtinGaloisProofs.ResidueDegreeOne.res1 D j n w hw a
  refine ⟨y, ?_⟩
  have e : X - ArtinGalois.Fam.baseToCompletion (D := D) w (y : D.F) =
      (X - algebraMap D.K (w.adicCompletion D.K) (a : D.K)) + algebraMap D.K (w.adicCompletion D.K) (b : D.K) := by
    rw [← hab, map_sub]
    simp only [ArtinGalois.Fam.baseToCompletion]
    ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ha ?_)
  have hv := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := D.K) w b).2 hb
  rw [show algebraMap D.K (w.adicCompletion D.K) (b : D.K) = ((b : D.K) : w.adicCompletion D.K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact hv
