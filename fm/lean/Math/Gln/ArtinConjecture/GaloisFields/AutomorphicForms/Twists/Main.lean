import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.e_tw

theorem ArtinGalois.InducedDatumApproximation.tw_holds : ArtinGalois.InducedDatumApproximation.Tw := by
  intro K _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro f ⟨nχ, pχ, χ, hχ⟩ hf hc h1
    dsimp only at h1
    subst h1
    refine ⟨⟨f.n, f.pos, twist hχ f.φ, cusp_twist hχ f.cusp⟩, ?_, rfl, ?_⟩
    · filter_upwards [hf, hc]
      rintro v ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hb.1
      exact ⟨_, sat_twist hχ ha hb⟩
    · show ∀ᶠ v in cofinite, _
      filter_upwards [hf, hc]
      rintro v ⟨a, ha⟩ ⟨b, hb⟩ m -
      obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hb.1
      simp only [Pi.mul_apply, cuspFormDatum]
      rw [sat_eq (cusp_twist hχ f.cusp).ne (sat_twist hχ ha hb), sat_eq f.cusp.ne ha,
        sat_eq hχ.ne hb, ps_mul]
  · intro f hf
    refine ⟨⟨f.n, f.pos, star f.φ, cusp_star f.cusp⟩, ?_, rfl, ?_⟩
    · filter_upwards [hf]
      rintro v ⟨a, ha⟩
      exact ⟨_, sat_star ha⟩
    · show ∀ᶠ v in cofinite, _
      filter_upwards [hf]
      rintro v ⟨a, ha⟩ m -
      simp only [Pi.star_apply, cuspFormDatum]
      rw [sat_eq (cusp_star f.cusp).ne (sat_star ha), sat_eq f.cusp.ne ha, ps_star]
  · let o : RamanujanSelberg.Form K := ⟨1, one_pos, fun _ => 1, cusp_one⟩
    have hd : ∀ v m, cuspFormDatum o v m = 1 := fun v m => by
      show ps (sat (fun _ : RamanujanSelberg.G K 1 => (1 : ℂ)) v) m = 1
      rw [sat_eq cusp_one.ne (sat_one v)]; simp [ps]
    exact ⟨o, ⟨rfl, Eventually.of_forall fun v => ⟨_, sat_one v⟩, 1, one_pos,
      Eventually.of_forall fun v m _ => by simp [hd]⟩,
      Eventually.of_forall fun v m _ => by simp [hd]⟩
