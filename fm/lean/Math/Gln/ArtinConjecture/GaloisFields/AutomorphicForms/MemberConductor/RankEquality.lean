import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.Concatenation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section tower
variable {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field L] [NumberField L]
  [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]

theorem under_under (w : RamanujanSelberg.Pl L) : (w.under (𝓞 M)).under (𝓞 F) = w.under (𝓞 F) := by
  ext1
  exact Ideal.under_under w.asIdeal

theorem inertia_tower (w : RamanujanSelberg.Pl L) : w.asIdeal.inertiaDeg (𝓞 F) =
    (w.under (𝓞 M)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 M) :=
  Ideal.inertiaDeg_tower (R := 𝓞 F) (q := w.asIdeal.under (𝓞 M)) (r := w.asIdeal)

theorem ram_tower (w : RamanujanSelberg.Pl L) : w.asIdeal.ramificationIdx (𝓞 F) =
    (w.under (𝓞 M)).asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.ramificationIdx (𝓞 M) :=
  Ideal.ramificationIdx_tower (R := 𝓞 F) (q := w.asIdeal.under (𝓞 M)) (r := w.asIdeal)

theorem res_res (a : Dat F) : res L (res M a) = res L a := by
  funext w m
  simp only [res]
  rw [under_under, inertia_tower (F := F) (M := M) w, mul_assoc]
end tower

section ext
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem ae_res {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res L a) (res L b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := L) h] with w hw m hm
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) hm)

theorem ps_map_pow (a : Multiset ℂ) (f m : ℕ) : ps (a.map (· ^ f)) m = ps a (f * m) := by
  simp [ps, Multiset.map_map, ← pow_mul]

theorem rank_eq {A : RamanujanSelberg.RealIsobaricSum F} {A' : RamanujanSelberg.RealIsobaricSum L} (hA : IsSum A) (hA' : IsSum A')
    (h : EqAtAlmostAllPlaces (isobaricSumDatum A') (res L (isobaricSumDatum A))) : A'.rank = A.rank := by
  have key : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, (∀ i, ∃ b, RamanujanSelberg.Sat w (A'.f i).φ b) ∧
      (∀ i, ∃ b, RamanujanSelberg.Sat (w.under (𝓞 F)) (A.f i).φ b) ∧
      ArtinGaloisProofs.WeakTransferDataEquality.tot A' w = (ArtinGaloisProofs.WeakTransferDataEquality.tot A (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
    filter_upwards [h, ArtinGaloisProofs.WeakTransferDataEquality.sph_all hA'.2, ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := L) (ArtinGaloisProofs.WeakTransferDataEquality.sph_all hA.2)]
      with w hw hs hg
    refine ⟨hs, hg, ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.zero_tot hs) (fun h0 => ?_) fun m hm => ?_⟩
    · obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h0
      exact ArtinGaloisProofs.WeakTransferDataEquality.zero_tot hg ((pow_eq_zero_iff (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w).ne').1 h0 ▸ hz)
    · rw [← ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hA'.1, hw m hm, ps_map_pow, ← ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hA.1]
      rfl
  obtain ⟨w, hs, hg, he⟩ := key.exists
  rw [← ArtinGaloisProofs.WeakTransferDataEquality.card_tot hs, he, Multiset.card_map, ArtinGaloisProofs.WeakTransferDataEquality.card_tot hg]
end ext
end ArtinGaloisProofs.memCondJ
