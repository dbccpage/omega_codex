import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Statement
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.IsobaricSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGaloisProofs.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem exists_cuspForm_satake_iff_of_isobaric {K : Fld} [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) (N : ℕ) (hr : S.r = 1) (hx : ∀ i, S.x i = 0)
    (hrk : S.rank = N) : ∃ π : RamanujanSelberg.G K N → ℂ, RamanujanSelberg.IsCuspForm π ∧ ∀ w a, S.HasIsobaricSatakeParameters w a ↔ RamanujanSelberg.Sat w π a := by
  have hall : ∀ i : Fin S.r, i = ⟨0, by omega⟩ := fun i => Fin.ext (by have := i.2; omega)
  have hn : (S.f ⟨0, by omega⟩).n = N := by
    rw [← hrk, RamanujanSelberg.RealIsobaricSum.rank, Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => absurd (hall i) hi)
      (fun h => absurd (Finset.mem_univ _) h)]
  have key : ∀ F : RamanujanSelberg.Form K, F.n = N → ∃ π : RamanujanSelberg.G K N → ℂ, RamanujanSelberg.IsCuspForm π ∧ ∀ w a, RamanujanSelberg.Sat w F.φ a ↔ RamanujanSelberg.Sat w π a := by
    intro F hF
    obtain ⟨n, pos, φ, hc⟩ := F
    change n = N at hF
    subst hF
    exact ⟨φ, hc, fun _ _ => Iff.rfl⟩
  obtain ⟨π, hc, hπ⟩ := key _ hn
  exact ⟨π, hc, fun w a => (isobaric_satake_iff_of_one_member S hr hx w a).trans (hπ w a)⟩

theorem n_join_holds : N_join := by
  unfold N_join
  intro hFrob hDet hSingle
  unfold ArtinGalois.Fam.HeckePolysInterpolate.DihedralFamilyPointProperty
  intro _ hUp hIns hO hS hPartsDef4 hF h10 hdesc hform B D A c hOK hS0 hV hconj K2 _ h2 L hK2 hMid hsm
    𝔊1 φ1 𝓕1 𝔊2 φ2 𝓕2 hd1 hd2 ho1 ho2 f α j hj hBC hαinj hαS hαH η e y φ hη he hy hφ w a hw hsat
  obtain ⟨S, hr, hSat⟩ := iso_point hUp hF hO hS h10 D A c hS0 hconj K2 h2 L hsm 𝔊1 φ1 𝓕1 𝔊2 φ2 𝓕2 f α j hj hBC
    hαS η e y hη he hy
  have hne : ∀ i, (S.f i).φ ≠ 0 := fun i => (S.f i).cusp.ne
  have hR2 : ∀ (w' : RamanujanSelberg.Pl K2) (w : RamanujanSelberg.Pl D.K) (k : ℕ) a P g, (B.p : 𝓞 K2) ∉ w'.asIdeal → LiesOverWithResidueDegree w' w k →
      Lies P w' → IsFrob K2 P g → S.HasIsobaricSatakeParameters w a → hp B (a.map (· ^ k)) = (IR A η g⁻¹).charpolyRev := by
    intro w' w k a P g hw' hov hL hfr hSa
    obtain ⟨a', hSa', ha'⟩ := hSat w (prime_notMem_asIdeal_of_over hov.1 hw')
    have e1 := isobaric_satake_unique₂ S hne hSa hSa'
    subst e1
    exact k2_rel D A c hS0 hV K2 h2 hK2 L 𝓕1 𝓕2 f α hBC hαH η e y he hy w' w k a P g hw' hov hL hfr ha'
      ((card_eq_rank_of_isobaric_satake S hSa).trans hr)
  obtain ⟨hr1, hx0⟩ := hSingle hIns hdesc hform B D A η hη hOK hS0 K2 h2 hK2 hMid S hr
    (fun w hw => (hSat w hw).imp fun a h => h.1) hR2
  obtain ⟨π, hπc, hone⟩ := exists_cuspForm_satake_iff_of_isobaric S D.N hr1 hx0 hr
  have hfin := p_finite (B := B) D.K
  have hsph : ArtinGalois.Aut.Sph π := by
    refine hfin.eventually_cofinite_notMem.mono fun w hw => ?_
    obtain ⟨a, hSa, -⟩ := hSat w hw
    exact ⟨a, (hone w a).1 hSa⟩
  have hcu : IsAlmostSphericalCuspForm π := ⟨hπc, hsph⟩
  have hdE : A.IsDescE η D.K π := by
    refine ⟨hπc, fun w hw => ?_, ?_⟩
    · obtain ⟨a, hSa, -⟩ := hSat w hw
      exact ⟨hsph, π, ArtinGaloisProofs.DescentsExistUnique.mem_span_of_cuspidal hcu, hπc.ne, a, (hone w a).1 hSa⟩
    · have hD := hDet hFrob hUp hIns hO hS hPartsDef4 hF h10 hdesc hform B D A c hOK hS0 hV hconj K2 h2 L hK2 hMid hsm
        𝔊1 φ1 𝓕1 𝔊2 φ2 𝓕2 hd1 hd2 ho1 ho2 f α j hj hBC hαinj hαS hαH η e y hη he hy
      have hFr := hFrob B D A K2 h2 hK2
      filter_upwards [hD, hFr, hfin.eventually_cofinite_notMem] with w hwD hwF hwp P g a hL hfr hsa
      obtain ⟨a', hSa', ha'⟩ := hSat w hwp
      have e1 : a = a' := isobaric_satake_unique₂ S hne ((hone w a).2 hsa) hSa'
      subst e1
      have hcard : Multiset.card a = B.p := (card_eq_rank_of_isobaric_satake S hSa').trans hr
      refine ⟨?_, ?_⟩
      · have h1 := hwD P g hL hfr
        have h2' := (ArtinGaloisProofs.HeckePolysInterpolate.natDegree_coeff_prod_one_sub_C_mul_X (a.map B.iC.symm)).2
        rw [Multiset.card_map, hcard, ← hp_eq, ← ha', h1, ← map_multiset_prod] at h2'
        exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2').symm
      · obtain ⟨w', hLw', hs1, hs2⟩ := hwF P g hL hfr
        have hw' := not_p_of_lies hLw' hL hwp
        have hSa := (hone w a).2 hsa
        rcases A.ωpm g with hω | hω
        · obtain ⟨hf1, hov⟩ := hs1 hω
          rw [if_pos hω, hR2 w' w 1 a P g hw' hov hLw' hf1 hSa, pow_one]
        · obtain ⟨hf2, hov⟩ := hs2 hω
          have hω1 : ¬ A.ω g = 1 := by rw [hω]; decide
          have hg : g⁻¹ ∈ Gal D.kF := IntermediateField.fixingSubgroup_antitone (kF_le D) (inv_mem hfr.1)
          rw [if_neg hω1, hR2 w' w 2 a P (g ^ 2) hw' hov hLw' hf2 hSa, ← inv_pow]
          exact congrArg Matrix.charpolyRev (ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hη hg 2)
  have hMidK : A.Mid D.K := by
    obtain ⟨⟨-, σ, hσ, hc, hω⟩, -⟩ := hMid
    exact ⟨⟨kF_le D, σ, ((hK2 σ).1 hσ).1, hc, hω⟩, le_sup_left⟩
  have hSp := (hdesc B D A η hη D.K hMidK).2.1 π φ hdE hφ
  obtain ⟨a', hSa', ha'⟩ := hSat w hw
  have hπsat : SatAt w π a := by
    obtain ⟨ψ, hψ, h0, hs⟩ := hsat
    exact ⟨ψ, hSp ▸ hψ, h0, hs⟩
  have := ArtinGaloisProofs.F8T_form.satAt_unique hIns B.fp.out.pos hcu hπsat (ArtinGaloisProofs.F8T_form.satAt_of_sat hcu ((hone w a').1 hSa'))
  rw [ha', this]

end ArtinGalois.Fam.HeckePointsOverArithmetic
