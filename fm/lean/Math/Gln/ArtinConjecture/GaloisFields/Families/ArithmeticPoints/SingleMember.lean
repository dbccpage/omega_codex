import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.TwistedSum
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SingleIsobaricComponent
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem single : ArtinGalois.Fam.HeckePointsOverArithmetic.PSingle := by
  intro hI hD _hF B D A η hAri _hOK _hS0p L _ _hkF hKw hMid S hrk hSat hmatch
  obtain rfl := eq_K2 A hKw
  have hN : 0 < D.N := show 0 < B.p from B.fp.out.pos
  have hp0 : B.p ≠ 0 := hN.ne'
  obtain ⟨φ2, hφ2⟩ := (hD B D A η hAri _ hMid).1
  have hsph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := fun i =>
    (ArtinGaloisProofs.DescentsExistUnique.ev_off B.p hp0).mono fun w hw => by
      obtain ⟨a, b, hb, -⟩ := hSat w hw
      exact ⟨b i, hb i⟩
  obtain ⟨w0, hw0⟩ := (ArtinGaloisProofs.DescentsExistUnique.ev_off (K := ArtinGaloisProofs.DescentQuadraticField.K2 A) B.p hp0).exists
  have hsph2 : ArtinGalois.Aut.Sph φ2 := (hφ2.2.1 w0 hw0).1
  have hmK := ArtinGaloisProofs.DescentQuadraticField.mid_K A
  have := ArtinGaloisProofs.DescentsExistUnique.tc A hmK
  obtain ⟨σ, hσK, -, hσω⟩ := A.onto 0 (-1) (Or.inr rfl)
  have hσK2 : σ ∉ Gal (ArtinGaloisProofs.DescentQuadraticField.K2 A) := fun h => by
    have h' := ((ArtinGaloisProofs.DescentQuadraticField.gal_K2 A σ).1 h).2
    rw [hσω] at h'
    exact absurd h' (by decide)
  have hη : ∀ g : Gal D.K, ArtinGaloisProofs.DescentsExistUnique.omegaCharacter A hmK g = 1 ↔ g.1 ∈ Gal (ArtinGaloisProofs.DescentQuadraticField.K2 A) := fun g =>
    (ArtinGaloisProofs.DescentsExistUnique.omegaCharacter_eq_one A hmK g).trans
      ⟨fun h => (ArtinGaloisProofs.DescentQuadraticField.gal_K2 A _).2 ⟨g.2, h⟩, fun h => ((ArtinGaloisProofs.DescentQuadraticField.gal_K2 A _).1 h).2⟩
  have hstep := hI.iso D.K (ArtinGaloisProofs.DescentQuadraticField.K2 A) (ArtinGaloisProofs.DescentQuadraticField.K_le A) 2 σ (ArtinGaloisProofs.DescentsExistUnique.omegaCharacter A hmK)
    Nat.prime_two (ArtinGaloisProofs.DescentQuadraticField.cyc_K2 A) hσK hσK2 hη
  have hT : ∀ i, ∃ T : RamanujanSelberg.RealIsobaricSum (ArtinGaloisProofs.DescentQuadraticField.K2 A), T.Unitary ∧ T.rank = (S.f i).n ∧
      (∀ j, ArtinGalois.Aut.Sph (T.f j).φ) ∧ ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w (S.f i).φ a →
        T.HasIsobaricSatakeParameters w' (a.map (· ^ f)) :=
    fun i => hstep (S.f i).n (S.f i).pos (S.f i).φ ⟨(S.f i).cusp, hsph i⟩
  choose T hTu hTr hTs hTe using hT
  have hgood := (ArtinGaloisProofs.DescentsExistUnique.ev_off (K := ArtinGaloisProofs.DescentQuadraticField.K2 A) B.p hp0).and
    ((Filter.eventually_all.2 hTe).and (hφ2.2.2.and hsph2))
  have key : ∀ w' : RamanujanSelberg.Pl (ArtinGaloisProofs.DescentQuadraticField.K2 A), (B.p : 𝓞 (ArtinGaloisProofs.DescentQuadraticField.K2 A)) ∉ w'.asIdeal →
      (∀ i, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w (S.f i).φ a → (T i).HasIsobaricSatakeParameters w' (a.map (· ^ f))) →
      (∀ P f a, Lies P w' → IsFrob (ArtinGaloisProofs.DescentQuadraticField.K2 A) P f → RamanujanSelberg.Sat w' φ2 a →
        B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det ∧
        hp B (a.map (· ^ (if A.ω f = 1 then 1 else 2))) =
          ((ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val ^ (if A.ω f = 1 then 1 else 2)).charpolyRev) →
      ∃ (w : RamanujanSelberg.Pl D.K) (e : ℕ) (a : Multiset ℂ), S.HasIsobaricSatakeParameters w a ∧ 0 < e ∧ (comb S T).HasIsobaricSatakeParameters w' (a.map (· ^ e)) ∧
        ∀ a', RamanujanSelberg.Sat w' φ2 a' → a' = a.map (· ^ e) := by
    intro w' hpw' hBC hDesc
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w'
    obtain ⟨w, e, g, hw, hov, hg, he⟩ := below A hP
    have hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
      rw [p_mem hw]; rw [p_mem hP] at hpw'; exact hpw'
    obtain ⟨a, ha⟩ := hSat w hpw
    obtain ⟨b, hb, hab⟩ := id ha
    have hR : (comb S T).HasIsobaricSatakeParameters w' (a.map (· ^ e)) :=
      comb_sat S T hTu (q_eq hov.2) b hab fun i => hBC i w e (b i) hov (hb i)
    refine ⟨w, e, a, ha, he, hR, fun a' ha' => ?_⟩
    have h1 := hmatch w' w e a P g hpw' hov hP hg ha
    have hω : A.ω g = 1 := ((ArtinGaloisProofs.DescentQuadraticField.gal_K2 A g).1 hg.1).2
    have h2 := (hDesc P g a' hP hg ha').2
    simp only [hω, if_true, pow_one, Multiset.map_id'] at h2
    exact ArtinGaloisProofs.DescentsExistUnique.hp_inj (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hφ2.1.ne ha') (zero_notMem_isobaric_satake _ hR) (h2.trans h1.symm)
  have hR2 : (comb S T).r < 2 := by
    by_contra hc
    refine hI.js (ArtinGaloisProofs.DescentQuadraticField.K2 A) ⟨D.N, hN, φ2, hφ2.1⟩ (comb S T) hsph2 (fun k => hTs _ _) (not_lt.1 hc) ?_
    refine hgood.mono fun w' ⟨hpw', hBC, hDesc, _⟩ a' ha' => ?_
    obtain ⟨w, e, a, -, -, hR, heq⟩ := key w' hpw' hBC hDesc
    rw [heq a' ha']
    exact hR
  have hr1 : S.r = 1 := by
    have h1 := comb_r S T fun i => r_pos (T i) (by rw [hTr i]; exact (S.f i).pos)
    have h2 := r_pos S (by rw [hrk]; exact hN)
    omega
  refine ⟨hr1, fun i => ?_⟩
  obtain ⟨w', hpw', hBC, hDesc, a', ha'⟩ := hgood.exists
  obtain ⟨w, e, a, ha, he, -, heq⟩ := key w' hpw' hBC hDesc
  have hn := ArtinGaloisProofs.IsobaricFromComparison.norm_prod hφ2.1 ha'
  rw [heq a' ha', Multiset.prod_map_pow, Multiset.map_id', norm_pow] at hn
  exact ArtinGaloisProofs.IsobaricFromComparison.exp_eq_zero S hr1 ha ((pow_eq_one_iff_of_nonneg (norm_nonneg _) he.ne').1 hn) i

end ArtinGaloisProofs.SingleIsobaricComponent

theorem ArtinGalois.Fam.HeckePointsOverArithmetic.pSingle_holds : ArtinGalois.Fam.HeckePointsOverArithmetic.PSingle := by
  unfold ArtinGalois.Fam.HeckePointsOverArithmetic.PSingle
  exact ArtinGaloisProofs.SingleIsobaricComponent.single
