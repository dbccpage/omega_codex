import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.CosetRepresentatives
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalGlobalReps
open ArtinGalois.Fam NumberField IsDedekindDomain
open DworkFamily.St (Ql)

def BernLocW : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
  ∃ (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (k : ℕ),
    (∀ g u u', u ∈ Ucg (D := D) w → u' ∈ Ucg (D := D) w → e (u * g * u') = e g) ∧
    (∃ R, IsLocalCosetReps e R) ∧
    (∀ R, IsLocalCosetReps e R →
      (∀ y, ∑ x ∈ R, e x * e (x⁻¹ * y) = (B.p : c.O) ^ k * e y) ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w),
        ∑ x ∈ R, B.iC ((e x : c.O) : Ql B.p) • σ.π x v =
          B.iC (if SameInertialClass w φ φ0 then (B.p : Ql B.p) ^ k else 0) • v) ∧
    ∀ g : FiniteAdelicGL₁₁ D, Ok w g → ∀ x ∈ DescendedBasicLattice c W0, (((e (atW D w g) : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g)) x ∈ DescendedBasicLattice c W0

theorem bernLocIn_of (H : BernLocW) : BernLocIn := by
  intro B D c W0 hOK w hw φ0 hcusp htor hic
  obtain ⟨e, k, hbi, ⟨R0, hR0⟩, hloc, hint⟩ := H B D c W0 hOK w hw φ0 hcusp htor hic
  let hh : RamifiedHeckeFunction D c W0 :=
    { h := hfun w e
      supp := fun g hg w' hn => (globalFunction_ne_zero_imp hg).1.1 w' hn
      cpt := ⟨R0.image (localToAdelicGL₂ w), fun g hg => by
        obtain ⟨ok, he⟩ := globalFunction_ne_zero_imp hg
        obtain ⟨x0, ⟨h0, h0u⟩, -⟩ := hR0.2 _ he
        refine ⟨localToAdelicGL₂ w x0, Finset.mem_image_of_mem _ h0, 1, one_mem_tameLevelSet, (localToAdelicGL₂ w x0)⁻¹ * g,
          (mem_tameLevelSet_iff_ok_and_atW_mem hw _).2 ⟨isInLevelAwayFromPlace_mul (condition_inv (ok_liftG hw x0)) ok, by
            rw [map_mul, map_inv, componentAt_localToAdelicGL_same]; exact h0u⟩, ?_⟩
        rw [one_mul, mul_inv_cancel_left]⟩
      binv := fun g u u' hu hu' => by
        have oku := ok_of_mem_tameLevelSet hw hu
        have oku' := ok_of_mem_tameLevelSet hw hu'
        have hiff : Ok w (u * g * u') ↔ Ok w g := by
          constructor
          · intro h
            have h2 := isInLevelAwayFromPlace_mul (isInLevelAwayFromPlace_mul (condition_inv oku) h) (condition_inv oku')
            have e2 : u⁻¹ * (u * g * u') * u'⁻¹ = g := by group
            rwa [e2] at h2
          · intro h; exact isInLevelAwayFromPlace_mul (isInLevelAwayFromPlace_mul oku h) oku'
        unfold hfun
        by_cases h : Ok w g
        · rw [if_pos (hiff.2 h), if_pos h, map_mul, map_mul]
          exact hbi _ _ _ ((mem_tameLevelSet_iff_ok_and_atW_mem hw _).1 hu).2 ((mem_tameLevelSet_iff_ok_and_atW_mem hw _).1 hu').2
        · rw [if_neg (mt hiff.1 h), if_neg h]
      integ := fun g x hx => by
        unfold hfun
        split_ifs with h
        · exact hint g h x hx
        · simp only [ZeroMemClass.coe_zero, zero_smul, LinearMap.zero_apply]
          exact (DescendedBasicLattice c W0).zero_mem }
  refine ⟨hh, k, ⟨⟨_, globalReps_of_localReps hw hR0⟩, fun Rs hRs y => ?_⟩, fun g hg w' hne hi => (globalFunction_ne_zero_imp hg).1.2 w' hne hi, ?_⟩
  · have hRs' : IsGlobalCosetReps (hfun w e) Rs := hRs
    have hl := hloc _ (localReps_of_globalReps hw hRs')
    show ∑ x ∈ Rs, hfun w e x * hfun w e (x⁻¹ * y) = (B.p : c.O) ^ k * hfun w e y
    by_cases hy : Ok w y
    · have hc : ∀ x ∈ Rs, hfun w e x * hfun w e (x⁻¹ * y) =
          e (atW D w x) * e ((atW D w x)⁻¹ * atW D w y) := by
        intro x hx
        have okx := (globalFunction_ne_zero_imp (hRs'.1 x hx)).1
        rw [heckeFun_eq_local_value e okx, heckeFun_eq_local_value e ((ok_inv_mul_iff okx).2 hy), map_mul, map_inv]
      rw [Finset.sum_congr rfl hc, sum_transfer hw hRs' (fun x' => e x' * e (x'⁻¹ * atW D w y)),
        heckeFun_eq_local_value e hy]
      exact hl.1 _
    · rw [show hfun w e y = 0 from if_neg hy, mul_zero]
      apply Finset.sum_eq_zero
      intro x hx
      have okx := (globalFunction_ne_zero_imp (hRs'.1 x hx)).1
      rw [show hfun w e (x⁻¹ * y) = 0 from if_neg (mt (ok_inv_mul_iff okx).1 hy), mul_zero]
  · intro φ hφ σ hσ
    have key : ∀ Rs, Reps hh Rs → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w),
        ∑ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • σ.π (atW D w x) v =
          B.iC (if SameInertialClass w φ φ0 then (B.p : Ql B.p) ^ k else 0) • v := by
      intro Rs hRs v hv
      have hRs' : IsGlobalCosetReps (hfun w e) Rs := hRs
      have hc : ∀ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • σ.π (atW D w x) v =
          B.iC ((e (atW D w x) : c.O) : Ql B.p) • σ.π (atW D w x) v := by
        intro x hx
        rw [show hh.h x = e (atW D w x) from heckeFun_eq_local_value e (globalFunction_ne_zero_imp (hRs'.1 x hx)).1]
      rw [Finset.sum_congr rfl hc, sum_transfer hw hRs' (fun x' => B.iC ((e x' : c.O) : Ql B.p) • σ.π x' v)]
      exact (hloc _ (localReps_of_globalReps hw hRs')).2 φ hφ σ hσ v hv
    refine ⟨fun hs Rs hRs v hv => ?_, fun hs Rs hRs v hv => ?_⟩
    · have := key Rs hRs v hv; rwa [if_pos hs] at this
    · have := key Rs hRs v hv; rwa [if_neg hs] at this

end ArtinGaloisProofs.BernsteinLocalGlobalReps
