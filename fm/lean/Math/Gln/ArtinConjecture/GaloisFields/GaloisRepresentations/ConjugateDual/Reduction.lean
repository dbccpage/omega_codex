import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part02
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

def ConjInv : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], Function.Involutive (ArtinGalois.PW.conjOf (k := k))

def LocalEigenvalueBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f →
  ∀ p : (ArtinGalois.PW.places k).P, ‖ArtinGalois.PW.normalizedPowerSumDatum f p‖ ≤ (f.n : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(1 / ((f.n : ℝ) ^ 2 + 1)))

def NearInv : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.BaseChangeIntermediate.NearPar → ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : ArtinGalois.PW.NormalizedSphericalForm k),
  ArtinGalois.Pair.Near f.1 g.1 → f.1.n = g.1.n ∧ ArtinGalois.AutomorphicAnalyticInputs.cond f.1 = ArtinGalois.AutomorphicAnalyticInputs.cond g.1 ∧ ArtinGalois.PW.normalizedPowerSumDatum f.1 = ArtinGalois.PW.normalizedPowerSumDatum g.1

def StarEx : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.TopN.ParExists →
  ArtinGalois.TopN2.InfPar' → ArtinGalois.BaseChangeLemmaOfInputs.ConductorRestrictionDegreeOne → ∀ (k : Fld) [NumberField k] [IsCMField k] (f : ArtinGalois.PW.NormalizedSphericalForm k),
  ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, g.1.n = f.1.n ∧ ArtinGalois.AutomorphicAnalyticInputs.cond g.1 = ArtinGalois.AutomorphicAnalyticInputs.cond f.1 ∧
    ArtinGalois.PW.normalizedPowerSumDatum g.1 = ArtinGalois.AW.Places.st (B := ArtinGalois.PW.places k) (ArtinGalois.PW.normalizedPowerSumDatum f.1) ∧
    ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum f.1 (ArtinGalois.PW.conjOf w) m)

def GalConj : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.TopN.ParExists → ArtinGalois.TopN2.InfPar' →
  ArtinGalois.BaseChangeLemmaOfInputs.ConductorRestrictionDegreeOne → ∀ (k : Fld) [NumberField k] [IsCMField k]
  (f : ArtinGalois.PW.NormalizedSphericalForm k), ∃ h : ArtinGalois.PW.NormalizedSphericalForm k, h.1.n = f.1.n ∧ ArtinGalois.AutomorphicAnalyticInputs.cond h.1 = ArtinGalois.AutomorphicAnalyticInputs.cond f.1 ∧
    (∀ w, ArtinGalois.PW.roots h.1 w = ArtinGalois.PW.roots f.1 (ArtinGalois.PW.conjOf w)) ∧
    ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum h.1 w m = ArtinGalois.Pair.cuspFormDatum f.1 (ArtinGalois.PW.conjOf w) m

def ComplexConjugateFormExists : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.BaseChangeIntermediate.NearPar → ∀ (k : Fld) [NumberField k] [IsCMField k]
  (h : ArtinGalois.PW.NormalizedSphericalForm k), ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, g.1.n = h.1.n ∧ ArtinGalois.AutomorphicAnalyticInputs.cond g.1 = ArtinGalois.AutomorphicAnalyticInputs.cond h.1 ∧
    (∀ w, ArtinGalois.PW.roots g.1 w = (ArtinGalois.PW.roots h.1 w).map star) ∧
    ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum h.1 w m)

end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.a12_b41
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

theorem near_trans {k : Fld} [NumberField k] [IsCMField k] {a b c : ArtinGalois.PW.NormalizedSphericalForm k}
    (h1 : ArtinGalois.Pair.Near a.1 b.1) (h2 : ArtinGalois.Pair.Near b.1 c.1) : ArtinGalois.Pair.Near a.1 c.1 :=
  (h1.and h2).mono fun _ hv m hm => (hv.1 m hm).trans (hv.2 m hm)

theorem near_symm {k : Fld} [NumberField k] [IsCMField k] {a b : ArtinGalois.PW.NormalizedSphericalForm k}
    (h1 : ArtinGalois.Pair.Near a.1 b.1) : ArtinGalois.Pair.Near b.1 a.1 :=
  h1.mono fun _ hv m hm => (hv m hm).symm

theorem near_of_rel {k : Fld} [NumberField k] [IsCMField k] (f : ArtinGalois.PW.NormalizedSphericalForm k) {a b : ArtinGalois.PW.NormalizedSphericalForm k}
    (ha : ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum a.1 w m = star (ArtinGalois.Pair.cuspFormDatum f.1 (ArtinGalois.PW.conjOf w) m))
    (hb : ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum b.1 w m = star (ArtinGalois.Pair.cuspFormDatum f.1 (ArtinGalois.PW.conjOf w) m)) :
    ArtinGalois.Pair.Near a.1 b.1 :=
  (ha.and hb).mono fun _ hv m hm => (hv.1 m hm).trans (hv.2 m hm).symm

theorem out_near {k : Fld} [NumberField k] [IsCMField k] (a : ArtinGalois.PW.NormalizedSphericalForm k) :
    ArtinGalois.Pair.Near (Quotient.out (⟦a⟧ : ArtinGalois.PW.Form k)).1 a.1 :=
  Quotient.mk_out (s := ArtinGalois.PW.near) a

theorem starF_eq_mk_choose {k : Fld} [NumberField k] [IsCMField k] (π : ArtinGalois.PW.Form k)
    (h : ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (ArtinGalois.PW.conjOf w) m)) :
    ArtinGalois.PW.conjugateDualForm π = ⟦h.choose⟧ := by
  unfold ArtinGalois.PW.conjugateDualForm; rw [dif_pos h]

theorem one_le_placeNorm₂ {k : Fld} [NumberField k] [IsCMField k] (p : (ArtinGalois.PW.places k).P) :
    (1 : ℝ) ≤ ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) := by
  have hq : 0 < (ArtinGalois.PW.places k).q (ArtinGalois.AW.Places.pl p) := by
    apply Nat.pos_of_ne_zero
    show Ideal.absNorm (ArtinGalois.AW.Places.pl p).1.asIdeal ≠ 0
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact (ArtinGalois.AW.Places.pl p).1.ne_bot
  have : 1 ≤ ArtinGalois.AW.Places.nm p := Nat.one_le_pow _ _ hq
  exact_mod_cast this

theorem assemble (hc : ArtinGalois.AutomorphicHeckeAnalysis.ConjInv) (hb : ArtinGalois.AutomorphicHeckeAnalysis.LocalEigenvalueBound) (hn : ArtinGalois.AutomorphicHeckeAnalysis.NearInv)
    (hs : ArtinGalois.AutomorphicHeckeAnalysis.StarEx) : ArtinGalois.ConditionalImplications.FamilySystemOfConductorRestriction := by
  unfold ArtinGalois.ConditionalImplications.FamilySystemOfConductorRestriction ArtinGalois.BaseChangeLemmaOfInputs.FamilySystemOfParameterExistence ArtinGalois.BaseChangeLemmaOfInputs.FamilySystemOfNearParameter ArtinGalois.BaseChangeLemmaOfInputs.FamilySystemOfTrivialForm ArtinGalois.BaseChangeLemmaOfInputs.FamilySystemReduction
  intro haw hpe hip hsf hone hT hct
  unfold ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB
  refine ⟨fun R => ⟨R, fun π p hR => ?_⟩, fun π => ?_⟩
  · have h1 := hb hT hsf k π.out.1 π.out.2 p
    have hR' : π.out.1.n ≤ R := hR
    show ‖ArtinGalois.PW.normalizedPowerSumDatum π.out.1 p‖ ≤ (R : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-ArtinGalois.AsaiFamilyMasses.th R)
    have hx := one_le_placeNorm₂ (k := k) p
    have hnR : (π.out.1.n : ℝ) ≤ R := by exact_mod_cast hR'
    have hn0 : (0 : ℝ) ≤ π.out.1.n := Nat.cast_nonneg _
    have hexp : -(1 / ((π.out.1.n : ℝ) ^ 2 + 1)) ≤ -ArtinGalois.AsaiFamilyMasses.th R := by
      unfold ArtinGalois.AsaiFamilyMasses.th
      apply neg_le_neg
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hy : ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(1 / ((π.out.1.n : ℝ) ^ 2 + 1))) ≤
        ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-ArtinGalois.AsaiFamilyMasses.th R) := Real.rpow_le_rpow_of_exponent_le hx hexp
    have hy0 : (0 : ℝ) ≤ ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(1 / ((π.out.1.n : ℝ) ^ 2 + 1))) := by positivity
    calc ‖ArtinGalois.PW.normalizedPowerSumDatum π.out.1 p‖ ≤ (π.out.1.n : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-(1 / ((π.out.1.n : ℝ) ^ 2 + 1))) := h1
      _ ≤ (R : ℝ) * ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ^ (-ArtinGalois.AsaiFamilyMasses.th R) :=
        mul_le_mul hnR hy hy0 (by positivity)
  · obtain ⟨g, hgn, hgc, hgd, hga⟩ := hs hT hct hone hsf hpe hip haw k π.out
    have hex : ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
        ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (ArtinGalois.PW.conjOf w) m) := ⟨g, hga⟩
    have hσ := starF_eq_mk_choose π hex
    have hng : ArtinGalois.Pair.Near (ArtinGalois.PW.conjugateDualForm π).out.1 g.1 := by
      rw [hσ]
      exact near_trans (out_near _) (near_of_rel π.out hex.choose_spec hga)
    obtain ⟨e1, e2, e3⟩ := hn hT hct hsf k _ _ hng
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      have hex' : ∃ g' : ArtinGalois.PW.NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
          ArtinGalois.Pair.cuspFormDatum g'.1 w m = star (ArtinGalois.Pair.cuspFormDatum (ArtinGalois.PW.conjugateDualForm π).out.1 (ArtinGalois.PW.conjOf w) m) := by
        refine ⟨π.out, ?_⟩
        have hinj := (hc k).injective
        have A := hinj.tendsto_cofinite.eventually (near_symm hng)
        have B := hinj.tendsto_cofinite.eventually hga
        refine (A.and B).mono fun w hw m hm => ?_
        rw [← hw.1 m hm, hw.2 m hm, (hc k) w, star_star]
      rw [starF_eq_mk_choose _ hex']
      conv_rhs => rw [← Quotient.out_eq π]
      apply Quotient.sound
      exact near_of_rel (ArtinGalois.PW.conjugateDualForm π).out hex'.choose_spec (by
        have hinj := (hc k).injective
        have A := hinj.tendsto_cofinite.eventually (near_symm hng)
        have B := hinj.tendsto_cofinite.eventually hga
        refine (A.and B).mono fun w hw m hm => ?_
        rw [← hw.1 m hm, hw.2 m hm, (hc k) w, star_star])
    · show (ArtinGalois.PW.conjugateDualForm π).out.1.n = π.out.1.n
      rw [e1, hgn]
    · show ArtinGalois.AutomorphicAnalyticInputs.cond (ArtinGalois.PW.conjugateDualForm π).out.1 = ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
      rw [e2, hgc]
    · show ArtinGalois.PW.normalizedPowerSumDatum (ArtinGalois.PW.conjugateDualForm π).out.1 = ArtinGalois.AW.Places.st (B := ArtinGalois.PW.places k) (ArtinGalois.PW.normalizedPowerSumDatum π.out.1)
      rw [e3, hgd]

end ArtinGaloisProofs.a12_b41
