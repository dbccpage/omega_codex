import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.Twists
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
open ArtinGaloisProofs.AdmissiblePointExistence (unitaryDetTwist spherical_twist₂ eventually_satake_twist₂ ps_sum ps_smul roots_sat self_mem)

section pt
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
  {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem powerSum_eq_sum_twisted_roots {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r} {t : Fin c.1 → ℝ}
    {S : RamanujanSelberg.RealIsobaricSum k} (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S) :
    ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, ∀ j : ℕ, 0 < j → ArtinGalois.Pair.isobaricSumDatum S u j =
      ∑ a, ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ArtinGalois.Pair.ps (ArtinGalois.PW.roots (c.2.1 a).out.1 u) j := by
  obtain ⟨⟨hx, hsph⟩, -, hev⟩ := hP
  filter_upwards [hev, Filter.eventually_all.2 hsph] with u ⟨_, b, ⟨bi, hbi, hb⟩, hps⟩ hsat j hj
  choose ai hai using hsat
  have e1 : ∀ i, bi i = ai i := fun i => by
    obtain ⟨ψ, hψ, h0, hs⟩ := hbi i
    exact ArtinGaloisProofs.IsobaricFromComparison.satake_eq_of_mem_span (S.f i) (hsph i) hψ h0 hs (hai i)
  rw [← hps j hj, hb, ps_sum]
  unfold ArtinGalois.Pair.isobaricSumDatum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i, e1 i]
  simp only [ArtinGalois.Pair.cuspFormDatum, zero_mul, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, mul_one,
    Multiset.map_id']
  rw [ArtinGaloisProofs.e_tw.sat_eq (S.f i).cusp.ne (hai i)]

def S0 (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (t : Fin c.1 → ℝ) : RamanujanSelberg.RealIsobaricSum k :=
  ⟨c.1, fun a => unitaryDetTwist (c.2.1 a).out.1 (-(t a)), fun _ => 0⟩

theorem pt_S0 (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (t : Fin c.1 → ℝ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t (S0 T c t) := by
  set f : Fin c.1 → RamanujanSelberg.Form k := fun a => (c.2.1 a).out.1 with hfdef
  have hf : ∀ a, ArtinGalois.Aut.Sph (f a).φ := fun a => (c.2.1 a).out.2.1
  let S : RamanujanSelberg.RealIsobaricSum k := ⟨c.1, fun a => unitaryDetTwist (f a) (-(t a)), fun _ => 0⟩
  show ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S
  refine ⟨⟨fun _ => rfl, fun a => spherical_twist₂ _ _ (hf a)⟩, c.2.2, ?_⟩
  have H : ∀ a, ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, (∃ b, RamanujanSelberg.Sat w (f a).φ b) ∧ ∀ b, RamanujanSelberg.Sat w (f a).φ b →
      RamanujanSelberg.Sat w (unitaryDetTwist (f a) (-(t a))).φ (b.map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z) :=
    fun a => (hf a).and (eventually_satake_twist₂ _ _)
  filter_upwards [Filter.eventually_all.2 H] with w hw
  refine ⟨fun a => ⟨hf a, (f a).φ, self_mem _ (hf a), (f a).cusp.ne, (hw a).1⟩, ?_⟩
  refine ⟨∑ a, (((ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z).map
    fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-(S.x a)) : ℝ) : ℂ)), ⟨fun a => (ArtinGalois.PW.roots (f a) w).map fun z =>
      (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z, fun a => ⟨(unitaryDetTwist (f a) (-(t a))).φ,
      self_mem _ (spherical_twist₂ _ _ (hf a)), (unitaryDetTwist (f a) (-(t a))).cusp.ne, (hw a).2 _ (roots_sat _ _ (hw a).1)⟩, rfl⟩, ?_⟩
  intro j _
  rw [ps_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (((ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z).map
      fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-(S.x a)) : ℝ) : ℂ)) =
      (ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z := by
    simp [S]
  rw [e1, ps_smul, ← Complex.cpow_nat_mul]
  congr 2
  push_cast
  ring

theorem near_twist_of_strongMultiplicityOne {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r} {t : Fin c.1 → ℝ}
    {S : RamanujanSelberg.RealIsobaricSum k} (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S) :
    ∃ e : Fin S.r ≃ Fin c.1, ∀ i, ArtinGalois.Pair.Near (S.f i) (unitaryDetTwist (c.2.1 (e i)).out.1 (-(t (e i)))) := by
  have H : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum S) (ArtinGalois.Pair.isobaricSumDatum (S0 T c t)) := by
    filter_upwards [powerSum_eq_sum_twisted_roots hP, powerSum_eq_sum_twisted_roots (pt_S0 T c t)] with u h1 h2 m hm
    rw [h1 m hm, h2 m hm]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S (S0 T c t) hP.1.2 (pt_S0 T c t).1.2 H
  exact ⟨e, fun i => (he i).2⟩

end pt
end ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
