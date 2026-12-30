import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.SmallerField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField DworkFamily.St IsDedekindDomain
namespace ArtinGaloisProofs.BaseChangeSatake

theorem exists_max_over (K : Fld) [NumberField K] (w : RamanujanSelberg.Pl K) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, hP, hl.over.symm⟩

theorem under_under {k K : Fld} [NumberField k] [NumberField K] (hk : k ≤ K) (P : Ideal Zb) :
    letI := ArtinGalois.alg hk; (P.under (𝓞 K)).under (𝓞 k) = P.under (𝓞 k) := by
  letI := ArtinGalois.alg hk
  ext x
  rfl

theorem gal_le {k K : Fld} (hk : k ≤ K) : Gal K ≤ Gal k := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (hk hx)

theorem residueCard_pow {k K : Fld} [NumberField k] [NumberField K] (hk : k ≤ K) {P : Ideal Zb}
    (w : RamanujanSelberg.Pl K) (hw : P.under (𝓞 K) = w.asIdeal) :
    letI := ArtinGalois.alg hk; qN K P = qN k P ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  letI := ArtinGalois.alg hk
  have e1 : qN K P = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hw]; rfl
  have e2 : qN k P = Ideal.absNorm (w.asIdeal.under (𝓞 k)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hw, under_under hk P]; rfl
  haveI : w.asIdeal.LiesOver (w.asIdeal.under (𝓞 k)) := ⟨rfl⟩
  rw [e1, e2, Ideal.absNorm_pow_inertiaDeg]

theorem isDeg_of_frob {k K : Fld} [FiniteDimensional ℚ k] (hk : k ≤ K) {P : Ideal Zb} {g : AbsGaloisRat} {f : ℕ}
    (hg : IsFrob K P g) (hq : qN K P = qN k P ^ f) : WeilDeligneTheory.IsDeg k P g f := by
  refine ⟨gal_le hk hg.1, f, 0, by simp, fun x => ?_⟩
  have := hg.2 x
  rw [hq] at this
  simp only [pow_zero, pow_one]
  exact this

theorem prime_in_unique {F : Fld} [NumberField F] (u : RamanujanSelberg.Pl F) {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime)
    (h : (l : 𝓞 F) ∈ u.asIdeal) (h' : (l' : 𝓞 F) ∈ u.asIdeal) : l = l' := by
  by_contra hne
  have hc : IsCoprime (l : ℤ) (l' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes hl hl').2 hne
  have hc' := hc.map (Int.castRingHom (𝓞 F))
  simp only [eq_intCast, Int.cast_natCast] at hc'
  obtain ⟨a, b, hab⟩ := hc'
  have : (1 : 𝓞 F) ∈ u.asIdeal := hab ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left a h) (u.asIdeal.mul_mem_left b h')
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem finite_primes_in {F : Fld} [NumberField F] (U : Set (RamanujanSelberg.Pl F)) (hU : U.Finite) :
    {l : ℕ | l.Prime ∧ ∃ u ∈ U, (l : 𝓞 F) ∈ u.asIdeal}.Finite := by
  refine (hU.biUnion fun u _ => (?_ : {l : ℕ | l.Prime ∧ (l : 𝓞 F) ∈ u.asIdeal}.Subsingleton).finite).subset ?_
  · intro l hl l' hl'
    exact prime_in_unique u hl.1 hl'.1 hl.2 hl'.2
  · rintro l ⟨hl, u, hu, h⟩
    exact Set.mem_biUnion hu ⟨hl, h⟩

theorem finite_places_over (K : Fld) [NumberField K] (B : Set ℕ) (hB : B.Finite) (h0 : ∀ l ∈ B, l ≠ 0) :
    {w : RamanujanSelberg.Pl K | ∃ l ∈ B, (l : 𝓞 K) ∈ w.asIdeal}.Finite := by
  refine (hB.biUnion fun l hl => Ideal.finite_factors (I := Ideal.span {(l : 𝓞 K)}) ?_).subset ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast h0 l hl
  · rintro w ⟨l, hl, h⟩
    exact Set.mem_biUnion hl (show w.asIdeal ∣ _ from (Ideal.dvd_span_singleton).2 h)

theorem sat_of_ssat_of_sph {F : Fld} [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ)
    {w : RamanujanSelberg.Pl F} (hv : ∀ i, ∃ c, RamanujanSelberg.Sat w (S.f i).φ c) {a : Multiset ℂ} (hs : ArtinGalois.Aut.IsobaricHasSatakeParameter S w a) :
    S.HasIsobaricSatakeParameters w a := by
  have hv' := hv
  choose c hc using hv
  have hsat : S.HasIsobaricSatakeParameters w (∑ i, (c i).map fun z : ℂ => z * (RamanujanSelberg.q w ^ (-S.x i) : ℝ)) := ⟨c, hc, rfl⟩
  have h1 := (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hS hv' a).1 hs
  have h2 := (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hS hv' _).1 (ArtinGaloisProofs.b1_b91.sumSatake_of_satake hsat fun i => hS i)
  rw [h1, ← h2]
  exact hsat

end ArtinGaloisProofs.BaseChangeSatake
