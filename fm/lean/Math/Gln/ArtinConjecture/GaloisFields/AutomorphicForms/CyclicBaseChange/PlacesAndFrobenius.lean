import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.FieldTheory
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicPrimeBaseChange₂
open ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinGaloisProofs.b1_b91 (pl under_place₂ inc pow_gal finrank_cyc IsUnramifiedExtensionAt dg places_over_place exists_eq_place exists_finset_unramified_off off_ev isUnramifiedExtensionAt_smul)

variable {K K' : Fld} {l : ℕ} [NumberField K] [NumberField K']

theorem place_liesOver_iff (h : K ≤ K') (w : RamanujanSelberg.Pl K') (v : RamanujanSelberg.Pl K) :
    letI := ArtinGalois.alg h; ArtinGalois.Fam.PlaceLiesAbove w v ↔ w.under (𝓞 K) = v := by
  letI := ArtinGalois.alg h
  constructor
  · rintro ⟨P, hP, e1, e2⟩
    rw [show w = pl K' P hP from HeightOneSpectrum.ext e1.symm, under_place₂ h hP]
    exact HeightOneSpectrum.ext e2
  · rintro rfl
    obtain ⟨P, hP, rfl⟩ := exists_eq_place w
    exact ⟨P, hP, rfl, (congrArg HeightOneSpectrum.asIdeal (under_place₂ h hP)).symm⟩

theorem absNorm_place_above (h : K ≤ K') (w : RamanujanSelberg.Pl K') : letI := ArtinGalois.alg h;
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  letI := ArtinGalois.alg h
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have := w.isPrime
  exact (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal).symm

theorem place_liesOver_degree_iff (h : K ≤ K') (w : RamanujanSelberg.Pl K') (v : RamanujanSelberg.Pl K) (f : ℕ) : letI := ArtinGalois.alg h;
    ArtinGalois.Fam.LiesOverWithResidueDegree w v f ↔ w.under (𝓞 K) = v ∧ f = w.asIdeal.inertiaDeg (𝓞 K) := by
  letI := ArtinGalois.alg h
  constructor
  · rintro ⟨h1, h2⟩
    have e := (place_liesOver_iff h w v).1 h1
    subst e
    rw [absNorm_place_above h w] at h2
    refine ⟨rfl, (Nat.pow_right_injective ?_ h2).symm⟩
    have h0 : Ideal.absNorm (w.under (𝓞 K)).asIdeal ≠ 0 := fun x => (w.under (𝓞 K)).ne_bot (Ideal.absNorm_eq_zero_iff.1 x)
    have h1 : Ideal.absNorm (w.under (𝓞 K)).asIdeal ≠ 1 := fun x =>
      (w.under (𝓞 K)).isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 x)
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨(place_liesOver_iff h w _).2 rfl, absNorm_place_above h w⟩

theorem ev_up (h : K ≤ K') {p : RamanujanSelberg.Pl K → Prop} (hp : ∀ᶠ v in cofinite, p v) : letI := ArtinGalois.alg h;
    ∀ᶠ w : RamanujanSelberg.Pl K' in cofinite, p (w.under (𝓞 K)) := by
  letI := ArtinGalois.alg h
  exact NonSolubleDescent.CosetOrbitSums.eventually_under_of_eventually hp

theorem ev_down (h : K ≤ K') {p : RamanujanSelberg.Pl K' → Prop} (hp : ∀ᶠ w in cofinite, p w) : letI := ArtinGalois.alg h;
    ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → p w := by
  letI := ArtinGalois.alg h
  exact NonSolubleDescent.CosetOrbitSums.eventually_forall_primes_over hp

theorem over_ex (h : K ≤ K') (v : RamanujanSelberg.Pl K) : letI := ArtinGalois.alg h; ∃ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v := by
  letI := ArtinGalois.alg h
  obtain ⟨P, hP, rfl⟩ := exists_eq_place v
  exact ⟨pl K' P hP, under_place₂ h hP⟩

def Fr (K' : Fld) (v : RamanujanSelberg.Pl K) (g : Gal K) : Prop :=
  ∃ (P : Ideal Zb) (hP : P.IsMaximal), v = pl K P hP ∧ IsUnramifiedExtensionAt K K' P ∧ IsFrob K P g.1

theorem fr_ev (K' : Fld) [NumberField K'] : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ g, Fr K' v g := by
  obtain ⟨B, hB⟩ := exists_finset_unramified_off K K'
  refine off_ev B fun P hP o => ?_
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob K P
  exact ⟨⟨g, hg.1⟩, P, hP, rfl, hB P hP o, hg⟩

variable {v : RamanujanSelberg.Pl K} {g : Gal K}

theorem Fr.ov (he : l.Prime) (hc : CycExt l K K') (hg : Fr K' v g) (w : RamanujanSelberg.Pl K') : letI := ArtinGalois.alg hc.1;
    w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 K) = dg K' l g.1 := by
  obtain ⟨P, hP, rfl, u, hf⟩ := hg
  intro hw
  exact ⟨(places_over_place he hc (pow_gal he hc) hP u hf w hw).1, (places_over_place he hc (pow_gal he hc) hP u hf w hw).2.1⟩

def Ovs (hc : CycExt l K K') (v : RamanujanSelberg.Pl K) : Finset (RamanujanSelberg.Pl K') :=
  letI := ArtinGalois.alg hc.1; (NonSolubleDescent.CosetOrbitSums.finite_primes_over (K := K') v).toFinset

theorem mem_placesOver₃ (hc : CycExt l K K') (v : RamanujanSelberg.Pl K) (w : RamanujanSelberg.Pl K') : letI := ArtinGalois.alg hc.1;
    w ∈ Ovs hc v ↔ w.under (𝓞 K) = v := by
  letI := ArtinGalois.alg hc.1
  exact Set.Finite.mem_toFinset _

theorem Fr.count (he : l.Prime) (hc : CycExt l K K') (hg : Fr K' v g) :
    (Ovs hc v).card * dg K' l g.1 = l := by
  letI := ArtinGalois.alg hc.1
  have s : ∑ w ∈ Ovs hc v, w.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K K' := NonSolubleDescent.CosetOrbitSums.sum_f (K := K') v fun w hw => (hg.ov he hc w hw).1
  rw [Finset.sum_congr rfl (g := fun _ => dg K' l g.1) fun w hw => (hg.ov he hc w ((mem_placesOver₃ hc v w).1 hw)).2,
    Finset.sum_const, smul_eq_mul, finrank_cyc hc] at s
  exact s

theorem Fr.eta_eq (hc : CycExt l K K') (hg : Fr K' v g) (η : Gal K →* ℂˣ)
    (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K') {P' : Ideal Zb} {f : Gal K} (hl : ArtinGalois.Fam.Lies P' v)
    (hf : IsFrob K P' f.1) : η f = η g := by
  obtain ⟨P, hP, rfl, u, hgf⟩ := hg
  obtain ⟨hP', hu⟩ := hl
  haveI := hP.isPrime
  haveI := hP'.isPrime
  obtain ⟨h, hh, rfl⟩ := CharactersWithLocalConditions.trans_primes K P P' hu.symm
  have hF : IsFrob K (h • P) (h * g.1 * h⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hh hgf
  have hd := WeilDeligneTheory.frob_dec hF (WeilDeligneTheory.mem_weilGroup_of_isFrob hf)
  rw [WeilDeligneTheory.deg_frob hf, zpow_one] at hd
  have hm := isUnramifiedExtensionAt_smul hc hh u hd
  let g' : Gal K := ⟨h, hh⟩ * g * (⟨h, hh⟩ : Gal K)⁻¹
  have e : η (g'⁻¹ * f) = 1 := (hη _).2 hm
  have e' : η g' = η g := by
    simp only [g', map_mul, map_inv]
    rw [mul_comm (η ⟨h, hh⟩), mul_inv_cancel_right]
  rw [map_mul, map_inv, inv_mul_eq_one, e'] at e
  exact e.symm

theorem Fr.lies (hg : Fr K' v g) : ∃ P, ArtinGalois.Fam.Lies P v ∧ IsFrob K P g.1 := by
  obtain ⟨P, hP, rfl, -, h⟩ := hg
  exact ⟨P, ⟨hP, rfl⟩, h⟩

end ArtinGaloisProofs.CyclicPrimeBaseChange₂
