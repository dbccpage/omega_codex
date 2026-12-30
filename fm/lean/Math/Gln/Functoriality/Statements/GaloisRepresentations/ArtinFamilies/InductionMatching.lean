import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.RestrictionMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Reciprocity
import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.ClassFunctions
import Gln.Functoriality.Statements.ClassFieldTheory.HeckeCharacters.FiniteOrderReciprocity
import Gln.Functoriality.Statements.RepresentationTheory.FiniteGroups.ArtinPoleFormula
import Gln.Functoriality.Statements.RepresentationTheory.FiniteGroups.MatrixCharacters
import Gln.Functoriality.Statements.RepresentationTheory.FiniteGroups.InducedRepresentations
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.SolubleTowers
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.SolubleOperations
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.Descent
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.TetrahedralOctahedral
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.CuspidalIffIrreducible
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.PowerSums
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.MackeyPairing
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.RankOneStabiliser
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.RankOneNotCuspidal
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.Classification
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.RamakrishnanTwists
import Gln.Functoriality.Statements.Algebra.BasedRings.IcosahedralPair
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Composites
import Gln.Functoriality.Statements.Algebra.BasedRings.AdjointPolynomial
import Gln.Functoriality.Statements.RepresentationTheory.FiniteGroups.ProjectiveImageOrder
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.DihedralCriterion
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.TensorNonvanishing
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.MultisetComparison
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.FamilyComparison
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TwistParameters
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TwistExistence
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.FrobeniusEigenvalues
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.SatakeParameters
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySums
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PolyhedralTypes
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.PoleCriterion
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TensorSelfTwist
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.BaseChangeInduction
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.CyclicMackey
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.InfinitesimalCharacter
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.ContragredientFrobenius
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.SymmetricPowerGalois
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.MatchingFamilyInduction
section roots

def psk (k : ℕ) : Multiset ℂ →+ ℂ where
  toFun m := (m.map (· ^ k)).sum
  map_zero' := by simp
  map_add' a b := by simp

theorem powerSumHom_apply (k : ℕ) (m : Multiset ℂ) : psk k m = (m.map (· ^ k)).sum := rfl

theorem powerSum_nthRoots {f : ℕ} (hf : 0 < f) (z : ℂ) (k : ℕ) :
    psk k (Polynomial.nthRoots f z) = if f ∣ k then (f : ℂ) * z ^ (k / f) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  rw [powerSumHom_apply, hζ.nthRoots_eq hα, Multiset.map_map]
  have e : ((Multiset.range f).map ((fun x : ℂ => x ^ k) ∘ fun i => ζ ^ i * α)).sum =
      ∑ i ∈ Finset.range f, (ζ ^ k) ^ i * α ^ k := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [mul_pow, ← pow_mul, mul_comm]
  rw [e, ← Finset.sum_mul]
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ hf, pow_mul, hζ.pow_eq_one, one_pow]
    simp [← hα, ← pow_mul]
  · have h1 : ζ ^ k ≠ 1 := fun h => hk ((hζ.pow_eq_one_iff_dvd k).1 h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm k f, pow_mul, hζ.pow_eq_one, one_pow]
    simp
end roots
section ind
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem powerSum_bind_nthRoots (b : Multiset ℂ) {f : ℕ} (hf : 0 < f) (k : ℕ) :
    psk k (b.bind (Polynomial.nthRoots f)) = f * (if f ∣ k then psk (k / f) b else 0) := by
  rw [powerSumHom_apply, Multiset.map_bind, Multiset.sum_bind]
  have : ∀ z, ((Polynomial.nthRoots f z).map (· ^ k)).sum = if f ∣ k then (f : ℂ) * z ^ (k / f) else 0 :=
    fun z => powerSum_nthRoots hf z k
  simp_rw [this]
  split_ifs <;> simp [powerSumHom_apply, Multiset.sum_map_mul_left]

variable (F) in
def cu (b : Fam K) (k : ℕ) (u : Pl K) : ℂ :=
  if u.asIdeal.inertiaDeg (𝓞 F) ∣ k then psk (k / u.asIdeal.inertiaDeg (𝓞 F)) (b u) else 0

theorem psk_ai_eq_sum (b : Fam K) (v : Pl F) (k : ℕ) :
    psk k (automorphicInductionSatake F b v) = ∑ u ∈ (NonSolubleDescent.CosetOrbitSums.finite_primes_over (K := K) v).toFinset,
      (u.asIdeal.inertiaDeg (𝓞 F) : ℂ) * cu F b k u := by
  unfold automorphicInductionSatake
  rw [finsum_mem_eq_finite_toFinset_sum _ (NonSolubleDescent.CosetOrbitSums.finite_primes_over v), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [powerSum_bind_nthRoots _ ((extension_family_identities F K).deg u).1]
  rfl

theorem res_dvd (u : Pl K) (k : ℕ)
    (h : ∀ a : 𝓞 K, a ^ (Ideal.absNorm (u.under (𝓞 F)).asIdeal ^ k) - a ∈ u.asIdeal) :
    u.asIdeal.inertiaDeg (𝓞 F) ∣ k := by
  let p := (u.under (𝓞 F)).asIdeal
  have := u.isMaximal
  have : p.IsMaximal := (u.under (𝓞 F)).isMaximal
  have : u.asIdeal.LiesOver p := ⟨rfl⟩
  let _ := Ideal.Quotient.field u.asIdeal
  let _ := Ideal.Quotient.field p
  have : Finite (𝓞 K ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  have : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ (u.under (𝓞 F)).ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ p)
  let _ := Fintype.ofFinite (𝓞 K ⧸ u.asIdeal)
  have hq : Fintype.card (𝓞 F ⧸ p) = Ideal.absNorm p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hQ : Fintype.card (𝓞 K ⧸ u.asIdeal) = Ideal.absNorm u.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hN : Ideal.absNorm u.asIdeal = Ideal.absNorm p ^ u.asIdeal.inertiaDeg (𝓞 F) := by
    have h := ((extension_family_identities F K).deg u).2.2
    unfold q at h
    exact_mod_cast h
  have hfr : Module.finrank (𝓞 F ⧸ p) (𝓞 K ⧸ u.asIdeal) = u.asIdeal.inertiaDeg (𝓞 F) := by
    have h1 := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ p) (V := 𝓞 K ⧸ u.asIdeal)
    rw [hQ, hN, hq] at h1
    have h2 : 1 < Ideal.absNorm p := hq ▸ Fintype.one_lt_card
    exact (Nat.pow_right_injective h2 h1).symm
  have hφ : FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ p) (𝓞 K ⧸ u.asIdeal) ^ k = 1 := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hq, AlgEquiv.one_apply]
    show (Ideal.Quotient.mk u.asIdeal a) ^ (Ideal.absNorm p ^ k) = Ideal.Quotient.mk u.asIdeal a
    exact (map_pow (Ideal.Quotient.mk u.asIdeal) a _).symm.trans (Ideal.Quotient.eq.2 (h a))
  have := orderOf_dvd_of_pow_eq_one hφ
  rwa [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfr] at this
end ind
section count
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
open NonSolubleDescent.CosetOrbitSums

theorem conjPlace_eq_act_inv (g : Gal(L/F)) (w : Pl L) : cj g w = InducedFamilyMackeyFormula.act g⁻¹ w :=
  place_ext₂ fun x => by
    rw [mem_conj_place_iff, InducedFamilyMackeyFormula.act_asIdeal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]

theorem sum_ite_restrictScalars_eq_pow [IsGalois F L] (θ : Gal(L/K) → ℂ) (b : Fam K) (v : Pl F) (k : ℕ)
    (hr : ∀ w' : Pl L, w'.under (𝓞 F) = v → w'.asIdeal.ramificationIdx (𝓞 F) = 1)
    (hm : ∀ u : Pl K, u.under (𝓞 F) = v → ∀ φ : Gal(L/K), FrobOver L u φ → ∀ j : ℕ,
      θ (φ ^ j) = ((b u).map (· ^ j)).sum)
    (w' : Pl L) (hw' : w'.under (𝓞 F) = v) (τ : Gal(L/F)) (hτ : Fr τ w' (Ideal.absNorm v.asIdeal)) :
    ∑ y : Gal(L/K), (if y.restrictScalars F = τ ^ k then θ y else 0) = cu F b k (w'.under (𝓞 K)) := by
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  have hu : (w'.under (𝓞 K)).under (𝓞 F) = v := (under_under w').trans hw'
  obtain ⟨φ, hφ⟩ := fr_ex (F := K) w'
  subst hw'
  have e := restrictScalars_eq_pow_inertiaDeg (F := F) (hr w' rfl) hφ hτ
  have hpos := ((extension_family_identities F K).deg (w'.under (𝓞 K))).1
  unfold cu
  split_ifs with hd
  · obtain ⟨j, hj⟩ := hd
    have h1 : τ ^ k = (φ ^ j).restrictScalars F := by rw [restrictScalars_pow₂, e, ← pow_mul, hj]
    have h2 : ∀ y : Gal(L/K), y.restrictScalars F = (φ ^ j).restrictScalars F ↔ y = φ ^ j :=
      fun y => (AlgEquiv.restrictScalarsHom_injective F).eq_iff
    simp_rw [h1, h2]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), hj, Nat.mul_div_cancel_left _ hpos,
      hm _ hu φ ⟨w', rfl, hφ⟩ j]
    rfl
  · refine Finset.sum_eq_zero fun y _ => if_neg fun hy => hd (res_dvd _ k fun a => ?_)
    rw [hu]
    have h1 := fr_pow hτ k (algebraMap (𝓞 K) (𝓞 L) a)
    have h2 : (τ ^ k) • algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) a := by
      rw [← hy]
      exact RingOfIntegers.ext (y.commutes (a : K))
    rw [h2] at h1
    show _ ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w'.asIdeal
    rw [Ideal.mem_comap, map_sub, map_pow]
    have h3 := neg_mem h1
    rwa [neg_sub] at h3

theorem card_filter_conjPlace_eq_inertiaDeg [IsGalois F L] (w w' : Pl L) (hw' : w'.under (𝓞 F) = w.under (𝓞 F))
    (he : ∀ w'' : Pl L, w''.under (𝓞 F) = w.under (𝓞 F) → w''.asIdeal.ramificationIdx (𝓞 F) = 1) :
    (Finset.univ.filter fun g : Gal(L/F) => cj g w = w').card = w.asIdeal.inertiaDeg (𝓞 F) := by
  have fin := finite_primes_over (K := L) (w.under (𝓞 F))
  have mem : ∀ w'', w'' ∈ fin.toFinset ↔ w''.under (𝓞 F) = w.under (𝓞 F) := fun w'' => by simp
  have mp : ∀ g ∈ (Finset.univ : Finset Gal(L/F)), cj g w ∈ fin.toFinset :=
    fun g _ => (mem _).2 (under_conj_place₂ g w)
  set n := (Finset.univ.filter fun g : Gal(L/F) => cj g w = w).card with hn
  have hc : ∀ w' ∈ fin.toFinset, (Finset.univ.filter fun g : Gal(L/F) => cj g w = w').card = n := by
    intro w' hw'
    obtain ⟨h, rfl⟩ := exists_conj_place_eq_of_under_eq w w' ((mem _).1 hw').symm
    symm
    refine Finset.card_bij (fun g _ => g * h) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [conj_place_mul, hg]
    · intro a _ b _ e
      exact mul_right_cancel e
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b * h⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [conj_place_mul, hb, ← conj_place_mul, mul_inv_cancel, conj_place_one]
  have h2 : Fintype.card Gal(L/F) = fin.toFinset.card * n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise mp, Finset.sum_congr rfl hc,
      Finset.sum_const, smul_eq_mul]
  have h3 : Module.finrank F L = fin.toFinset.card * w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [← sum_f (K := L) (w.under (𝓞 F)) he, Finset.sum_congr rfl fun w' hw' => f_eq w w' ((mem _).1 hw'),
      Finset.sum_const, smul_eq_mul]
  have h4 : Fintype.card Gal(L/F) = Module.finrank F L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have pos : 0 < fin.toFinset.card := Finset.card_pos.2 ⟨w, (mem w).2 rfl⟩
  have : n = w.asIdeal.inertiaDeg (𝓞 F) := Nat.eq_of_mul_eq_mul_left pos (by rw [← h2, h4, h3])
  rw [hc w' ((mem _).2 hw'), this]

theorem card_places_over [IsGalois K L] (u : Pl K) (w0 : Pl L) (h0 : w0.under (𝓞 K) = u)
    (he : ∀ w'' : Pl L, w''.under (𝓞 K) = u → w''.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (finite_primes_over (K := L) u).toFinset.card * w0.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K L := by
  rw [← sum_f (K := L) u he, Finset.sum_congr rfl fun w' hw' => f_eq (F := K) w0 w' (by
    rw [(finite_primes_over (K := L) u).mem_toFinset] at hw'
    rw [hw', h0]), Finset.sum_const, smul_eq_mul]
end count
section ind2
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
open NonSolubleDescent.CosetOrbitSums

theorem fib_K [IsGalois F L] (w : Pl L) (u : Pl K) (hu : u.under (𝓞 F) = w.under (𝓞 F))
    (heF : ∀ w'' : Pl L, w''.under (𝓞 F) = w.under (𝓞 F) → w''.asIdeal.ramificationIdx (𝓞 F) = 1)
    (heK : ∀ w'' : Pl L, w''.under (𝓞 K) = u → w''.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (Finset.univ.filter fun g : Gal(L/F) => (cj g w).under (𝓞 K) = u).card =
      Module.finrank K L * u.asIdeal.inertiaDeg (𝓞 F) := by
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  obtain ⟨w0, h0⟩ := (extension_family_identities K L).surj u
  have hS : ∀ w' : Pl L, w' ∈ (finite_primes_over (K := L) u).toFinset ↔ w'.under (𝓞 K) = u := fun w' =>
    (finite_primes_over (K := L) u).mem_toFinset
  have mp : ∀ g ∈ Finset.univ.filter (fun g : Gal(L/F) => (cj g w).under (𝓞 K) = u),
      cj g w ∈ (finite_primes_over (K := L) u).toFinset := fun g hg => (hS _).2 (Finset.mem_filter.1 hg).2
  rw [Finset.card_eq_sum_card_fiberwise mp]
  have hin : ∀ w' ∈ (finite_primes_over (K := L) u).toFinset,
      ((Finset.univ.filter fun g : Gal(L/F) => (cj g w).under (𝓞 K) = u).filter fun g => cj g w = w').card =
        w.asIdeal.inertiaDeg (𝓞 F) := by
    intro w' hw'
    rw [Finset.filter_filter]
    rw [Finset.filter_congr (q := fun g => cj g w = w') (fun g _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (hS _).1 hw', h⟩⟩)]
    refine card_filter_conjPlace_eq_inertiaDeg w w' ?_ heF
    rw [← under_under (K := K) w', (hS _).1 hw', hu]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
  have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = w0.asIdeal.inertiaDeg (𝓞 F) :=
    f_eq w0 w (by rw [← under_under (K := K) w0, h0, hu])
  have : w0.asIdeal.LiesOver u.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal h0.symm⟩
  have hf2 : w0.asIdeal.inertiaDeg (𝓞 F) = u.asIdeal.inertiaDeg (𝓞 F) * w0.asIdeal.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDeg_tower u.asIdeal w0.asIdeal
  rw [hf1, hf2, ← card_places_over u w0 h0 heK]
  ring
end ind2
section cl2
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
open NonSolubleDescent.CosetOrbitSums

theorem clause2 [IsGalois F L] (θ : Gal(L/K) → ℂ) (b : Fam K) (hcl : ∀ x g, θ (x * g * x⁻¹) = θ g)
    (h : MatchesFrobeniusPowers θ b) :
    MatchesFrobeniusPowers (fun g : Gal(L/F) => (Module.finrank K L : ℂ)⁻¹ * ∑ x : Gal(L/F), ∑ y : Gal(L/K),
      if y.restrictScalars F = x⁻¹ * g * x then θ y else 0) (automorphicInductionSatake F b) := by
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  have hd := (extension_family_identities F K).down _ h
  have hdK := (extension_family_identities F K).down _ (extension_family_identities K L).unr
  refine ((hd.and hdK).and (extension_family_identities F L).unr).mono fun v hv σ hσ k => ?_
  obtain ⟨⟨hm, hk⟩, hr⟩ := hv
  obtain ⟨w, hw, hσw⟩ := hσ
  show (Module.finrank K L : ℂ)⁻¹ * ∑ x : Gal(L/F), ∑ y : Gal(L/K),
      (if y.restrictScalars F = x⁻¹ * σ ^ k * x then θ y else 0) = ((automorphicInductionSatake F b v).map (· ^ k)).sum
  rw [← powerSumHom_apply, psk_ai_eq_sum]
  have step : ∀ x : Gal(L/F), ∑ y : Gal(L/K), (if y.restrictScalars F = x⁻¹ * σ ^ k * x then θ y else 0) =
      cu F b k ((cj x w).under (𝓞 K)) := by
    intro x
    have hτ := fr_conj hσw x⁻¹
    rw [← conjPlace_eq_act_inv] at hτ
    have e : x⁻¹ * σ ^ k * x = (x⁻¹ * σ * x⁻¹⁻¹) ^ k := by rw [conj_pow, inv_inv]
    rw [e]
    exact sum_ite_restrictScalars_eq_pow θ b v k hr hm (cj x w) (by rw [under_conj_place₂, hw]) _ hτ
  rw [Finset.sum_congr rfl fun x _ => step x]
  have mp : ∀ x ∈ (Finset.univ : Finset Gal(L/F)), (cj x w).under (𝓞 K) ∈ (finite_primes_over (K := K) v).toFinset :=
    fun x _ => (finite_primes_over (K := K) v).mem_toFinset.2 (by show _ = v; rw [under_under, under_conj_place₂, hw])
  rw [← Finset.sum_fiberwise_of_maps_to mp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u.under (𝓞 F) = v := (finite_primes_over (K := K) v).mem_toFinset.1 hu
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    fib_K w u (by rw [hu', hw]) (fun w'' h'' => hr w'' (h''.trans hw)) (hk u hu'), nsmul_eq_mul]
  have : (Module.finrank K L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  push_cast
  field_simp
end cl2
end TransferCuspidality.MatchingFamilyInduction
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.MatchingFamilyInduction
section infl
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

theorem rn_pow [Normal F K] (σ : Gal(L/F)) (k : ℕ) : (σ ^ k).restrictNormal K = (σ.restrictNormal K) ^ k :=
  map_pow (AlgEquiv.restrictNormalHom K : Gal(L/F) →* Gal(K/F)) σ k

theorem rn_smul [Normal F K] (σ : Gal(L/F)) (x : 𝓞 K) :
    algebraMap (𝓞 K) (𝓞 L) (σ.restrictNormal K • x) = σ • algebraMap (𝓞 K) (𝓞 L) x :=
  RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ K (x : K))

theorem fr_res [Normal F K] {σ : Gal(L/F)} {w : Pl L} {m : ℕ} (h : Fr σ w m) :
    Fr (σ.restrictNormal K) (w.under (𝓞 K)) m := by
  intro x
  show _ ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal
  rw [Ideal.mem_comap, map_sub, map_pow, rn_smul]
  exact h _

theorem clause3 [IsGalois F L] [Normal F K] (θ : Gal(K/F) → ℂ) (a : Fam F) :
    MatchesFrobeniusPowers θ a ↔ MatchesFrobeniusPowers (fun g : Gal(L/F) => θ (g.restrictNormal K)) a := by
  have : IsGalois F K := { }
  constructor
  · intro h
    refine h.mono fun v hv σ hσ k => ?_
    obtain ⟨w, hw, hσw⟩ := hσ
    have := hv (σ.restrictNormal K) ⟨w.under (𝓞 K), by rw [under_under, hw], fr_res hσw⟩ k
    rw [← this]
    show θ ((σ ^ k).restrictNormal K) = _
    rw [rn_pow]
  · intro h
    refine (h.and (extension_family_identities F K).unr).mono fun v hvr τ hτ k => ?_
    obtain ⟨hv, hr⟩ := hvr
    obtain ⟨u, hu, hτu⟩ := hτ
    obtain ⟨w, rfl⟩ := (extension_family_identities K L).surj u
    obtain ⟨σ, hσ⟩ := fr_ex (F := F) w
    have hwv : w.under (𝓞 F) = v := (under_under (K := K) w).symm.trans hu
    rw [hwv] at hσ
    have e : σ.restrictNormal K = τ := fr_uniq (hr _ hu) (fr_res hσ) hτu
    have := hv σ ⟨w, hwv, hσ⟩ k
    rw [← this]
    show θ (τ ^ k) = θ ((σ ^ k).restrictNormal K)
    rw [rn_pow, e]
end infl
end TransferCuspidality.MatchingFamilyInduction
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.MatchingFamilyInduction
section conjn
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

def cjK [Normal F K] (x : Gal(L/F)) (σ : Gal(L/K)) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (x * σ.restrictScalars F * x⁻¹).toRingEquiv) fun c => by
    have h1 : x⁻¹ (algebraMap K L c) = algebraMap K L ((x⁻¹).restrictNormal K c) :=
      (AlgEquiv.restrictNormal_commutes _ K c).symm
    show x (σ (x⁻¹ (algebraMap K L c))) = algebraMap K L c
    rw [h1, σ.commutes, ← h1]
    exact x.apply_symm_apply _

theorem restrictScalars_conjGal [Normal F K] (x : Gal(L/F)) (σ : Gal(L/K)) :
    (cjK x σ).restrictScalars F = x * σ.restrictScalars F * x⁻¹ := AlgEquiv.ext fun _ => rfl

theorem conjGal_pow [Normal F K] (x : Gal(L/F)) (σ : Gal(L/K)) (k : ℕ) : cjK x (σ ^ k) = (cjK x σ) ^ k := by
  apply AlgEquiv.restrictScalarsHom_injective F
  show (cjK x (σ ^ k)).restrictScalars F = ((cjK x σ) ^ k).restrictScalars F
  rw [restrictScalars_conjGal, restrictScalars_pow₂, restrictScalars_pow₂, restrictScalars_conjGal, conj_pow]

theorem under_act_eq_act_restrictNormal [Normal F K] (x : Gal(L/F)) (w : Pl L) :
    (InducedFamilyMackeyFormula.act x w).under (𝓞 K) = InducedFamilyMackeyFormula.act (x.restrictNormal K) (w.under (𝓞 K)) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun c => ?_)
  show algebraMap (𝓞 K) (𝓞 L) c ∈ x • w.asIdeal ↔ c ∈ x.restrictNormal K • Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]
  have : (x.restrictNormal K)⁻¹ = (x⁻¹).restrictNormal K :=
    (map_inv (AlgEquiv.restrictNormalHom K : Gal(L/F) →* Gal(K/F)) x).symm
  rw [this, rn_smul]

theorem norm_act (ρ : Gal(K/F)) (u : Pl K) : Ideal.absNorm (InducedFamilyMackeyFormula.act ρ u).asIdeal = Ideal.absNorm u.asIdeal := by
  have h1 := ((extension_family_identities F K).deg (InducedFamilyMackeyFormula.act ρ u)).2.2
  have h2 := ((extension_family_identities F K).deg u).2.2
  rw [InducedFamilyMackeyFormula.under_act, InducedFamilyMackeyFormula.deg_act, ← h2] at h1
  unfold q at h1
  exact_mod_cast h1

theorem clause4 [IsGalois F L] [Normal F K] (θ θ' : Gal(L/K) → ℂ) (b b' : Fam K) (x : Gal(L/F))
    (hθ : ∀ y y' : Gal(L/K), y'.restrictScalars F = x * y.restrictScalars F * x⁻¹ → θ' y = θ y')
    (h : MatchesFrobeniusPowers θ b) (hc : IsGaloisConjugate (x.restrictNormal K) b b') : MatchesFrobeniusPowers θ' b' := by
  have h1 := (InducedFamilyMackeyFormula.act_tendsto (x.restrictNormal K)).eventually h
  refine (h1.and ((InducedFamilyMackeyFormula.conj_iff _ b b').1 hc)).mono fun u hu σ hσ k => ?_
  obtain ⟨hv, hb⟩ := hu
  obtain ⟨w, rfl, hσw⟩ := hσ
  have hF : FrobOver L (InducedFamilyMackeyFormula.act (x.restrictNormal K) (w.under (𝓞 K))) (cjK x σ) := by
    refine ⟨InducedFamilyMackeyFormula.act x w, under_act_eq_act_restrictNormal x w, ?_⟩
    rw [norm_act]
    show Fr ((cjK x σ).restrictScalars F) _ _
    rw [restrictScalars_conjGal]
    exact fr_conj (actsAsPowerModulo_restrictScalars_iff.1 hσw) x
  rw [hθ (σ ^ k) (cjK x (σ ^ k)) (by rw [restrictScalars_conjGal]), conjGal_pow, hv _ hF k, hb]
end conjn
end TransferCuspidality.MatchingFamilyInduction
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
theorem matchingFunctoriality_of_classFunctionMatching : ClassFunctionMatching → MatchingFunctoriality := by
  intro _ F K L _ _ _ _ _ _ _ _ _ _ hG
  refine ⟨fun θ a h => MatchingFamilyInduction.clause1 θ a h, fun θ b hc h => MatchingFamilyInduction.clause2 θ b hc h, ?_, ?_⟩
  · intro _ θ a
    exact MatchingFamilyInduction.clause3 θ a
  · intro _ θ θ' b b' x hθ h hc
    exact MatchingFamilyInduction.clause4 θ θ' b b' x hθ h hc
end TransferCuspidality
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem finite_galois_character_reciprocity : TransferCuspidality.FiniteGaloisCharacterReciprocity := by
  intro F L _ _ _ _ _ hG χ
  obtain ⟨c, hc, h⟩ := TransferCuspidality.ArtinReciprocityCharacter.artin (F := F) (K := L) χ
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with v hv σ hσ k
  obtain ⟨w, hw, hx⟩ := hσ
  have e : c v = χ σ := hv w hw σ (fun x => by
    have e1 : Ideal.under (𝓞 F) w.asIdeal = v.asIdeal := congrArg HeightOneSpectrum.asIdeal hw
    have := hx x
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at this
    rw [e1]
    exact this)
  simp [sing, e]
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.GaloisCharacterFrobeniusContinuity
variable {F : Type} [Field F] [NumberField F]

theorem frob_res (K : IntermediateField F (AlgebraicClosure F)) [NumberField K] [IsGalois F K] (v : Pl F)
    (σ : Gal(AlgebraicClosure F/F)) (h : NonSolubleDescent.IsFrobeniusOverPlace₂ v σ) : FrobOver K v (σ.restrictNormal K) := by
  obtain ⟨P, hP, hu, hx⟩ := h
  have huu : (P.under (𝓞 K)).under (𝓞 F) = v.asIdeal := by
    rw [Ideal.under_under]; exact hu
  have hne : P.under (𝓞 K) ≠ ⊥ := by
    intro hb
    apply v.ne_bot
    rw [← huu, hb]
    exact (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)))
  have hm : (P.under (𝓞 K)).IsPrime := inferInstance
  refine ⟨⟨P.under (𝓞 K), hm, hne⟩, ?_, fun x => ?_⟩
  · apply HeightOneSpectrum.ext
    exact huu
  · change _ ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure F))) P
    rw [Ideal.mem_comap, map_sub, map_pow]
    have key : algebraMap (𝓞 K) (𝓞 (AlgebraicClosure F)) ((σ.restrictNormal K) • x) =
        σ • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure F)) x := by
      apply RingOfIntegers.ext
      change algebraMap K (AlgebraicClosure F) ((σ.restrictNormal K) (x : K)) = σ (algebraMap K (AlgebraicClosure F) (x : K))
      exact AlgEquiv.restrictNormal_commutes σ K (x : K)
    rw [key]
    exact hx _

theorem frob_ex (v : Pl F) : ∃ σ : Gal(AlgebraicClosure F/F), NonSolubleDescent.IsFrobeniusOverPlace₂ v σ := by
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  exact ⟨Φ.σ, Φ.P, Φ.prime, Φ.lies.over.symm, Φ.frob⟩

omit [NumberField F] in
theorem cont_scalar (χ : Gal(AlgebraicClosure F/F) →* ℂˣ) (h : Continuous χ) :
    Continuous ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ) := by
  have hs : Continuous (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have hu : Continuous (Matrix.GeneralLinearGroup.scalar (Fin 1) : ℂˣ →* GL (Fin 1) ℂ) :=
    Continuous.units_map _ hs
  exact hu.comp h

end TransferCuspidality.GaloisCharacterFrobeniusContinuity
namespace TransferCuspidality
theorem continuous_galois_character_reciprocity : ClassFunctionMatching → FiniteGaloisCharacterReciprocity → FiniteLevelGaloisComparison → AbsoluteGaloisCharacterReciprocity := by
  intro _ hR hL F _ _ χ hχ
  obtain ⟨K, _, _, ρ', hρ⟩ := (hL F 1).1 ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ) (GaloisCharacterFrobeniusContinuity.cont_scalar χ hχ)
  let χ' : Gal(K/F) →* ℂˣ := Matrix.GeneralLinearGroup.det.comp ρ'
  have hχ' : ∀ g, χ g = χ' (g.restrictNormal K) := by
    intro g
    have h1 := congrArg Matrix.GeneralLinearGroup.det (hρ g)
    simpa [χ', Matrix.GeneralLinearGroup.det_scalar] using h1
  obtain ⟨c, hc, hm⟩ := hR F K ‹_› χ'
  refine ⟨c, hc, ?_⟩
  filter_upwards [hm] with v hv
  refine ⟨GaloisCharacterFrobeniusContinuity.frob_ex v, fun σ hσ => ?_⟩
  have := hv _ (GaloisCharacterFrobeniusContinuity.frob_res K v σ hσ) 1
  simpa [sing, hχ'] using this.symm
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FiniteLevelFrobenius
variable {F : Type} [Field F] [NumberField F]

theorem frobRes (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)] (v : Pl F)
    (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) :
    FrobOver L v ((Φ.σ : Gal(AlgebraicClosure F/F)).restrictNormal L) := by
  have huu : (Φ.P.under (𝓞 L)).under (𝓞 F) = v.asIdeal := by
    rw [Ideal.under_under]; exact Φ.lies.over.symm
  have hne : Φ.P.under (𝓞 L) ≠ ⊥ := by
    intro hb
    apply v.ne_bot
    rw [← huu, hb]
    exact (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)))
  have hp := Φ.prime
  have hm : (Φ.P.under (𝓞 L)).IsPrime := inferInstance
  refine ⟨⟨Φ.P.under (𝓞 L), hm, hne⟩, ?_, fun x => ?_⟩
  · apply HeightOneSpectrum.ext
    exact huu
  · change _ ∈ Ideal.comap (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure F))) Φ.P
    rw [Ideal.mem_comap, map_sub, map_pow]
    have key : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure F))
        (((Φ.σ : Gal(AlgebraicClosure F/F)).restrictNormal L) • x) =
        (Φ.σ : Gal(AlgebraicClosure F/F)) • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure F)) x := by
      apply RingOfIntegers.ext
      change algebraMap L (AlgebraicClosure F) (((Φ.σ : Gal(AlgebraicClosure F/F)).restrictNormal L) (x : L)) =
        (Φ.σ : Gal(AlgebraicClosure F/F)) (algebraMap L (AlgebraicClosure F) (x : L))
      exact AlgEquiv.restrictNormal_commutes _ L (x : L)
    rw [key]
    exact Φ.frob _

theorem clause1 (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (hc : Continuous ρ) :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : NumberField L) (_ : IsGalois F L)
      (ρ' : Gal(L/F) →* GL (Fin N) ℂ), ∀ g, ρ g = ρ' (g.restrictNormal L) := by
  obtain ⟨M, hM, hρ⟩ := (ArtinSatoTate.openKer F (AlgebraicClosure F) N ρ).1.1 hc
  let L := IntermediateField.normalClosure F M (AlgebraicClosure F)
  have hfd : FiniteDimensional F L := inferInstance
  have hnf : NumberField L := NumberField.of_module_finite F L
  have hg : IsGalois F L := IsGalois.mk
  have hker : (AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) L).ker ≤ ρ.ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    intro σ hσ
    exact hρ σ (IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure M) hσ)
  have hs := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := AlgebraicClosure F)
  refine ⟨L, hnf, hg, (AlgEquiv.restrictNormalHom L).liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨ρ, hker⟩, fun g => ?_⟩
  exact ((AlgEquiv.restrictNormalHom L).liftOfRightInverse_comp_apply _ _ ⟨ρ, hker⟩ g).symm

theorem charpoly_eq_of_isConj₂ {N : ℕ} (A B : GL (Fin N) ℂ) (h : IsConj A B) : A.val.charpoly = B.val.charpoly := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc, Units.val_mul, Units.val_mul]
  simp [Matrix.coe_units_inv]

theorem conjMap {G H : Type} [Group G] [Group H] (f : G →* H) {a b : G} (h : IsConj a b) :
    IsConj (f a) (f b) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨f c, by rw [← map_inv, ← map_mul, ← map_mul, hc]⟩

theorem clause2 (hM : ClassFunctionMatching) (N : ℕ) (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (ρ' : Gal(L/F) →* GL (Fin N) ℂ)
    (h : ∀ g, ρ g = ρ' (g.restrictNormal L)) :
    Continuous ρ ∧ ρ.range = ρ'.range ∧ ∀ b, OfGal ρ b ↔ MatchesFrobeniusPowers (trc ρ') b := by
  have hMat : ClassFunctionMatchingOver F L := hM F L inferInstance
  have hc : Continuous ρ := by
    apply (ArtinSatoTate.openKer F (AlgebraicClosure F) N ρ).1.2
    let f := IsScalarTower.toAlgHom F L (AlgebraicClosure F)
    have hfd : FiniteDimensional F f.fieldRange := f.toLinearMap.finiteDimensional_range
    refine ⟨f.fieldRange, hfd, fun σ hσ => ?_⟩
    rw [h]
    have h1 : σ.restrictNormal L = 1 := by
      ext x
      apply (algebraMap L (AlgebraicClosure F)).injective
      rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.one_apply]
      have hx : algebraMap L (AlgebraicClosure F) x ∈ f.fieldRange := ⟨x, rfl⟩
      exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ _ hx
    rw [h1, map_one]
  refine ⟨hc, ?_, fun b => ?_⟩
  · ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.restrictNormal L, (h g).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
        (E := AlgebraicClosure F) s
      refine ⟨g, ?_⟩
      rw [h]
      exact congrArg ρ' hg
  · rw [hMat.roots]
    constructor
    · rintro ⟨-, hev⟩
      filter_upwards [hev, hMat.conj] with v hv hcj σ hσ
      obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
      have h0 := frobRes L v Φ
      rw [hv Φ, h, charpoly_eq_of_isConj₂ _ _ (conjMap ρ' (hcj _ _ h0 hσ))]
    · intro hm
      refine ⟨hc, ?_⟩
      filter_upwards [hm] with v hv Φ
      rw [h]
      exact hv _ (frobRes L v Φ)

end TransferCuspidality.FiniteLevelFrobenius
namespace TransferCuspidality

theorem auxiliaryStatement_holds : ClassFunctionMatching → FiniteLevelGaloisComparison := fun hM _ _ _ N =>
  ⟨fun ρ hc => FiniteLevelFrobenius.clause1 N ρ hc, fun L _ _ _ _ _ _ ρ ρ' h => FiniteLevelFrobenius.clause2 hM N L ρ ρ' h⟩

end TransferCuspidality
end
end
section
namespace TransferCuspidality.CuspidalityAssembly
theorem matchingFunctoriality₂ : MatchingFunctoriality := matchingFunctoriality_of_classFunctionMatching classFunctionMatching₂
theorem finite : FiniteLevelGaloisComparison := auxiliaryStatement_holds classFunctionMatching₂
theorem artinP : ArtinPoleOrderFormula := artin_poleOrder_eq_dim_invariants localIsogenyCalculus_holds classFunctionMatching₂ matchingFunctoriality₂ finite_galois_character_reciprocity
theorem artinQ : ArtinGaloisTypePairing := artin_galoisType_pairing_formula localIsogenyCalculus_holds classFunctionMatching₂ artinP
theorem soluble : SolubleGaloisTypeClosure := solubleGaloisTypeClosure_of_matching classFunctionMatching₂ matchingFunctoriality₂ finite_order_character_is_galois finite induced_representation_exists soluble_tower_closure
theorem classification : JacquetShalikaClassification := jacquetShalika_classification localIsogenyCalculus_holds rsf
theorem mackeyAll : Mackey := mackey localIsogenyCalculus_holds adjAll baseChangeInductionTransitive_holds local_mackey_formula
theorem galIrrAll : GalIrr := galIrr localIsogenyCalculus_holds classFunctionMatching₂ artinQ finiteGroupCharacterTheory finite
theorem types (t : AdmissibleTransfers) (m : Main) : GalType := galType localIsogenyCalculus_holds classFunctionMatching₂ finite m.2.2.1
  (galDih localIsogenyCalculus_holds classFunctionMatching₂ matchingFunctoriality₂ finite_galois_character_reciprocity finite_order_character_is_galois artinQ finiteGroupCharacterTheory (cheb artinQ) finite)
  (galOrd localIsogenyCalculus_holds t classFunctionMatching₂ artinP (cheb artinQ) finite (poly localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds towerClebschGordanLaws_holds core (first t)))
theorem extraOf (t : AdmissibleTransfers) (m : Main) (b : SolubleTowers.BaseChange) (s : StrongArtinSoluble) (d : NonSolubleDescent.NonSolubleDescentTheorem) : Extra :=
  ⟨classification, adTwist localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds tensorGL2GL2EqualAdjoint_holds,
    icoPair localIsogenyCalculus_holds t modAll representation_family_dictionary basedRingBasicLemmas_holds towerClebschGordanLaws_holds core (first t) m.2.2.2.2.1, mackeyAll, mackeyAdm localIsogenyCalculus_holds adjAll t admissibleOfComposite_holds mackeyAll,
    fun F L _ _ _ _ _ g h f a p n => ⟨primeRank_baseChange_not_cuspidal_induced localIsogenyCalculus_holds adjAll t suba d F L g h f a p n, fun ⟨K, μ, e, θ, χ, h1, h2, h3⟩ =>
      primeRank_baseChange_of_induced localIsogenyCalculus_holds adjAll t suba baseChangeInductionTransitive_holds rk1 (continuous_galois_character_reciprocity classFunctionMatching₂ finite_galois_character_reciprocity finite) F L g h f a p n K μ e θ χ h1 h2 h3⟩,
    galIrrAll, types t m, finArtin localIsogenyCalculus_holds adjAll (cyc b) admissibleOfPrimeCyclic_holds m.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2.1 critAll soluble
      (desc localIsogenyCalculus_holds adjAll (cyc b) s classFunctionMatching₂ matchingFunctoriality₂ artinQ finiteGroupCharacterTheory invariant_irreducible_extends soluble_tower_closure finite soluble)⟩
theorem satakeCuspidality_of_transfers (t : AdmissibleTransfers) (t2 : AdmissibleSecondCondition) (m : Main) : SatakeCuspidality.Thm := satakeCuspidality_of_pole_criterion localIsogenyCalculus_holds t classification m (cusp_iff_pole_eventually localIsogenyCalculus_holds rsf t2)
end TransferCuspidality.CuspidalityAssembly
end
section
namespace TransferCuspidality.R
open TransferCuspidality.CuspidalityAssembly
theorem basic_representation_family_dictionary : SatakeFamilyBasics := rd0 localIsogenyCalculus_holds AutomorphicRepComparison.checks
theorem twists : TwistCriterion := twistCriterion_of_satakeFamilyBasics basic_representation_family_dictionary (twa AutomorphicRepComparison.checks) twist_exists_unitary_cuspidal
theorem mainOf (k : AutomorphicRepComparison.AutomorphicHypotheses) (d : AutomorphicRepComparison.AdmissibleModelClauses) (l : LocalCorrespondence.LLC) (t : AdmissibleTransfers) (b : SolubleTowers.BaseChange) (m : TransferCuspidality.Main) (e : Extra) : Main :=
  have r1 := rd1 k criterion
  have r2 := rd2 k d criterion basic_representation_family_dictionary r1
  have r3 := rd3 localIsogenyCalculus_holds basic_representation_family_dictionary r1
  have r4 := rd4 localIsogenyCalculus_holds basic_representation_family_dictionary r1 r2 r3
  have sc := m.2.2.1
  have ty := typ localIsogenyCalculus_holds basic_representation_family_dictionary twists r4 (icosahedralCriterionRankThree localIsogenyCalculus_holds t modAll representation_family_dictionary core (first t)) sc m.2.2.2.2.1
  ⟨l, fun a ε rec h F _ _ => ⟨ePole localIsogenyCalculus_holds m.1 basic_representation_family_dictionary r1 r3 a ε rec h F, fun hF =>
    ⟨eSym localIsogenyCalculus_holds basic_representation_family_dictionary r4 ty sc m.2.2.2.1 a ε rec h F hF,
      eMore localIsogenyCalculus_holds t basic_representation_family_dictionary twists r4 ty (infl k) sc e.2.1 a ε rec h F hF,
      eGal localIsogenyCalculus_holds basic_representation_family_dictionary r1 ty contragredient_arithmetic_frobenius e.2.2.2.2.2.2.2.1 a ε rec h F hF,
      eTen localIsogenyCalculus_holds t basic_representation_family_dictionary twists r4 ty m.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1 a ε rec h F hF,
      eSelf localIsogenyCalculus_holds admissibleOfPrimeCyclic_holds basic_representation_family_dictionary r4 ty m.2.2.2.2.2.2.1 a ε rec h F hF, fun K _ _ _ hK =>
      have x := eExt localIsogenyCalculus_holds adjAll basic_representation_family_dictionary twists r4 critAll m.2.2.2.2.2.2.2.2.2.2.2.1 sc a ε rec h F hF K hK
      have y := eCyc localIsogenyCalculus_holds adjAll (cyc b) admissibleOfComposite_holds basic_representation_family_dictionary twists r1 r2 r3 r4 cjb critAll m.2.2.2.2.2.2.2.2.2.2.2.2
        e.2.2.2.2.1 a ε rec h F hF K hK
      ⟨x.1, x.2.1, x.2.2, y.1, y.2⟩⟩⟩⟩
end TransferCuspidality.R
end
