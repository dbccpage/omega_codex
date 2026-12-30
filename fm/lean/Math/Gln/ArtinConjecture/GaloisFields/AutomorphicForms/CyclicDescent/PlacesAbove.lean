import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.QuadraticExtension
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.WeierstrassTwists
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {F E : Fld} [NumberField F] [NumberField E]

abbrev pl (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : RamanujanSelberg.Pl K := TotallyRealModularity.pl K P hP

theorem asIdeal_pl_eq_under (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : (pl K P hP).asIdeal = P.under (𝓞 K) := rfl

theorem eq_place_of_asIdeal_eq {K : Fld} [NumberField K] {P : Ideal Zb} {v : RamanujanSelberg.Pl K} (hP : P.IsMaximal)
    (h : v.asIdeal = P.under (𝓞 K)) : v = pl K P hP := HeightOneSpectrum.ext h

theorem inc (h : F ≤ E) : letI := ArtinGalois.alg h; IsScalarTower F E Qb :=
  letI := ArtinGalois.alg h; IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem under_place₂ (h : F ≤ E) {P : Ideal Zb} (hP : P.IsMaximal) :
    letI := ArtinGalois.alg h; (pl E P hP).under (𝓞 F) = pl F P hP := by
  letI := ArtinGalois.alg h
  haveI := inc h
  exact HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 E) P)

theorem exists_eq_place {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) : ∃ (P : Ideal Zb) (hP : P.IsMaximal), v = pl K P hP := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K v
  exact ⟨P, hP, HeightOneSpectrum.ext e.symm⟩

theorem off_ev {K : Fld} [NumberField K] (B : Finset ℕ) {Q : RamanujanSelberg.Pl K → Prop}
    (h : ∀ P hP, Off B P → Q (pl K P hP)) : ∀ᶠ v in cofinite, Q v := by
  filter_upwards [TotallyRealModularity.FrobeniusRootsBaseChange.off_ae (T := K) B] with v hv
  have e : pl K (WeilDeligneTheory.ptV K v).P (WeilDeligneTheory.ptV K v).max = v := HeightOneSpectrum.ext (WeilDeligneTheory.ptV K v).ov
  exact e ▸ h _ _ hv

theorem ev_off {K : Fld} [NumberField K] {Q : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Q (pl K P hP) := by
  refine ⟨(eventually_cofinite.1 h).toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun P hP o => ?_⟩
  by_contra hq
  have h' : (Ideal.absNorm (pl K P hP).asIdeal : 𝓞 K) ∈ P.under (𝓞 K) := Ideal.absNorm_mem _
  have h0 : Ideal.absNorm (pl K P hP).asIdeal ≠ 0 := fun x => (pl K P hP).ne_bot (Ideal.absNorm_eq_zero_iff.1 x)
  have h1 : ((Ideal.absNorm (pl K P hP).asIdeal : ℕ) : Zb) ∈ P := by simpa using h'
  have key : ∀ L : List ℕ, ((L.prod : ℕ) : Zb) ∈ P → ∃ l ∈ L, (l : Zb) ∈ P := fun L => by
    induction L with
    | nil => intro x; exact absurd ((P.eq_top_iff_one).2 (by simpa using x)) hP.ne_top
    | cons a L ih =>
      intro x
      rw [List.prod_cons, Nat.cast_mul] at x
      rcases hP.isPrime.mem_or_mem x with y | y
      · exact ⟨a, List.mem_cons_self, y⟩
      · obtain ⟨l, hl, hl'⟩ := ih y; exact ⟨l, List.mem_cons_of_mem _ hl, hl'⟩
  obtain ⟨l, hl, hl'⟩ := key _ ((Nat.prod_primeFactorsList h0).symm ▸ h1)
  exact o l (Finset.mem_biUnion.2 ⟨_, (eventually_cofinite.1 h).mem_toFinset.2 hq, List.mem_toFinset.2 hl⟩)
    (Nat.prime_of_mem_primeFactorsList hl) hl'

def IsUnramifiedExtensionAt (F E : Fld) (P : Ideal Zb) : Prop := Ine P ⊓ Gal F ≤ Gal E

theorem exists_finset_unramified_off (F E : Fld) [NumberField E] : ∃ B : Finset ℕ, ∀ P, P.IsMaximal → Off B P → IsUnramifiedExtensionAt F E P := by
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram E inferInstance
  exact ⟨B, fun P hP o g hg => hB P hP o hg.1⟩

variable {e : ℕ}

theorem conj_mem_gal_of_cyclic (hc : CycExt e F E) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal E) : g * h * g⁻¹ ∈ Gal E :=
  mem_Gal.2 fun x hx => by
    show g (h (g⁻¹ x)) = x
    rw [mem_Gal.1 hh _ (hc.2.2.2.1 _ ((Gal F).inv_mem hg) x hx)]
    exact g.apply_symm_apply x

theorem pow_mem_iff (hc : CycExt e F E) {g h : G} (hg : g ∈ Gal F) : g * h * g⁻¹ ∈ Gal E ↔ h ∈ Gal E :=
  ⟨fun x => by simpa [mul_assoc] using conj_mem_gal_of_cyclic hc ((Gal F).inv_mem hg) x, conj_mem_gal_of_cyclic hc hg⟩

theorem isUnramifiedExtensionAt_smul (hc : CycExt e F E) {P : Ideal Zb} {h : G} (hh : h ∈ Gal F) (u : IsUnramifiedExtensionAt F E P) : IsUnramifiedExtensionAt F E (h • P) :=
  fun g hg => by
    have a : h⁻¹ * g * h ∈ Ine P := by
      have := EllipticTateModule.TeichmullerQuadraticTwisting.conj_mem_inertia_smul_of_mem h⁻¹ hg.1
      rwa [inv_inv, inv_smul_smul] at this
    have := conj_mem_gal_of_cyclic hc hh (u ⟨a, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hh) hg.2) hh⟩)
    simpa [mul_assoc] using this

def dg (E : Fld) (e : ℕ) (g : G) : ℕ := if g ∈ Gal E then 1 else e

theorem frob_up (he : e.Prime) (hc : CycExt e F E) (hpow : ∀ g ∈ Gal F, g ^ e ∈ Gal E) {P : Ideal Zb}
    (hP : P.IsMaximal) (u : IsUnramifiedExtensionAt F E P) {g : G} (h : IsFrob F P g) :
    GaloisComparison.qq E P = GaloisComparison.qq F P ^ dg E e g ∧ IsFrob E P (g ^ dg E e g) := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hc.1 P
  unfold dg
  split_ifs with m
  · have w : g ∈ WeilDeligneTheory.WW E P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) hc.1 ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
    have d := WeilDeligneTheory.deg_sub hc.1 hf w
    rw [WeilDeligneTheory.deg_frob h] at d
    obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
    rw [pow_one g]
    exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩
  · have w0 : g ^ e ∈ WeilDeligneTheory.WW F P := Subgroup.pow_mem _ (WeilDeligneTheory.mem_weilGroup_of_isFrob h) e
    have w : g ^ e ∈ WeilDeligneTheory.WW E P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) hc.1 ▸ Subgroup.mem_inf.2 ⟨w0, hpow g h.1⟩
    have d := WeilDeligneTheory.deg_sub hc.1 hf w
    have dp : ∀ k : ℕ, WeilDeligneTheory.deg F P (g ^ k) = k := fun k => by
      induction k with
      | zero =>
        have := WeilDeligneTheory.deg_mul (k := F) (P := P) (one_mem (WeilDeligneTheory.WW F P)) (one_mem (WeilDeligneTheory.WW F P))
        rw [one_mul] at this
        rw [pow_zero]
        push_cast
        linarith
      | succ k ih => rw [pow_succ, WeilDeligneTheory.deg_mul (Subgroup.pow_mem _ (WeilDeligneTheory.mem_weilGroup_of_isFrob h) k) (WeilDeligneTheory.mem_weilGroup_of_isFrob h), ih,
          WeilDeligneTheory.deg_frob h]; push_cast; rfl
    rw [dp] at d
    have f1 : f ≠ 1 := by
      rintro rfl
      obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob E P
      have d' := WeilDeligneTheory.deg_sub hc.1 hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)
      rw [WeilDeligneTheory.deg_frob hψ] at d'
      have := u (WeilDeligneTheory.frob_dec h (WeilDeligneTheory.weilGroup_le_of_le hc.1 (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)))
      rw [d', mul_mem_cancel_right hψ.1] at this
      exact m (by simpa using this)
    obtain rfl : f = e := ((Nat.dvd_prime he).1 (Int.natCast_dvd_natCast.1 ⟨_, d⟩)).resolve_left f1
    refine ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 ?_⟩
    have : (f : ℤ) ≠ 0 := by exact_mod_cast he.ne_zero
    exact mul_left_cancel₀ this (by rw [mul_one]; exact d.symm)

theorem places_over_place (he : e.Prime) (hc : CycExt e F E) (hpow : ∀ g ∈ Gal F, g ^ e ∈ Gal E) {P : Ideal Zb}
    (hP : P.IsMaximal) (u : IsUnramifiedExtensionAt F E P) {g : G} (hg : IsFrob F P g) (w : RamanujanSelberg.Pl E) :
    letI := ArtinGalois.alg hc.1; w.under (𝓞 F) = pl F P hP →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = dg E e g ∧
      ∃ h ∈ Gal F, ∃ hQ : (h • P).IsMaximal, w = pl E (h • P) hQ ∧
        IsFrob E (h • P) ((h * g * h⁻¹) ^ dg E e g) ∧ IsFrob F (h • P) (h * g * h⁻¹) := by
  letI := ArtinGalois.alg hc.1
  haveI := inc hc.1
  intro hw
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_place w
  haveI := hP.isPrime
  haveI := hQ.isPrime
  obtain ⟨h, hh, rfl⟩ := CharactersWithLocalConditions.trans_primes F P Q (by
    have := congrArg HeightOneSpectrum.asIdeal ((under_place₂ hc.1 hQ).symm.trans hw)
    exact this.symm)
  have hF : IsFrob F (h • P) (h * g * h⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hh hg
  have hd : dg E e (h * g * h⁻¹) = dg E e g := if_congr (pow_mem_iff hc hh) rfl rfl
  obtain ⟨hq, hE⟩ := frob_up he hc hpow hQ (isUnramifiedExtensionAt_smul hc hh u) hF
  rw [hd] at hq hE
  refine ⟨?_, ?_, h, hh, hQ, rfl, hE, hF⟩
  · show ((h • P).under (𝓞 E)).ramificationIdx (𝓞 F) = 1
    rw [WeilDeligneTheory.ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact Subgroup.relIndex_eq_one.2 (isUnramifiedExtensionAt_smul hc hh u)
  · have : (pl E _ hQ).asIdeal.LiesOver (pl F _ hQ).asIdeal := ⟨by rw [← under_place₂ hc.1 hQ]; rfl⟩
    have := (pl E _ hQ).isPrime
    have e' := Ideal.absNorm_pow_inertiaDeg (pl F _ hQ).asIdeal (pl E _ hQ).asIdeal
    exact Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ F (h • P)) (e'.trans hq)

theorem sph_of_eventually_sat {K : Fld} [NumberField K] {S : RamanujanSelberg.RealIsobaricSum K} (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ a, S.HasIsobaricSatakeParameters v a)
    (i : Fin S.r) : Sph (S.f i).φ := h.mono fun _ ⟨_, b, hb, _⟩ => ⟨b i, hb i⟩

theorem exists_baseChange_class (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (c : Cl F) :
    ∃ M : Multiset (Cl E), letI := ArtinGalois.alg hc.1; ∀ w : RamanujanSelberg.Pl E, Good c (w.under (𝓞 F)) →
      GoodM M w ∧ P M w = (par c (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨S, hw, hS⟩ := hbc F E hc.1 hF ⟨e, he, hc⟩ c.rep.1 c.rep.2
  obtain ⟨-, hU, -, -⟩ := hw
  obtain ⟨B, hB⟩ := ev_off (good_ae c)
  have hs : ∀ i, Sph (S.f i).φ := sph_of_eventually_sat (off_ev B fun P hP o =>
    ⟨_, hS _ _ (satakeParams_sat (show Good c ((pl E P hP).under (𝓞 F)) by rw [under_place₂ hc.1 hP]; exact hB P hP o))⟩)
  exact ⟨cls S hs, fun w hw => cls_sat hU hs (hS w _ (satakeParams_sat hw))⟩

def multisetPairwiseMul (X W : Multiset ℂ) : Multiset ℂ := X.bind fun x => W.map (x * ·)
def CyclicCharacterFrobeniusParams (E : Fld) (e : ℕ) (g : G) : Multiset ℂ :=
  if g ∈ Gal E then Multiset.replicate e 1 else Polynomial.nthRoots e 1

theorem multisetPairwiseMul_replicate_one (X : Multiset ℂ) (k : ℕ) : multisetPairwiseMul X (Multiset.replicate k 1) = k • X := by
  induction X using Multiset.induction_on with
  | empty => simp [multisetPairwiseMul]
  | cons a X ih =>
    simp only [multisetPairwiseMul, Multiset.cons_bind] at ih ⊢
    rw [ih]
    simp [Multiset.map_replicate, Multiset.nsmul_singleton, ← Multiset.singleton_add]

theorem pow_bind (X : Multiset ℂ) {k : ℕ} (hk : 0 < k) :
    (X.map (· ^ k)).bind (Polynomial.nthRoots k) = multisetPairwiseMul X (Polynomial.nthRoots k 1) := by
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun x _ => ?_
  have hz := Complex.isPrimitiveRoot_exp k hk.ne'
  rw [hz.nthRoots_eq (α := x) rfl, hz.nthRoots_eq (α := 1) (one_pow k), Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp [mul_comm]

end ArtinGaloisProofs.b1_b91
