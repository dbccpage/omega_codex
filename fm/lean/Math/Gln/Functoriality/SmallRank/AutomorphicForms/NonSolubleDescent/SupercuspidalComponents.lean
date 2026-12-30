import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.CorrespondenceFromIsometry
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Cuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.QuadraticRoot
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent.SupercuspidalWeilCharacters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

def IrH (H J : Subgroup G) (n : ℕ) (θ : G → ℂ) : Prop := ∃ σ : H →* WeilDeligneTheory.Mat n ℂ,
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : H, (g : G) ∈ J → (g : G) ∈ Gal N → σ g = 1) ∧ Irred σ ∧ WeilDeligneTheory.ch σ = θ

theorem exists_singleton_of_innerProduct_eq_one {x : Pt} {T : Multiset (Cl x)} (h : ip T T = 1) : ∃ c, T = {c} := by
  have le : ∀ U : Multiset (Cl x), (∀ a ∈ U, a ∈ T) → U.card ≤ ip U T := fun U => by
    induction U using Multiset.induction_on with
    | empty => simp
    | cons a U ih =>
      intro m
      have h1 := ih fun b hb => m b (Multiset.mem_cons_of_mem hb)
      have h2 := Multiset.one_le_count_iff_mem.2 (m a (Multiset.mem_cons_self _ _))
      simp only [ip, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h1 ⊢
      omega
  have h1 := le T fun _ m => m
  have h0 : T ≠ 0 := fun z => by simp [z, ip] at h
  have := Multiset.card_pos.2 h0
  exact Multiset.card_eq_one.1 (by omega)

theorem loc_sc (I : AutomorphicTensorProduct.In) (x2 : TotallyRealFunctoriality.X2) (S : SupercuspidalCorrespondenceExists) (RS : RecS) (RF' : ReciprocityFamilyProperties) (A : GaloisWeilCharacterProperties) (Is : LocalLanglandsCorrespondence.Iso)
    {L F' L' : Fld} [NumberField L] [NumberField F'] [NumberField L'] (h : L ≤ F') (h' : L ≤ L') (tL : TotallyRealFunctoriality.IsTotallyRealOrCM₂ L)
    (tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F') (tL' : TotallyRealFunctoriality.IsTotallyRealOrCM₂ L') {X : Isob L} {π' : CF F'} {A' : Isob L'} (uX : AutomorphicTensorProduct.Unit X) (u' : π'.f.Unitary)
    (uA : AutomorphicTensorProduct.Unit A') (W : WBC h X {π'}) (W' : WBC h' X A') (P : Ideal Zb) (hP : P.IsMaximal)
    (e : AutomorphyLiftingStatement.loc L' P = AutomorphyLiftingStatement.loc F' P) (sc : SCusp (π'.f.loc (PolarisedDeformation.pt F' P hP).v)) :
    ∃ ρ : CF L', A' = {ρ} ∧ SCusp (ρ.f.loc (PolarisedDeformation.pt L' P hP).v) := by
  have r1 := (x2 L F' h tL tF X {π'} uX (fun a m => by rw [Multiset.mem_singleton.1 m]; exact u')).1 W P hP
  have r2 := (x2 L L' h' tL tL' X A' uX uA).1 W' P hP
  have gg : ∀ g ∈ Dec P, g ∈ Gal L' ↔ g ∈ Gal F' := fun g hg => by
    simpa [AutomorphyLiftingStatement.loc, hg] using SetLike.ext_iff.1 e g
  have eW : (PolarisedDeformation.pt L' P hP).W = (PolarisedDeformation.pt F' P hP).W := by
    rw [(WeilDeligneTheory.weil.sub (PolarisedDeformation.pt L P hP) (PolarisedDeformation.pt L' P hP) ⟨h', rfl⟩).1, (WeilDeligneTheory.weil.sub (PolarisedDeformation.pt L P hP) (PolarisedDeformation.pt F' P hP) ⟨h, rfl⟩).1]
    ext g
    exact and_congr_right fun m => gg g ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt L P hP)).2 m).1
  have eI : LocalInertiaGroup L' P = LocalInertiaGroup F' P := by
    have d : ∀ (k : Fld) [NumberField k], ∀ g ∈ LocalInertiaGroup k P, g ∈ Dec P := fun k _ g m =>
      ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt k P hP)).2 ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt k P hP)).1 m)).1
    ext g
    exact ⟨fun m => ⟨m.1, (gg g (d _ g m)).1 m.2⟩, fun m => ⟨m.1, (gg g (d _ g m)).2 m.2⟩⟩
  have eθ : wI (PolarisedDeformation.pt L' P hP) A' = wI (PolarisedDeformation.pt F' P hP) {π'} := by rw [r1, r2, eW]
  have gl := (I.glob F' _ π'.f (PolarisedDeformation.pt F' P hP).v π'.2).1
  have cu : Cu (x := PolarisedDeformation.pt F' P hP) (cl (π'.f.loc (PolarisedDeformation.pt F' P hP).v)) :=
    LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := PolarisedDeformation.pt F' P hP) ⟨⟨0, π'.2⟩⟩ gl sc
  have s1 : sP {π'} P hP = {cl (x := PolarisedDeformation.pt F' P hP) (π'.f.loc (PolarisedDeformation.pt F' P hP).v)} := by
    rw [sP, Multiset.singleton_bind]; exact cu.supp
  have sp : ∀ (k : Fld) [NumberField k] (Y : Isob k), Sp (ReciprocityFamily (PolarisedDeformation.pt k P hP)) (sP Y P hP, wI (PolarisedDeformation.pt k P hP) Y) := fun k _ Y =>
    .base _ ⟨LocalLanglandsCorrespondence.pg.cus_sP_holds Y P hP, LocalLanglandsCorrespondence.bct.wI_eq_sum_wc_sP S I.glob RS hP Y⟩
  have pre : ∀ x : Pt, Pre (psi x) (ReciprocityFamily x) := fun x => (RF' S x _ (WeilDeligneTheory.F.psi_good x)).1
  have p1 := sp F' {π'}
  rw [s1] at p1
  have ir := (LocalLanglandsCorrespondence.asm.cu_and_irC_of_sp A Is (pre _) p1).2
  generalize dm _ = n at ir
  have ir' : IrC (PolarisedDeformation.pt L' P hP) n (wI (PolarisedDeformation.pt L' P hP) A') := by
    have : IrH (PolarisedDeformation.pt F' P hP).W (LocalInertiaGroup F' P) _ _ := ir
    rw [← eW, ← eI, ← eθ] at this
    exact this
  have m := ((A _ _ _ _ _).2.1 ir').2.2.2.2 ir'
  rw [if_pos rfl] at m
  have p2 := sp L' A'
  obtain ⟨c, hc⟩ := exists_singleton_of_innerProduct_eq_one (((Is _ _ _ (pre _) _ p2).2.2 _ p2).2.trans m)
  have cc : Cu c := LocalLanglandsCorrespondence.pg.cus_sP_holds A' P hP c (by rw [show sP A' P hP = {c} from hc]; exact Multiset.mem_singleton_self _)
  obtain ⟨ρ, e1, e2⟩ := AutomorphicTensorProduct.one_of_sup I (w := (PolarisedDeformation.pt L' P hP).v) (T := A') (c := c) cc hc
  refine ⟨ρ, e1, LocalHarmonicAnalysis.LinkedSegments.Cu.sc (x := ptV L' (PolarisedDeformation.pt L' P hP).v) ?_⟩
  have e3 : cl (x := ptV L' (PolarisedDeformation.pt L' P hP).v) (ρ.f.loc (PolarisedDeformation.pt L' P hP).v) = c := e2
  rw [e3]
  exact cc
end NonSolubleDescent.SupercuspidalWeilCharacters
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.InductionMatching
namespace TraceFunctionClasses
variable {k K : Fld} [NumberField k] [NumberField K]
theorem cls {Φ : Fn} (hΦ : ∀ u ∈ Gal K, cjF u Φ = Φ) {Q : Ideal Zb} (hQ : Q.IsMaximal) {u : G} (hu : u ∈ WW K Q) (a : G) :
    Φ Q (u⁻¹ * a * u) = Φ Q a := by
  have h1 := Subgroup.mem_inf.1 ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt K Q hQ)).2 (inv_mem hu))
  have h2 : u⁻¹ • Q = Q := mem_Dec.1 h1.1
  have := congrFun (congrFun (hΦ u (W_le (k := K) _ hQ hu)) Q) a
  rwa [cjF, h2] at this
theorem decomp (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (s : AutomorphicTensorProduct.Pl K → G)
    (hs : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 K) = w.asIdeal)
    (Φ : Fn) (hΦ : ∀ u ∈ Gal K, cjF u Φ = Φ) {g : G} (hg : g ∈ WW k P) :
    ∑ᶠ t : Gal k ⧸ (Gal K).subgroupOf (Gal k), Φ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * g * (t.out : G)) =
      ∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, induceCharacter (WW k (s w • P)) (WW K (s w • P)) (Φ (s w • P)) (s w * g * (s w)⁻¹) := by
  generalize hV : BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v = V at hs ⊢
  have hW := WeilDeligneTheory.weil
  have hm : ∀ w : V, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul _ hP
  have o : ∀ w : V, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K (s w • P) (hm w)) (s w) := fun w => ⟨h, (hs w w.2).1, rfl⟩
  choose T fT ρ hρ using fun w => (o w).reps hW
  have hD : ∀ (w : V) τ, ρ w τ • (s w • P) = s w • P := fun w τ =>
    mem_Dec.1 (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k (s w • P) (hm w))).2 ((hρ w).mem τ))).1
  have eP : ∀ (w : V) τ, ((s w)⁻¹ * ρ w τ)⁻¹ • P = s w • P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff, hD]
  have H' : Reps (Gal k) (Gal K) fun p : Σ w : V, T w => (s p.1)⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (hs p.1 p.1.2).1)
      (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k _ (hm p.1))).2 ((hρ p.1).mem p.2))).2, fun γ hγ => ?_, ?_⟩
    · have hQ' : (γ⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
      have hw0 : (PolarisedDeformation.pt K (γ⁻¹ • P) hQ').v ∈ V := hV ▸ BaseChangeAndInduction.mem_placesOver₆.2 (by
        rw [PolarisedDeformation.ka.under_place_point h _ hQ']
        exact IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul (inv_mem hγ)))
      let w : V := ⟨_, hw0⟩
      have e1 : (s w • P).under (𝓞 K) = (γ⁻¹ • P).under (𝓞 K) := (hs w hw0).2
      have := (hm w).isPrime; have := hQ'.isPrime
      obtain ⟨u, hu, e⟩ := trans_primes K _ _ e1
      have hd : s w * γ * u ∈ (PolarisedDeformation.pt k (s w • P) (hm w)).D := Subgroup.mem_inf.2
        ⟨mem_Dec.2 (show (s w * γ * u) • (s w • P) = s w • P by rw [mul_smul, mul_smul, ← e, smul_inv_smul]),
          (Gal k).mul_mem ((Gal k).mul_mem (hs w hw0).1 hγ) (Gal_anti h hu)⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense _ K inferInstance _ hd
      obtain ⟨τ, hτ⟩ := (hρ w).ex ω h1
      refine ⟨⟨w, τ⟩, ?_⟩
      have hyW : (ρ w τ)⁻¹ * ω ∈ Gal K := (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt K _ (hm w))).2 hτ)).2
      have := (Gal K).mul_mem ((Gal K).mul_mem hyW h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ hx
      have e : s w' • P = (((s w)⁻¹ * ρ w τ)⁻¹ * ((s w')⁻¹ * ρ w' τ'))⁻¹ • (s w • P) := by
        rw [← eP w τ, ← mul_smul, ← eP w' τ']
        congr 1
        group
      have hww : (w : AutomorphicTensorProduct.Pl K) = w' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [← (hs w w.2).2, ← (hs w' w'.2).2, e, LocalLanglandsCorrespondence.ml.under_smul (inv_mem hx)]
      obtain rfl : w = w' := Subtype.ext hww
      obtain rfl := (hρ w).inj τ τ' (by
        rw [(o w).eqW hW]
        refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hρ w).mem τ)) ((hρ w).mem τ'), ?_⟩
        show _ ∈ Gal K
        simpa [mul_assoc] using hx)
      rfl
  obtain ⟨e, -⟩ := H'.equiv (reps_out (Gal k) (Gal K))
  have := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort V]
  refine ((reps_out (Gal k) (Gal K)).sum_eq H' (fun u => Φ (u⁻¹ • P) (u⁻¹ * g * u)) (fun a _ u _ hu => ?_)).trans ?_
  · have := congrFun (congrFun (hΦ u hu) (a⁻¹ • P)) (a⁻¹ * g * a)
    simp only [cjF, mul_inv_rev, mul_smul, mul_assoc] at this ⊢
    exact this
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) (hs w w.2).1
  have hg' : s w * g * (s w)⁻¹ ∈ WW k (s w • P) := hc.1.2 (by
    have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
    rw [e0]; exact hg)
  refine Eq.trans ?_ (induceCharacter_eq_sum (hρ w) _ (fun u _ hu a => cls hΦ (hm w) hu a) hg').symm
  refine Finset.sum_congr rfl fun τ _ => ?_
  show Φ (((s w)⁻¹ * ρ w τ)⁻¹ • P) _ = Φ _ _
  rw [eP w τ]
  congr 1
theorem multisetTrace_eq_zero_of_notMem_gal (t : AutomorphicTensorProduct.Pl K → Multiset ℂ) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∉ Gal K) : multisetTrace K t P g = 0 :=
  dif_neg fun e => hg (W_le (k := K) _ hP e.2)
theorem multisetTrace_eq_sum_of_mem (t : AutomorphicTensorProduct.Pl K → Multiset ℂ) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) :
    multisetTrace K t P g = ((t (PolarisedDeformation.pt K P hP).v).map (· ^ deg K P g)).sum := dif_pos (⟨hP, hg⟩ : _ ∧ _)
theorem main (h : k ≤ K) (t' : AutomorphicTensorProduct.Pl K → Multiset ℂ) (hz : EventuallyNonzeroParameters t') (hΦ : ∀ u ∈ Gal K, cjF u (multisetTrace K t') = multisetTrace K t') :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = ∏ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t' w)) ∧
      ∀ g ∈ WW k P, inducedWeilFunction k K (multisetTrace K t') P g = (t.map (· ^ deg k P g)).sum := by
  obtain ⟨Bs, hBs⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hz
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  refine ⟨Bs ∪ n.primeFactors, fun P hP o => ?_⟩
  have o2 : Off Bs P := fun p m => o p (Finset.mem_union_left _ m)
  have o3 : Off n.primeFactors P := fun p m => o p (Finset.mem_union_right _ m)
  choose s hs using exists_s h P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (t' w)) ∧ ∀ g ∈ WW k P,
        induceCharacter (WW k (s w • P)) (WW K (s w • P)) (multisetTrace K t' (s w • P)) (s w * g * (s w)⁻¹) =
          (t.map (· ^ deg k P g)).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have nz : 0 ∉ t' w := hyv ▸ hBs _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)
    obtain ⟨f, f0, hq', hind⟩ := ind_term (x := PolarisedDeformation.pt k (s w • P) hQ) (y := PolarisedDeformation.pt K (s w • P) hQ) ⟨h, rfl⟩
      (fun a ha => hn _ (LocalLanglandsCorrespondence.ml.off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o3)) (Subgroup.mem_inf.1 ha).1)
      (multisetTrace K t' (s w • P)) (fun d => ((t' w).map (· ^ d)).sum)
      (fun a ha g => cls hΦ hQ ha g)
      (fun a ha => by
        have := multisetTrace_eq_sum_of_mem t' hQ ha
        rw [hyv] at this
        exact this)
      (fun a ha => multisetTrace_eq_zero_of_notMem_gal t' hQ ha)
    have hfd : AutomorphicTensorProduct.fd h w = f := by
      have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s w • P) hQ)
      have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K (s w • P) hQ)
      rw [← hyv, AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point h _ hQ]
      have := Nat.log_pow p1.2.2.1 f
      rw [← hq', p1.2.2.2, p2.2.2.2] at this
      exact this
    obtain ⟨t, t0, te, tsum⟩ := roots_S (t' w) (fun a m z => nz (z ▸ m)) f f0
    refine ⟨t, t0, by rw [hfd, te], fun g hg => ?_⟩
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) hsk
    have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
    have hg' : s w * g * (s w)⁻¹ ∈ (PolarisedDeformation.pt k (s w • P) hQ).W := hc.1.2 (by rw [e0]; exact hg)
    have hdg : deg k (s w • P) (s w * g * (s w)⁻¹) = deg k P g := by
      refine hc.2.trans ?_
      rw [e0]; rfl
    have hdg' : deg (PolarisedDeformation.pt k (s w • P) hQ).k (PolarisedDeformation.pt k (s w • P) hQ).P (s w * g * (s w)⁻¹) = deg k P g := hdg
    refine (hind _ hg').trans ?_
    have ts := tsum (-deg k P g)
    rw [neg_neg] at ts
    rw [hdg', ts]
    by_cases hd : (f : ℤ) ∣ deg k P g
    · rw [if_pos hd, if_pos (dvd_neg.2 hd), Int.neg_ediv_of_dvd hd, neg_neg]
    · rw [if_neg hd, if_neg fun e => hd (dvd_neg.1 e)]
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, e⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 e
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
  · rw [LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    exact (decomp h P hP s hs _ hΦ hg).trans (Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg)
end TraceFunctionClasses
theorem fsI (hA : FsA) : FsI := by
  intro F k K _ _ _ h hF t t' hz hz' he
  obtain ⟨B, hB⟩ := TraceFunctionClasses.main h t' hz' ((hA K K le_rfl).2.2.2.2.2 t' t').2.2.2.2.2.1
  obtain ⟨B', hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (hz.and he)
  refine ⟨B ∪ B', fun P hP o g hg => ?_⟩
  by_cases gk : g ∈ Gal k
  · have gw : g ∈ WW k P := (hA F k hF).2.1 P hP ▸ Subgroup.mem_inf.2 ⟨hg, gk⟩
    obtain ⟨r, r0, re, rg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
    obtain ⟨z, e⟩ := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
    rw [rg g gw, TraceFunctionClasses.multisetTrace_eq_sum_of_mem t hP gw]
    have e2 : eulerPolynomial₂ (t (PolarisedDeformation.pt k P hP).v) = eulerPolynomial₂ r := by
      rw [e, re]
      simp only [← BaseChangeAndInduction.mem_placesOver₆, Set.mem_ofPred_eq, finprod_mem_finset_eq_prod]
    rw [BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (fun a m y => z (y ▸ m)) (fun a m y => r0 (y ▸ m)) e2]
  · rw [TraceFunctionClasses.multisetTrace_eq_zero_of_notMem_gal t hP gk, inducedWeilFunction]
    refine (finsum_eq_zero_of_forall_eq_zero fun x => ?_).symm
    refine TraceFunctionClasses.multisetTrace_eq_zero_of_notMem_gal t' (WeilDeligneTheory.max_smul _ hP) fun e => gk ?_
    have := mul_mem (mul_mem x.out.2 (Gal_anti h e)) (inv_mem x.out.2)
    simpa [mul_assoc] using this
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionValues
variable {F k k' : Fld} [NumberField F] [NumberField k] [NumberField k']

theorem multisetTrace_eq_sum_pow_deg (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW k P) :
    multisetTrace k t P g = ((t (PolarisedDeformation.pt k P hP).v).map (· ^ deg k P g)).sum := dif_pos ⟨hP, hg⟩
theorem multisetTrace_eq_zero_of_not (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) {P : Ideal Zb} {g : G} (h : ¬ (P.IsMaximal ∧ g ∈ WW k P)) :
    multisetTrace k t P g = 0 := dif_neg h
theorem multisetTrace_eq_zero_of_notMem (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) {P : Ideal Zb} {g : G} (hg : g ∉ WW k P) : multisetTrace k t P g = 0 :=
  multisetTrace_eq_zero_of_not t fun h => hg h.2
theorem WW_inf_gal (h : F ≤ k) (P : Ideal Zb) (hP : P.IsMaximal) : WW F P ⊓ Gal k = WW k P :=
  (LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt F P hP) (PolarisedDeformation.pt k P hP) ⟨h, rfl⟩).1.symm
theorem mem_WW_iff_mem_gal (h : F ≤ k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW F P) : g ∈ WW k P ↔ g ∈ Gal k := by
  rw [← WW_inf_gal h P hP]
  exact ⟨fun m => m.2, fun m => ⟨hg, m⟩⟩
theorem mem_WW_of_le (h : F ≤ k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW k P) : g ∈ WW F P := by
  rw [← WW_inf_gal h P hP] at hg
  exact hg.1
theorem off_l {B C : Finset ℕ} {P : Ideal Zb} (o : Off (B ∪ C) P) : Off B P := fun p m => o p (Finset.mem_union_left _ m)
theorem off_r {B C : Finset ℕ} {P : Ideal Zb} (o : Off (B ∪ C) P) : Off C P := fun p m => o p (Finset.mem_union_right _ m)
theorem conj_carries_place_data {σ : k' ≃+* k} {s : G} (hs : ∀ a : k', (σ a : Qb) = s⁻¹ a) {P : Ideal Zb} (hP : P.IsMaximal) :
    (∀ g, s⁻¹ * g * s ∈ WW k (s⁻¹ • P) ↔ g ∈ WW k' P) ∧
    (∀ g ∈ WW k' P, deg k (s⁻¹ • P) (s⁻¹ * g * s) = deg k' P g) ∧
    below σ.toRingHom (PolarisedDeformation.pt k (s⁻¹ • P) (WeilDeligneTheory.max_smul _ hP)).v = (PolarisedDeformation.pt k' P hP).v := by
  obtain ⟨E, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt k' P hP) (x' := PolarisedDeformation.pt k (s⁻¹ • P) (WeilDeligneTheory.max_smul _ hP)) (s := s⁻¹) (σ := σ) hs rfl
  refine ⟨fun g => ?_, fun g hg => ?_, (below_eq_iff _ _ _).2 t.ov⟩
  · have := ClassFieldsTheory.X.mem_weilGroup_transport_iff ClassFieldsTheory.classFieldTheory_of_reciprocity t (s⁻¹ * g * s)
    rwa [show s⁻¹⁻¹ * (s⁻¹ * g * s) * s⁻¹ = g by group] at this
  · have := SolubleTowers.InductionMatching.deg_conj t hg
    rwa [inv_inv] at this
theorem multisetTrace_eq_conj {σ : k' ≃+* k} {s : G} (hs : ∀ a : k', (σ a : Qb) = s⁻¹ a) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ)
    (t' : AutomorphicTensorProduct.Pl k' → Multiset ℂ) {P : Ideal Zb} (hP : P.IsMaximal)
    (e : t' (below σ.toRingHom (PolarisedDeformation.pt k (s⁻¹ • P) (WeilDeligneTheory.max_smul _ hP)).v) = t (PolarisedDeformation.pt k (s⁻¹ • P) (WeilDeligneTheory.max_smul _ hP)).v) (g : G) :
    multisetTrace k' t' P g = multisetTrace k t (s⁻¹ • P) (s⁻¹ * g * s) := by
  obtain ⟨a, b, c⟩ := conj_carries_place_data hs hP
  by_cases hg : g ∈ WW k' P
  · rw [multisetTrace_eq_sum_pow_deg _ hP hg, multisetTrace_eq_sum_pow_deg _ (WeilDeligneTheory.max_smul _ hP) ((a g).2 hg), b g hg, ← e, c]
  · rw [multisetTrace_eq_zero_of_notMem _ hg, multisetTrace_eq_zero_of_notMem _ (fun m => hg ((a g).1 m))]
theorem refl_res {s : G} (hs : s ∈ Gal k) (a : k) : ((RingEquiv.refl k a : k) : Qb) = s⁻¹ a :=
  ((IntermediateField.mem_fixingSubgroup_iff k s⁻¹).1 (inv_mem hs) a a.2).symm
theorem ex_sig {s : G} (hc : CjK s k k') : ∃ σ : k' ≃+* k, ∀ a : k', (σ a : Qb) = s⁻¹ a := by
  have fix : ∀ (L : Fld) (b : Qb), (∀ g ∈ Gal L, g b = b) → b ∈ L := fun L b H => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact (IntermediateField.mem_fixedField_iff _ _).2 H
  have gal : ∀ (L : Fld) (g : G), g ∈ Gal L → ∀ b ∈ L, g b = b := fun L g hg b hb =>
    (IntermediateField.mem_fixingSubgroup_iff L g).1 hg b hb
  have c1 : ∀ x : Qb, s (s⁻¹ x) = x := fun x => s.apply_symm_apply x
  have c2 : ∀ x : Qb, s⁻¹ (s x) = x := fun x => s.symm_apply_apply x
  have e : k'.map (s⁻¹ : G).toAlgHom = k := by
    apply le_antisymm
    · intro x m
      obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 m
      refine fix k _ fun g hg => ?_
      have h1 : s * g * s⁻¹ ∈ Gal k' := (hc _).2 (by
        rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group]; exact hg)
      have h3 : s (g (s⁻¹ a)) = a := gal k' _ h1 a ha
      show g (s⁻¹ a) = s⁻¹ a
      calc g (s⁻¹ a) = s⁻¹ (s (g (s⁻¹ a))) := (c2 _).symm
        _ = s⁻¹ a := by rw [h3]
    · intro b hb
      refine (IntermediateField.mem_map _).2 ⟨s b, fix k' _ fun g hg => ?_, c2 b⟩
      have h3 : s⁻¹ (g (s b)) = b := gal k _ ((hc g).1 hg) b hb
      calc g (s b) = s (s⁻¹ (g (s b))) := (c1 _).symm
        _ = s b := by rw [h3]
  exact ⟨((IntermediateField.intermediateFieldMap (s⁻¹ : G) k').trans (IntermediateField.equivOfEq e)).toRingEquiv, fun a => rfl⟩
theorem ae_equiv (F : Fld) : Equivalence (AgreeAtAlmostAllPrimes F) :=
  ⟨fun Θ => ⟨∅, fun _ _ _ _ _ => rfl⟩, fun ⟨B, hB⟩ => ⟨B, fun P hP o g hg => (hB P hP o g hg).symm⟩,
    fun ⟨B, hB⟩ ⟨C, hC⟩ => ⟨B ∪ C, fun P hP o g hg => (hB P hP (off_l o) g hg).trans (hC P hP (off_r o) g hg)⟩⟩
theorem agreeAtAlmostAllPrimes_conjFn {s : G} (hs : s ∈ Gal F) {Θ Θ' : Fn} (e : AgreeAtAlmostAllPrimes F Θ Θ') : AgreeAtAlmostAllPrimes F (cjF s Θ) (cjF s Θ') := by
  obtain ⟨B, hB⟩ := e
  exact ⟨B, fun P hP o g hg => hB _ (WeilDeligneTheory.max_smul _ hP) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o) _ (((conj_carries_place_data (refl_res hs) hP).1 g).2 hg)⟩
theorem ae_st {Θ Θ' : Fn} (e : AgreeAtAlmostAllPrimes F Θ Θ') : AgreeAtAlmostAllPrimes F (stF Θ) (stF Θ') := by
  obtain ⟨B, hB⟩ := e
  exact ⟨B, fun P hP o g hg => hB P hP o _ (inv_mem hg)⟩
theorem ae_u : ¬ AgreeAtAlmostAllPrimes F uF 0 := by
  rintro ⟨B, hB⟩
  have : Infinite (AutomorphicTensorProduct.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, o⟩ := (LB.PrimesOverFinset₂ F B).eventually_cofinite_notMem.exists
  have := hB _ (ptV F v).max (LB.not_mem_badPlaces_iff.1 o) 1 (one_mem _)
  simp [uF] at this
theorem multisetTrace_add (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) : multisetTrace k (t + t') = multisetTrace k t + multisetTrace k t' := by
  funext P g
  rw [Pi.add_apply, Pi.add_apply]
  by_cases h : P.IsMaximal ∧ g ∈ WW k P
  · rw [multisetTrace_eq_sum_pow_deg _ h.1 h.2, multisetTrace_eq_sum_pow_deg _ h.1 h.2, multisetTrace_eq_sum_pow_deg _ h.1 h.2, Pi.add_apply, Multiset.map_add, Multiset.sum_add]
  · rw [multisetTrace_eq_zero_of_not _ h, multisetTrace_eq_zero_of_not _ h, multisetTrace_eq_zero_of_not _ h, add_zero]
theorem multisetTrace_tensor (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) : multisetTrace k (fun v => tens (t v) (t' v)) = multisetTrace k t * multisetTrace k t' := by
  funext P g
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : P.IsMaximal ∧ g ∈ WW k P
  · rw [multisetTrace_eq_sum_pow_deg _ h.1 h.2, multisetTrace_eq_sum_pow_deg _ h.1 h.2, multisetTrace_eq_sum_pow_deg _ h.1 h.2]
    exact LocalLanglandsCorrespondence.t3s.sum_zpow_tensor _ _ _
  · rw [multisetTrace_eq_zero_of_not _ h, multisetTrace_eq_zero_of_not _ h, multisetTrace_eq_zero_of_not _ h, zero_mul]
theorem ae_dual (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : AgreeAtAlmostAllPrimes F (multisetTrace k fun v => (t v).map (·⁻¹)) (stF (multisetTrace k t)) := by
  refine ⟨∅, fun P hP _ g hg => ?_⟩
  show _ = multisetTrace k t P g⁻¹
  by_cases m : g ∈ WW k P
  · rw [multisetTrace_eq_sum_pow_deg _ hP m, multisetTrace_eq_sum_pow_deg _ hP (inv_mem m), SolubleTowers.InductionMatching.deg_inv P hP m, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp
  · rw [multisetTrace_eq_zero_of_notMem _ m, multisetTrace_eq_zero_of_notMem _ fun x => m (by simpa using inv_mem x)]
theorem in_mul (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : inF k * multisetTrace k t = multisetTrace k t := by
  funext P g
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases m : g ∈ Gal k
  · simp [inF, m]
  · rw [multisetTrace_eq_zero_of_not t fun h => m (SolubleTowers.InductionMatching.W_le P h.1 h.2), mul_zero]
theorem ae_one (h : F ≤ k) : AgreeAtAlmostAllPrimes F (multisetTrace k fun _ => {1}) (inF k) := by
  refine ⟨∅, fun P hP _ g hg => ?_⟩
  by_cases m : g ∈ Gal k
  · rw [multisetTrace_eq_sum_pow_deg _ hP ((mem_WW_iff_mem_gal h hP hg).2 m)]
    simp [inF, m]
  · rw [multisetTrace_eq_zero_of_notMem _ fun x => m ((mem_WW_iff_mem_gal h hP hg).1 x)]
    simp [inF, m]
theorem cjF_multisetTrace {s : G} (hs : s ∈ Gal k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : cjF s (multisetTrace k t) = multisetTrace k t := by
  funext P g
  show multisetTrace k t (s⁻¹ • P) (s⁻¹ * g * s) = _
  by_cases hP : P.IsMaximal
  · exact (multisetTrace_eq_conj (σ := RingEquiv.refl k) (refl_res hs) t t hP (congrArg t (below_id _)) g).symm
  · rw [multisetTrace_eq_zero_of_not _ fun h => hP (by simpa using WeilDeligneTheory.max_smul s h.1), multisetTrace_eq_zero_of_not _ fun h => hP h.1]
theorem ae_card {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} {n : ℕ} (hn : ∀ᶠ v in cofinite, (t v).card = n) :
    AgreeAtAlmostAllPrimes F (uF * multisetTrace k t) ((n : ℂ) • uF) := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hn
  refine ⟨B, fun P hP o g hg => ?_⟩
  by_cases e : g = 1
  · subst e
    rw [Pi.mul_apply, Pi.mul_apply, multisetTrace_eq_sum_pow_deg _ hP (one_mem _), LocalLanglandsCorrespondence.pg.deg1 P hP]
    simp [uF, hB P hP o]
  · simp [uF, e]
theorem ae_of_ev {t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ} (e : ∀ᶠ v in cofinite, t v = t' v) : AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t') := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev e
  refine ⟨B, fun P hP o g hg => ?_⟩
  by_cases m : g ∈ WW k P
  · rw [multisetTrace_eq_sum_pow_deg _ hP m, multisetTrace_eq_sum_pow_deg _ hP m, hB P hP o]
  · rw [multisetTrace_eq_zero_of_notMem _ m, multisetTrace_eq_zero_of_notMem _ m]
theorem ev_of_ae (h : F ≤ k) {t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ} (e : AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t')) : ∀ᶠ v in cofinite, t v = t' v := by
  obtain ⟨B, hB⟩ := e
  refine LocalLanglandsCorrespondence.pg.ev_of_off (Q := fun v => t v = t' v) (B := B) fun P hP o => AutomorphicRepresentationsGL.psum_inj fun j => ?_
  obtain ⟨g, hg, d⟩ := SolubleTowers.InductionMatching.ex_deg (k := k) P hP (j : ℤ)
  have := hB P hP o g (mem_WW_of_le h hP hg)
  rw [multisetTrace_eq_sum_pow_deg _ hP hg, multisetTrace_eq_sum_pow_deg _ hP hg, d] at this
  simpa only [zpow_natCast] using this
theorem multisetTrace_baseChange_ae (hF : F ≤ k) (h : k ≤ k') (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) :
    AgreeAtAlmostAllPrimes F (multisetTrace k' fun w => (t (und h w)).map (· ^ fd h w)) (inF k' * multisetTrace k t) := by
  refine ⟨∅, fun P hP _ g hg => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases m : g ∈ Gal k'
  · have w' := (mem_WW_iff_mem_gal (hF.trans h) hP hg).2 m
    have w := mem_WW_of_le h hP w'
    obtain ⟨-, f, f0, q, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨h, rfl⟩
    have fdv : fd h (PolarisedDeformation.pt k' P hP).v = f := by
      have p1 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt k P hP)).2.2
      have p2 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt k' P hP)).2.2
      rw [fd, PolarisedDeformation.ka.under_place_point h P hP]
      exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
    have dg : deg k P g = f * deg k' P g := d g w'
    rw [multisetTrace_eq_sum_pow_deg _ hP w', multisetTrace_eq_sum_pow_deg _ hP w, dg]
    simp only [PolarisedDeformation.ka.under_place_point h P hP, fdv, Multiset.map_map, inF, m, if_true, one_mul]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp]
    rw [← zpow_natCast, ← zpow_mul]
  · rw [multisetTrace_eq_zero_of_notMem _ fun x => m ((mem_WW_iff_mem_gal (hF.trans h) hP hg).1 x)]
    simp [inF, m]
end TraceFunctionValues
open TraceFunctionValues
theorem fsA : FsA := by
  intro F k _ _ h
  exact ⟨ae_equiv F, fun P hP => WW_inf_gal h P hP, fun s hs Θ Θ' e => agreeAtAlmostAllPrimes_conjFn hs e, fun Θ Θ' e => ae_st e, ae_u, fun t t' =>
    ⟨multisetTrace_add t t', multisetTrace_tensor t t', ae_dual t, in_mul t, ae_one h, fun s hs => cjF_multisetTrace hs t, fun n hn => ae_card hn,
      fun e => ae_of_ev e, fun _ _ e => ev_of_ae h e⟩⟩
theorem fsR : FsR := by
  intro F k k' _ _ _ hF t
  refine ⟨fun h => multisetTrace_baseChange_ae hF h t, fun s hs hc => ?_⟩
  obtain ⟨σ, hσ⟩ := ex_sig hc
  refine ⟨σ, hσ, fun t' e => ?_⟩
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev e
  exact ⟨B, fun P hP o g hg => multisetTrace_eq_conj hσ t t' hP (hB _ _ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o)) g⟩
end NonSolubleDescent
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace PlacesUnderMaximalIdeals
section gen
theorem norm_eq {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K)
    (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K))
    (h : ∀ x, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ w.asIdeal) :
    Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := by
  let φ : 𝓞 k ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ
  have hm : v.asIdeal = w.asIdeal.comap (φ : 𝓞 k →+* 𝓞 K) := Ideal.ext h
  have hm' : w.asIdeal = v.asIdeal.map (φ : 𝓞 k →+* 𝓞 K) := by
    ext y
    refine Iff.trans ?_ (Ideal.mem_map_of_equiv φ y).symm
    constructor
    · intro hy
      exact ⟨φ.symm y, (h _).2 (by
        have : RingOfIntegers.mapRingHom (σ : k →+* K) (φ.symm y) = y := φ.apply_symm_apply y
        rwa [this]), φ.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      exact (h z).1 hz
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply,
    Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal φ hm').toEquiv]
theorem ev_equiv {A B : Type} (e : A ≃ B) (p : B → Prop) : (∀ᶠ b in cofinite, p b) ↔ ∀ᶠ a in cofinite, p (e a) :=
  ⟨fun h => e.injective.tendsto_cofinite.eventually h, fun h => by
    simpa using e.symm.injective.tendsto_cofinite.eventually h⟩
theorem conjugatesField_self_of_ringEquiv {k : Fld} {s : G} (φ : k ≃+* k) (hφ : ∀ x : k, ((φ x : k) : Qb) = s x) : CjK s k k := by
  have a : ∀ b ∈ k, s b ∈ k := fun b hb => hφ ⟨b, hb⟩ ▸ SetLike.coe_mem _
  have c : ∀ b ∈ k, s⁻¹ b ∈ k := fun b hb => by
    have e := hφ (φ.symm ⟨b, hb⟩)
    rw [RingEquiv.apply_symm_apply] at e
    have : s⁻¹ b = ((φ.symm ⟨b, hb⟩ : k) : Qb) := by
      show s⁻¹ ((⟨b, hb⟩ : k) : Qb) = _
      rw [e]; exact s.symm_apply_apply _
    rw [this]; exact SetLike.coe_mem _
  intro g
  constructor
  · intro hg
    refine (IntermediateField.mem_fixingSubgroup_iff k _).2 fun b hb => ?_
    have h1 := (IntermediateField.mem_fixingSubgroup_iff k g).1 hg _ (a b hb)
    show s⁻¹ (g (s b)) = b
    rw [h1]; exact s.symm_apply_apply _
  · intro hg
    refine (IntermediateField.mem_fixingSubgroup_iff k _).2 fun b hb => ?_
    have h1 : s⁻¹ (g (s (s⁻¹ b))) = s⁻¹ b := (IntermediateField.mem_fixingSubgroup_iff k _).1 hg _ (c b hb)
    have h2 : s (s⁻¹ b) = b := s.apply_symm_apply b
    rw [h2] at h1
    exact (s.symm.injective h1)
end gen
variable {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L)
theorem le_k : m.k ≤ m'.k := fun x hx => by
  have e := m.hs ⟨x, hx⟩
  have e' := m'.hs (m'.s.symm (algebraMap K L (m.s ⟨x, hx⟩)))
  rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply, e] at e'
  have : x = ((m'.s.symm (algebraMap K L (m.s ⟨x, hx⟩)) : m'.k) : Qb) := e'
  rw [this]; exact SetLike.coe_mem _
theorem sq (x : m.k) : m'.s (incl (le_k m m') x) = algebraMap K L (m.s x) := by
  apply (ι.injective.comp (algebraMap L Ω).injective)
  show ι (algebraMap L Ω (m'.s _)) = ι (algebraMap L Ω (algebraMap K L _))
  rw [m'.hs, ← IsScalarTower.algebraMap_apply, m.hs]; rfl
theorem under_modelPlace_eq (w : RamanujanSelberg.Pl L) : und (le_k m m') (m'.pl w) = m.pl (w.under (𝓞 K)) := by
  apply HeightOneSpectrum.ext
  rw [below_asIdeal]
  ext x
  rw [Ideal.mem_comap, m'.hpl, m.hpl]
  have : RingOfIntegers.mapRingHom (m'.s : m'.k →+* L) (RingOfIntegers.mapRingHom (incl (le_k m m')) x) =
      algebraMap (𝓞 K) (𝓞 L) (RingOfIntegers.mapRingHom (m.s : m.k →+* K) x) := RingOfIntegers.ext (sq m m' x)
  rw [this]; rfl
theorem residueDegree_eq_inertiaDeg (w : RamanujanSelberg.Pl L) : fd (le_k m m') (m'.pl w) = w.asIdeal.inertiaDeg (𝓞 K) := by
  unfold fd
  rw [under_modelPlace_eq, norm_eq m.s _ _ (m.hpl _), norm_eq m'.s _ _ (m'.hpl _)]
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have e2 := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  have q1 : 1 < Ideal.absNorm (w.under (𝓞 K)).asIdeal := by
    have a := (w.under (𝓞 K)).ne_bot
    have b := (w.under (𝓞 K)).isPrime.ne_top
    have c : Ideal.absNorm (w.under (𝓞 K)).asIdeal ≠ 0 := fun h => a (Ideal.absNorm_eq_zero_iff.1 h)
    have d : Ideal.absNorm (w.under (𝓞 K)).asIdeal ≠ 1 := fun h => b (Ideal.absNorm_eq_one_iff.1 h)
    omega
  rw [← e2]
  exact Nat.log_pow q1 _
def ex {A B : Fld} (h : A ≤ B) : IntermediateField.extendScalars h ≃+* B where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
theorem rank_eq : m.k.relfinrank m'.k = Module.finrank K L := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le (le_k m m')]
  refine Algebra.finrank_eq_of_equiv_equiv m.s ((ex (le_k m m')).trans m'.s) ?_
  ext x
  exact (sq m m' x).symm
theorem hy {K : Type} [Field K] [NumberField K] [Algebra K Ω] (m : SubfieldModel₂ ι K) (s : Gal m.k) (z : Ω) :
    ι (m.γ.symm s z) = (s : G) (ι z) := by
  rw [← m.hγ]; simp
theorem res (σ : Ω ≃ₐ[L] Ω) : ((m.γ (σ.restrictScalars K) : Gal m.k) : G) = (m'.γ σ : Gal m'.k) := by
  ext y
  obtain ⟨z, rfl⟩ := ι.surjective y
  rw [m.hγ, m'.hγ]; rfl
theorem inv_iff (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) : Invariant K χ ↔ IsConjInvariantGaloisChar m.k (χ.comp m'.γ.symm.toMonoidHom) := by
  constructor
  · intro H s hs x y e
    have c := H (m.γ.symm ⟨s, hs⟩) (m'.γ.symm x) (m'.γ.symm y) (fun z => ι.injective (by
      rw [hy, hy, hy, hy, e]
      exact DFunLike.congr_fun (show (s * x * s⁻¹) * s = s * x by group) (ι z)))
    simpa using c
  · intro H g σ σ' e
    have c := H _ (m.γ g).2 (m'.γ σ) (m'.γ σ') (by
      apply mul_right_cancel (b := ((m.γ g : Gal m.k) : G))
      rw [inv_mul_cancel_right]
      ext y
      obtain ⟨z, rfl⟩ := ι.surjective y
      show ((m'.γ σ' : Gal m'.k) : G) (((m.γ g : Gal m.k) : G) (ι z)) = ((m.γ g : Gal m.k) : G) (((m'.γ σ : Gal m'.k) : G) (ι z))
      rw [m.hγ, m'.hγ, m'.hγ, m.hγ, e])
    simpa using c
def phi (g : L ≃ₐ[K] L) : m'.k ≃+* m'.k := (m'.s.trans g.toRingEquiv).trans m'.s.symm
theorem ex_s (g : L ≃ₐ[K] L) : ∃ s ∈ Gal m.k, ∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x := by
  let χ : m'.k ≃ₐ[ℚ] m'.k := (phi m' g).toRatAlgEquiv
  refine ⟨χ.liftNormal Qb, ?_, fun x => (AlgEquiv.liftNormal_commutes χ Qb x).symm⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_
  have fix : χ (incl (le_k m m') ⟨a, ha⟩) = incl (le_k m m') ⟨a, ha⟩ := m'.s.injective (by
    show m'.s (m'.s.symm (g (m'.s _))) = _
    rw [RingEquiv.apply_symm_apply, sq, AlgEquiv.commutes])
  have := AlgEquiv.liftNormal_commutes χ Qb (incl (le_k m m') ⟨a, ha⟩)
  rw [fix] at this
  exact this
theorem ex_g [IsGalois K L] (s : G) (hs : s ∈ Gal m.k) :
    ∃ g : L ≃ₐ[K] L, ∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x := by
  refine ⟨(m.γ.symm ⟨s, hs⟩).restrictNormal L, fun x => ?_⟩
  have e := AlgEquiv.restrictNormal_commutes (m.γ.symm ⟨s, hs⟩) L (m'.s x)
  have e1 := m'.hs (m'.s.symm ((m.γ.symm ⟨s, hs⟩).restrictNormal L (m'.s x)))
  rw [RingEquiv.apply_symm_apply, e, hy, m'.hs] at e1
  exact e1.symm
theorem gal_over [IsGalois K L] : GalOver m.k m'.k := by
  refine ⟨le_k m m', fun g hg h hh => ?_⟩
  obtain ⟨g₁, e⟩ := ex_g m m' g⁻¹ (inv_mem hg)
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_
  have e2 := e ⟨a, ha⟩
  have h0 : g⁻¹ a ∈ m'.k := e2 ▸ SetLike.coe_mem _
  have h1 : h (g⁻¹ a) = g⁻¹ a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ h0
  show g (h (g⁻¹ a)) = a
  rw [h1]; exact g.apply_symm_apply a
theorem ex_w (g : L ≃ₐ[K] L) (w : RamanujanSelberg.Pl L) : ∃! w' : RamanujanSelberg.Pl L, ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal := by
  let f : 𝓞 L →+* 𝓞 L := MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) g⁻¹
  have hf : ∀ y, f y = g⁻¹ • y := fun _ => rfl
  have nb : w.asIdeal.comap f ≠ ⊥ := fun h => by
    obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have : g • x ∈ w.asIdeal.comap f := by rw [Ideal.mem_comap, hf, inv_smul_smul]; exact hx
    rw [h, Ideal.mem_bot] at this
    exact n (by simpa using congrArg (g⁻¹ • ·) this)
  refine ⟨⟨w.asIdeal.comap f, Ideal.comap_isPrime _ _, nb⟩, fun x => ?_, fun w'' r => ?_⟩
  · show _ ↔ f (g • x) ∈ w.asIdeal
    rw [hf, inv_smul_smul]
  · apply HeightOneSpectrum.ext
    ext y
    have := r (g⁻¹ • y)
    rw [smul_inv_smul] at this
    exact this.symm
theorem key (g : L ≃ₐ[K] L) {σ : m'.k ≃+* m'.k} (e1 : ∀ a, phi m' g (σ a) = a) (y : 𝓞 m'.k) :
    g • RingOfIntegers.mapRingHom (m'.s : m'.k →+* L) (RingOfIntegers.mapRingHom σ.toRingHom y) =
      RingOfIntegers.mapRingHom (m'.s : m'.k →+* L) y := by
  apply RingOfIntegers.ext
  have := congrArg m'.s (e1 (y : m'.k))
  rw [show phi m' g (σ (y : m'.k)) = m'.s.symm (g (m'.s (σ (y : m'.k)))) from rfl, RingEquiv.apply_symm_apply] at this
  exact this
theorem rel_iff (g : L ≃ₐ[K] L) {σ : m'.k ≃+* m'.k} (e1 : ∀ a, phi m' g (σ a) = a) (w w' : RamanujanSelberg.Pl L) :
    (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) ↔ below σ.toRingHom (m'.pl w) = m'.pl w' := by
  rw [below_eq_iff]
  constructor
  · intro r
    ext y
    rw [Ideal.mem_comap, m'.hpl, m'.hpl, r, key m' g e1]
  · intro r x
    obtain ⟨y, hy⟩ := (RingOfIntegers.mapRingEquiv m'.s).surjective (g • x)
    have hy' : RingOfIntegers.mapRingHom (m'.s : m'.k →+* L) y = g • x := hy
    have hx : x = RingOfIntegers.mapRingHom (m'.s : m'.k →+* L) (RingOfIntegers.mapRingHom σ.toRingHom y) :=
      MulAction.injective g (hy'.symm.trans (key m' g e1 y).symm)
    have := Ideal.ext_iff.1 r y
    rw [Ideal.mem_comap, m'.hpl, m'.hpl, ← hx, hy'] at this
    exact this
theorem below_inv {k : Fld} [NumberField k] {φ σ : k ≃+* k} (e : ∀ a, φ (σ a) = a) (v : AutomorphicTensorProduct.Pl k) :
    below σ.toRingHom (below φ.toRingHom v) = v := by
  rw [← AutomorphicTensorProduct.below_comp]
  have : φ.toRingHom.comp σ.toRingHom = RingHom.id k := RingHom.ext e
  rw [this, AutomorphicTensorProduct.below_id]
theorem ae_iff (g : L ≃ₐ[K] L) (s : G) (hs : s ∈ Gal m.k)
    (hg : ∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x) (t : AutomorphicTensorProduct.Pl m'.k → Multiset ℂ) (nz : EventuallyNonzeroParameters t) :
    AgreeAtAlmostAllPrimes m.k (cjF s (multisetTrace m'.k t)) (multisetTrace m'.k t) ↔ ∀ᶠ w : RamanujanSelberg.Pl L in cofinite,
      ∀ w' : RamanujanSelberg.Pl L, (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) → t (m'.pl w) = t (m'.pl w') := by
  have le := le_k m m'
  obtain ⟨eq, -, -, -, -, last⟩ := fsA m.k m'.k le
  obtain ⟨σ, hσ, H⟩ := (fsR m.k m'.k m'.k le t).2 s hs (conjugatesField_self_of_ringEquiv (phi m' g) hg)
  have e1 : ∀ a, phi m' g (σ a) = a := fun a => Subtype.ext (by
    refine (hg (σ a)).trans ?_
    rw [hσ]; exact s.apply_symm_apply _)
  have e2 : ∀ a, σ (phi m' g a) = a := fun a => Subtype.ext (by
    rw [hσ]
    show s⁻¹ ((phi m' g a : m'.k) : Qb) = _
    rw [show ((phi m' g a : m'.k) : Qb) = s a from hg a]; exact s.symm_apply_apply _)
  let E : AutomorphicTensorProduct.Pl m'.k ≃ AutomorphicTensorProduct.Pl m'.k := ⟨below σ.toRingHom, below (phi m' g).toRingHom, below_inv e2, below_inv e1⟩
  let t' : AutomorphicTensorProduct.Pl m'.k → Multiset ℂ := fun v => t (E.symm v)
  have a1 : AgreeAtAlmostAllPrimes m.k (multisetTrace m'.k t') (cjF s (multisetTrace m'.k t)) := H t' (Eventually.of_forall fun v => by
    show t (E.symm (E v)) = t v
    rw [E.symm_apply_apply])
  have nz' : EventuallyNonzeroParameters t' := E.symm.injective.tendsto_cofinite.eventually nz
  obtain ⟨-, -, -, -, -, -, -, c1, c2⟩ := last t' t
  have step : AgreeAtAlmostAllPrimes m.k (cjF s (multisetTrace m'.k t)) (multisetTrace m'.k t) ↔ ∀ᶠ v in cofinite, t' v = t v :=
    ⟨fun h => c2 nz' nz (eq.trans a1 h), fun h => eq.trans (eq.symm a1) (c1 h)⟩
  rw [step, ev_equiv (m'.pl.trans E)]
  refine eventually_congr (Eventually.of_forall fun w => ?_)
  have e3 : t' ((m'.pl.trans E) w) = t (m'.pl w) := by
    show t (E.symm (E (m'.pl w))) = _
    rw [E.symm_apply_apply]
  have e4 : (m'.pl.trans E) w = below σ.toRingHom (m'.pl w) := rfl
  rw [e3, e4]
  constructor
  · intro h w' r
    rw [h, (rel_iff m' g e1 w w').1 r]
  · intro h
    have := h (m'.pl.symm (below σ.toRingHom (m'.pl w))) ((rel_iff m' g e1 _ _).2 (by simp))
    rw [this]; simp
end PlacesUnderMaximalIdeals
theorem bP : SubfieldModelExtension := by
  intro Ω _ ι K L _ _ _ _ _ _ _ _ m m'
  exact ⟨PlacesUnderMaximalIdeals.le_k m m', PlacesUnderMaximalIdeals.rank_eq m m', fun w => ⟨PlacesUnderMaximalIdeals.under_modelPlace_eq m m' w, PlacesUnderMaximalIdeals.residueDegree_eq_inertiaDeg m m' w⟩, PlacesUnderMaximalIdeals.res m m', PlacesUnderMaximalIdeals.inv_iff m m',
    fun _ => ⟨PlacesUnderMaximalIdeals.gal_over m m', PlacesUnderMaximalIdeals.ex_s m m', PlacesUnderMaximalIdeals.ex_g m m'⟩, fun g s hs hg t nz => ⟨PlacesUnderMaximalIdeals.ae_iff m m' g s hs hg t nz, PlacesUnderMaximalIdeals.ex_w g⟩⟩
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent.SupercuspidalWeilCharacters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

abbrev MaximalIdealOfAlgebraicIntegers : Type := {P : Ideal Zb // P.IsMaximal}
abbrev pl (k : Fld) [NumberField k] (P : MaximalIdealOfAlgebraicIntegers) : AutomorphicTensorProduct.Pl k := (PolarisedDeformation.pt k P.1 P.2).v
def sm (s : G) (P : MaximalIdealOfAlgebraicIntegers) : MaximalIdealOfAlgebraicIntegers := ⟨s • P.1, WeilDeligneTheory.max_smul s P.2⟩
def HoldsOffFinitelyManyPrimes (Q : MaximalIdealOfAlgebraicIntegers → Prop) : Prop := ∃ B : Finset ℕ, ∀ P : MaximalIdealOfAlgebraicIntegers, Off B P.1 → Q P
variable {Q Q' : MaximalIdealOfAlgebraicIntegers → Prop} {k k' : Fld} [NumberField k] [NumberField k']
theorem HoldsOffFinitelyManyPrimes.and (h : HoldsOffFinitelyManyPrimes Q) (h' : HoldsOffFinitelyManyPrimes Q') : HoldsOffFinitelyManyPrimes fun P => Q P ∧ Q' P := by
  obtain ⟨B, h⟩ := h
  obtain ⟨B', h'⟩ := h'
  exact ⟨B ∪ B', fun P o => ⟨h P fun p m => o p (Finset.mem_union_left _ m), h' P fun p m => o p (Finset.mem_union_right _ m)⟩⟩
theorem HoldsOffFinitelyManyPrimes.mono (h : HoldsOffFinitelyManyPrimes Q) (f : ∀ P, Q P → Q' P) : HoldsOffFinitelyManyPrimes Q' := h.imp fun _ h P o => f P (h P o)
theorem HoldsOffFinitelyManyPrimes.of (f : ∀ P, Q P) : HoldsOffFinitelyManyPrimes Q := ⟨∅, fun P _ => f P⟩
theorem HoldsOffFinitelyManyPrimes.mv (h : HoldsOffFinitelyManyPrimes Q) (s : G) : HoldsOffFinitelyManyPrimes fun P => Q (sm s P) := h.imp fun _ h P o => h _ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o)
theorem HoldsOffFinitelyManyPrimes.all {R : ℕ → MaximalIdealOfAlgebraicIntegers → Prop} (h : ∀ j, HoldsOffFinitelyManyPrimes (R j)) (n : ℕ) : HoldsOffFinitelyManyPrimes fun P => ∀ j < n, R j P := by
  induction n with
  | zero => exact .of (by simp)
  | succ n ih => exact (ih.and (h n)).mono fun P a j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (a.1 j) fun e => e ▸ a.2
theorem of_ev {R : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, R v) : HoldsOffFinitelyManyPrimes fun P => R (pl k P) :=
  (LocalLanglandsCorrespondence.pg.off_of_ev h).imp fun _ h P o => h P.1 P.2 o
theorem to_ev {R : AutomorphicTensorProduct.Pl k → Prop} (h : HoldsOffFinitelyManyPrimes fun P => R (pl k P)) : ∀ᶠ v in cofinite, R v :=
  let ⟨B, h⟩ := h
  LocalLanglandsCorrespondence.pg.ev_of_off (B := B) fun P hP o => h ⟨P, hP⟩ o
theorem under_place_eq_place₂ (h : k ≤ k') (P : MaximalIdealOfAlgebraicIntegers) : und h (pl k' P) = pl k P := PolarisedDeformation.ka.under_place_point h P.1 P.2
theorem sm_pow_succ₂ (s : G) (j : ℕ) (P : MaximalIdealOfAlgebraicIntegers) : sm (s ^ (j + 1)) P = sm (s ^ j) (sm s P) :=
  Subtype.ext (by simp only [sm, pow_succ, mul_smul])
theorem sm_pow_succ_left (s : G) (j : ℕ) (P : MaximalIdealOfAlgebraicIntegers) : sm (s ^ (j + 1)) P = sm s (sm (s ^ j) P) :=
  Subtype.ext (by simp only [sm, pow_succ', mul_smul])
theorem smul_pow_zero_maximalIdeal (s : G) (P : MaximalIdealOfAlgebraicIntegers) : sm (s ^ 0) P = P := Subtype.ext (by simp [sm])
section
variable {s : G} {σ : k ≃+* k} (hs : ∀ a : k, (σ a : Qb) = s a)
include hs
theorem below_pl_sm (P : MaximalIdealOfAlgebraicIntegers) : below σ.toRingHom (pl k (sm s P)) = pl k P := by
  obtain ⟨F, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt k P.1 P.2) (x' := PolarisedDeformation.pt k (sm s P).1 (sm s P).2) (s := s) (σ := σ) hs rfl
  exact (below_eq_iff _ _ _).2 t.ov
theorem qq_sm_eq (P : MaximalIdealOfAlgebraicIntegers) : GaloisComparison.qq k (sm s P).1 = GaloisComparison.qq k P.1 := by
  obtain ⟨F, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt k P.1 P.2) (x' := PolarisedDeformation.pt k (sm s P).1 (sm s P).2) (s := s) (σ := σ) hs rfl
  exact t.q.symm
omit hs in
theorem below_injective {v w : AutomorphicTensorProduct.Pl k} (h : below σ.toRingHom v = below σ.toRingHom w) : v = w := by
  have a := (below_eq_iff σ.toRingHom v _).1 h
  have b := (below_eq_iff σ.toRingHom w _).1 rfl
  exact HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective (a.trans b.symm))
theorem exists_hecke_eq_prod_conj (hc : HCj) (κ : Hecke k) (n : ℕ) : ∃ χ : Hecke k, (∀ x, χ.χ x = ∏ j ∈ Finset.range n, κ.χ ((cjA σ)^[j] x)) ∧
    HoldsOffFinitelyManyPrimes fun P => val χ (pl k P) = ∏ j ∈ Finset.range n, val κ (pl k (sm (s ^ j) P)) := by
  induction n with
  | zero => exact ⟨Hecke.one k, fun x => by simp [Hecke.one], .of fun P => by simp [Hecke.one, val]⟩
  | succ n ih =>
    obtain ⟨χ, a, b⟩ := ih
    obtain ⟨χ', a', b', -⟩ := hc k σ χ
    refine ⟨χ'.mul κ, fun x => ?_, (((of_ev b').and b).mv s).mono fun P e => ?_⟩
    · rw [Finset.prod_range_succ']
      show χ'.χ x * κ.χ x = _
      rw [a', a]
      rfl
    · rw [Finset.prod_range_succ', smul_pow_zero_maximalIdeal]
      simp only [sm_pow_succ₂]
      rw [← e.2, ← e.1, below_pl_sm hs]
      simp [val, Hecke.mul]
theorem nm1_iff (hU : AuA) (hc : HCj) (κ : Hecke k) (n : ℕ) :
    HasTrivialNorm σ n κ ↔ HoldsOffFinitelyManyPrimes fun P => ∏ j ∈ Finset.range n, val κ (pl k (sm (s ^ j) P)) = 1 := by
  obtain ⟨χ, a, b⟩ := exists_hecke_eq_prod_conj hs hc κ n
  constructor
  · intro h
    refine b.mono fun P e => ?_
    rw [← e, val, a, h]
    rfl
  · intro h x
    have : χ = Hecke.one k := ((hU k).2.1 χ).2.2 _ (to_ev ((b.and h).mono fun P e => by
      rw [e.1, e.2]; simp [Hecke.one, val]))
    rw [← a, this]
    rfl
end
theorem fd_eq (h : k ≤ k') (P : MaximalIdealOfAlgebraicIntegers) : fd h (pl k' P) = Nat.log (GaloisComparison.qq k P.1) (GaloisComparison.qq k' P.1) := by
  rw [fd, under_place_eq_place₂]
  exact congrArg₂ Nat.log (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P.1 P.2)).2.2.2.symm (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k' P.1 P.2)).2.2.2.symm
theorem val_heckeCharCompNorm (I : AutomorphicTensorProduct.In) (hU : AuA) (h : k ≤ k') (κ : Hecke k) :
    HoldsOffFinitelyManyPrimes fun P => val (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ) (pl k' P) = val κ (pl k P) ^ fd h (pl k' P) := by
  have o := of_ev ((hU k).2.1 (Hecke.one k)).1
  have o' := of_ev ((hU k').2.1 (Hecke.one k')).1
  have v1 : ∀ (K : Fld) [NumberField K] (v : AutomorphicTensorProduct.Pl K), val (Hecke.one K) v = 1 := fun K _ v => by simp [Hecke.one, val]
  have W : WBC h {o1 (Hecke.one k)} {o1 (Hecke.one k')} := to_ev ((o.and o').mono fun P e => by
    rw [under_place_eq_place₂, e.1, e.2, v1, v1]; simp)
  have W' := of_ev (((I.wops k k' h _ 0 _ 0).2 W).2.2.2.1 κ)
  have t := of_ev (((hU k).1 {o1 (Hecke.one k)}).2.2.2 κ)
  have t' := of_ev (((hU k').1 {o1 (Hecke.one k')}).2.2.2 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ))
  refine ((o.and o').and (W'.and (t.and t'))).mono fun P ⟨⟨a, b⟩, c, d, e⟩ => ?_
  rw [under_place_eq_place₂, d, e, a, b, v1, v1] at c
  simpa using c

section up
variable {K L K' L' : Fld} [NumberField K] [NumberField L] [NumberField K'] [NumberField L'] {p : ℕ} {s : G} {σ : L ≃+* L}
  {σ' : L' ≃+* L'} {κ : Hecke L}
theorem nm1_up (I : AutomorphicTensorProduct.In) (hU : AuA) (hc : HCj) (h : L ≤ L') (hs : ∀ a : L, (σ a : Qb) = s a) (hs' : ∀ a : L', (σ' a : Qb) = s a)
    (N : HasTrivialNorm σ p κ) : HasTrivialNorm σ' p (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ) := by
  refine (nm1_iff hs' hU hc _ p).2 ((((nm1_iff hs hU hc κ p).1 N).and
    (HoldsOffFinitelyManyPrimes.all (fun j => (val_heckeCharCompNorm I hU h κ).mv (s ^ j)) p)).mono fun P e => ?_)
  have f : ∀ j : ℕ, fd h (pl L' (sm (s ^ j) P)) = fd h (pl L' P) := fun j => by
    induction j with
    | zero => rw [smul_pow_zero_maximalIdeal]
    | succ j ih => rw [← ih, sm_pow_succ_left, fd_eq, fd_eq, qq_sm_eq hs, qq_sm_eq hs']
  rw [Finset.prod_congr rfl fun j hj => (e.2 j (Finset.mem_range.1 hj)).trans (by rw [f]), Finset.prod_pow, e.1, one_pow]

theorem not_dvd (a : K ≤ L) (b : K ≤ K') (h : L ≤ L') (c : K' ≤ L') (e : Gal K' ⊓ Gal L ≤ Gal L') (pp : p.Prime)
    (pw : ∀ g ∈ Gal K, g ^ p ∈ Gal L) (P : MaximalIdealOfAlgebraicIntegers) (u : Ine P.1 ≤ Gal L) {d : G} (hd : d ∈ AutomorphyLiftingStatement.loc K' P.1) (nd : d ∉ Gal L) :
    ¬ p ∣ fd h (pl L' P) := by
  rintro ⟨m, hm⟩
  obtain ⟨φ, hφ, e1⟩ := WeilDeligneTheory.weil.dense (PolarisedDeformation.pt K' P.1 P.2) L inferInstance d hd
  have hφ : φ ∈ WW K' P.1 := hφ
  obtain ⟨f, -, ef, w1, d1⟩ := SolubleTowers.InductionMatching.sub_data h P.1 P.2
  obtain ⟨f₁, -, -, w2, d2⟩ := SolubleTowers.InductionMatching.sub_data a P.1 P.2
  obtain ⟨-, -, -, w3, -⟩ := SolubleTowers.InductionMatching.sub_data b P.1 P.2
  rw [w3] at hφ
  have pL : φ ^ p ∈ WW L P.1 := w2 ▸ ⟨pow_mem hφ.1 p, pw φ (Gal_anti b hφ.2)⟩
  have pL' : φ ^ p ∈ WW L' P.1 := w1 ▸ ⟨pL, e ⟨pow_mem hφ.2 p, (w2 ▸ pL : _ ∈ WW K P.1 ⊓ Gal L).2⟩⟩
  obtain ⟨y, hy, dy⟩ := SolubleTowers.InductionMatching.ex_deg (k := L) P.1 P.2 (m * deg L' P.1 (φ ^ p))
  have hy' : y ∈ WW K P.1 ⊓ Gal L := w2 ▸ hy
  have z := SolubleTowers.InductionMatching.deg_zpow (k := K) P.1 P.2 hφ.1 p
  rw [zpow_natCast, d2 _ pL, d1 _ pL', ← ef.symm.trans hm |>.symm] at z
  have z' : deg K P.1 φ = deg K P.1 y := by
    rw [d2 y hy, dy]
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 pp.ne_zero) ?_
    rw [← z]
    push_cast
    ring
  have i : y⁻¹ * φ ∈ LocalInertiaGroup K P.1 := ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt K P.1 P.2) _ (mul_mem (inv_mem hy'.1) hφ.1)).1).1 (by
    have := WeilDeligneTheory.weil.mul (PolarisedDeformation.pt K P.1 P.2) _ (inv_mem hy'.1) _ hφ.1
    refine this.trans ?_
    show deg K P.1 y⁻¹ + deg K P.1 φ = 0
    rw [SolubleTowers.InductionMatching.deg_inv P.1 P.2 hy'.1, z', neg_add_cancel])
  exact nd (by simpa using mul_mem (mul_mem hy'.2 (u i.1)) e1)

theorem hne_heckeCharCompNorm (I : AutomorphicTensorProduct.In) (hU : AuA) (hc : HCj) (a : K ≤ L) (b : K ≤ K') (h : L ≤ L') (c : K' ≤ L')
    (e : Gal K' ⊓ Gal L ≤ Gal L') (pp : p.Prime) (pw : ∀ g ∈ Gal K, g ^ p ∈ Gal L) (m : s ∈ Gal K') (ns : s ∉ Gal L)
    (hs : ∀ a : L, (σ a : Qb) = s a) (hs' : ∀ a : L', (σ' a : Qb) = s a) (N : HasTrivialNorm σ p κ) (H : Hne σ κ) :
    Hne σ' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ) := by
  obtain ⟨A, A0, hA⟩ := TotallyRealFunctoriality.V4.exists_A L
  have u : HoldsOffFinitelyManyPrimes fun P => Ine P.1 ≤ Gal L := ⟨A.primeFactors, fun P o => hA P.1 P.2 fun mA => by
    have hp := P.2.isPrime
    rw [← Nat.prod_primeFactorsList A0.ne', Nat.cast_list_prod, ← Multiset.prod_coe] at mA
    obtain ⟨x, hx, xP⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 mA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact o q (List.mem_toFinset.2 hq) (Nat.prime_of_mem_primeFactorsList hq) xP⟩
  refine to_ev (((u.and (of_ev H)).and (((nm1_iff hs hU hc κ p).1 N).and (val_heckeCharCompNorm I hU h κ))).mono
    fun P ⟨⟨u, H⟩, N, V⟩ fx => ?_)
  have f' : pl L' (sm s P) = pl L' P := below_injective ((below_pl_sm hs' P).trans fx.symm)
  have f : pl L (sm s P) = pl L P := by rw [← under_place_eq_place₂ h, f', under_place_eq_place₂]
  have fb : below σ.toRingHom (pl L P) = pl L P := by conv_lhs => rw [← f, below_pl_sm hs]
  have fj : ∀ j : ℕ, pl L (sm (s ^ j) P) = pl L P := fun j => by
    induction j with
    | zero => rw [smul_pow_zero_maximalIdeal]
    | succ j ih => exact below_injective (σ := σ) (by rw [sm_pow_succ_left, below_pl_sm hs, ih, fb])
  simp only [fj, Finset.prod_const, Finset.card_range] at N
  have := P.2.isPrime
  have := (sm s P).2.isPrime
  obtain ⟨g, hg, eg⟩ := trans_primes L' P.1 (sm s P).1 (congrArg (·.asIdeal) f'.symm)
  have hd : g⁻¹ * s ∈ AutomorphyLiftingStatement.loc K' P.1 := ⟨by
    show (g⁻¹ * s) • P.1 = P.1
    rw [mul_smul, inv_smul_eq_iff]; exact eg, (Gal K').mul_mem ((Gal K').inv_mem (Gal_anti c hg)) m⟩
  have nd := not_dvd a b h c e pp pw P u hd fun x => ns (by simpa using mul_mem (Gal_anti h hg) x)
  have := Fact.mk pp
  rw [V]
  exact fun x => nd (orderOf_eq_prime N (H fb) ▸ orderOf_dvd_of_pow_eq_one x)
end up
end NonSolubleDescent.SupercuspidalWeilCharacters
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SupercuspidalWeilCharacters

theorem red (hT : TwistedTraceFormulaCriterion) (I : AutomorphicTensorProduct.In) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (a21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS) (hf : LocalLanglandsCorrespondence.ReciprocityFamilyProperties)
    (A : LocalLanglandsCorrespondence.GaloisWeilCharacterProperties) (Is : LocalLanglandsCorrespondence.Iso) (hU : AuA) (hc : HCj) : Red := by
  intro K L _ _ p s σ κ ⟨gL, pp, ix, sK, sL, hs⟩ uκ N F' _ h π π' w gF tF u u' e W sc H
  obtain ⟨P, rfl⟩ : ∃ P : MaximalIdealOfAlgebraicIntegers, pl F' P = w := ⟨⟨_, (ptV F' w).max⟩, LocalLanglandsCorrespondence.pg.place_point_of_placePoint w⟩
  obtain ⟨E, fE, rE, ⟨s', s'E, s'F⟩, eP, t, tF', eP', nt⟩ := fields a21 gF tF P.1 P.2 sK fun m => sL (Gal_anti h m)
  obtain ⟨K', hK'⟩ : ∃ K' : Fld, K' = K ⊔ E := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fld, L' = L ⊔ E := ⟨_, rfl⟩
  have fK : FiniteDimensional ℚ K' := hK' ▸ inferInstance
  have fL : FiniteDimensional ℚ L' := hL' ▸ inferInstance
  have nK := nf K'
  have nL := nf L'
  have GK : Gal K' = Gal K ⊓ Gal E := by rw [hK', Gal_sup]
  have eL : Gal L' = Gal L ⊓ Gal E := by rw [hL', Gal_sup]
  have b : K ≤ K' := hK' ▸ le_sup_left
  have h' : L ≤ L' := hL' ▸ le_sup_left
  have c : K' ≤ L' := hK' ▸ hL' ▸ sup_le_sup_right gL.1 E
  have sL' : s'⁻¹ * s ∈ Gal L := Gal_anti h s'F
  have s'K : s' ∈ Gal K := by simpa using mul_mem sK (inv_mem (Gal_anti gL.1 sL'))
  have s'L : s' ∉ Gal L := fun m => sL (by simpa using mul_mem m sL')
  have m' : s' ∈ Gal K' := GK ▸ ⟨s'K, s'E⟩
  have gL' : GalOver K' L' := ⟨c, fun g hg x hx => by
    rw [GK] at hg
    rw [eL] at hx ⊢
    exact ⟨gL.2 g hg.1 x hx.1, (Gal E).mul_mem ((Gal E).mul_mem hg.2 hx.2) ((Gal E).inv_mem hg.2)⟩⟩
  have hs₁ : ∀ a : L, (σ a : Qb) = s' a := fun a => by
    rw [hs, show s = s' * (s'⁻¹ * s) by simp, AlgEquiv.mul_apply, mem_Gal.1 sL' a a.2]
  obtain ⟨σ', hs'⟩ := LocalLanglandsCorrespondence.fx.ex_sig (K := L') (gL'.2 s' m') fun x hx => by simpa using gL'.2 _ (inv_mem m') x hx
  haveI nm : ((Gal L).subgroupOf (Gal K)).Normal := ⟨fun x hx g => gL.2 g g.2 x hx⟩
  have pw : ∀ g ∈ Gal K, g ^ p ∈ Gal L := fun g hg => by
    have := Subgroup.pow_index_mem ((Gal L).subgroupOf (Gal K)) ⟨g, hg⟩
    rw [show ((Gal L).subgroupOf (Gal K)).index = p from ix] at this
    exact this
  have inf : Gal K' ⊓ Gal L = Gal L' := by
    rw [GK, eL, inf_right_comm, inf_eq_right.2 (Gal_anti gL.1)]
  have ix' : (Gal L').relIndex (Gal K') = p := by
    rw [← inf, Subgroup.inf_relIndex_left, ← Subgroup.relIndex_subgroupOf (Gal_anti b)]
    have d := Subgroup.relIndex_dvd_index_of_normal ((Gal L).subgroupOf (Gal K)) ((Gal K').subgroupOf (Gal K))
    rw [show ((Gal L).subgroupOf (Gal K)).index = p from ix] at d
    refine ((Nat.dvd_prime pp).1 d).resolve_left fun x => s'L ?_
    exact Subgroup.relIndex_eq_one.1 x (show (⟨s', s'K⟩ : Gal K) ∈ _ from m')
  have tL := tr_le h tF
  have tL' := tr_sup tL rE hL'
  have uX : AutomorphicTensorProduct.Unit {π} := fun a m => by rw [Multiset.mem_singleton.1 m]; exact u
  obtain ⟨A', uA, W'⟩ := bc L L' h' tL tL' {π} uX
  have lc : ∀ Q, AutomorphyLiftingStatement.loc E Q = AutomorphyLiftingStatement.loc F' Q → AutomorphyLiftingStatement.loc L' Q = AutomorphyLiftingStatement.loc F' Q := fun Q x => by
    unfold AutomorphyLiftingStatement.loc at x ⊢
    rw [eL, inf_comm (Gal L), ← inf_assoc, x, inf_assoc, inf_eq_left.2 (Gal_anti h)]
  have ew : pl F' (sm t P) = pl F' P :=
    below_injective (σ := RingEquiv.refl F') ((below_pl_sm (s := t) (fun a => (mem_Gal.1 tF' a a.2).symm) P).trans (by
      conv_lhs => rw [← below_pl_sm (s := 1 ^ 0) (σ := RingEquiv.refl F') (fun a => by simp) P, smul_pow_zero_maximalIdeal]))
  obtain ⟨ρ, rfl, sc₁⟩ := loc_sc I x2 S hr hf A Is h h' tL tF tL' uX u' uA W W' P.1 P.2 (lc _ eP) sc
  obtain ⟨ρ', e', sc₂⟩ := loc_sc I x2 S hr hf A Is h h' tL tF tL' uX u' uA W W' (sm t P).1 (sm t P).2 (lc _ eP') (by
    have : SCusp (π'.f.loc (pl F' (sm t P))) := ew ▸ sc
    exact this)
  obtain rfl : ρ = ρ' := Multiset.singleton_inj.1 e'
  have uρ := uA ρ (Multiset.mem_singleton_self _)
  have uκ' := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm h' uκ
  have := P.2.isPrime
  have := (sm t P).2.isPrime
  have := (sm s' P).2.isPrime
  refine hT K' L' p s' σ' _ ⟨gL', pp, ix', m', fun x => s'L (Gal_anti h' x), hs'⟩ uκ' (nm1_up I hU hc h' hs₁ hs' N) c ρ
    (pl L' P) (pl L' (sm t P)) uρ ?_ (fun fx => ?_) (fun x => ?_) sc₁ sc₂
    (hne_heckeCharCompNorm I hU hc gL.1 b h' c inf.le pp pw m' s'L hs₁ hs' N H)
  · obtain ⟨-, -, -, w1, w2, -⟩ := (I.wops L L' h' _ 0 _ 0).2 W'
    have w3 := w2 σ σ' fun a => Subtype.ext ((hs' _).trans (hs₁ a).symm)
    have e1 : BaseChangeAndInduction.cjI σ {π} = twI κ {π} := by simp only [BaseChangeAndInduction.cjI, twI, Multiset.map_singleton, e]
    rw [e1] at w3
    have e2 := I.smo L' (BaseChangeAndInduction.cjI σ' {ρ}) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h' κ) {ρ})
      (fun a m => by rw [Multiset.mem_singleton.1 m]; exact ((hU L').2.2.2.2.2 σ' ρ).1 uρ)
      (fun a m => by rw [Multiset.mem_singleton.1 m]; exact ((hU L').2.2.2.1 ρ uρ).2.2.1 _ uκ')
      ((w3.and (w1 κ)).mono fun v x => x.1.trans x.2.symm)
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 e2))).2
  · have f' : pl L' (sm s' P) = pl L' P := below_injective ((below_pl_sm hs' P).trans fx.symm)
    obtain ⟨g, hg, eg⟩ := trans_primes L' P.1 (sm s' P).1 (congrArg (·.asIdeal) f'.symm)
    have hd : g⁻¹ * s' ∈ AutomorphyLiftingStatement.loc E P.1 := ⟨by
      show (g⁻¹ * s') • P.1 = P.1
      rw [mul_smul, inv_smul_eq_iff]; exact eg, (Gal E).mul_mem ((Gal E).inv_mem (eL ▸ hg : _ ∈ Gal L ⊓ Gal E).2) s'E⟩
    rw [eP] at hd
    exact s'L (by simpa using mul_mem (Gal_anti h' hg) (Gal_anti h hd.2))
  · rw [under_place_eq_place₂, under_place_eq_place₂] at x
    obtain ⟨g, hg, eg⟩ := trans_primes K' P.1 (sm t P).1 (congrArg (·.asIdeal) x.symm)
    exact nt g (GK ▸ hg : _ ∈ Gal K ⊓ Gal E).2 eg
end NonSolubleDescent
end
end
