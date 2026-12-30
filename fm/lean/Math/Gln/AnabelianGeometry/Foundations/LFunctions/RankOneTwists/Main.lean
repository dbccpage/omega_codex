import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.ConductorBound
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.GaloisCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Reciprocity
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RankOneTwistsMain
open HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula ComapCoprimePartFixed FinitelyManyRamifiedPlaces RankOneTwistsPart01 DifferentAndSwanConductor CoverConductors GaussSumTwisting ConductorBound₂ FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {S : ValuationSubringSet K}
theorem bd (hD : DD) (hF : DifferentInCovers) (h : RamificationBound₃) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hS : S.Finite) (N : OpenNormalSubgroup (GK K)) : ∃ n, Bd l p S N n := by
  choose b hb using h l p ka K hB N
  obtain ⟨n, hn⟩ := (hS.image b).bddAbove
  refine ⟨n, fun H μ s a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨t, ht, z⟩ := (kk_spec₂ hD hF hB a1 a2).2.2.2.1
  have := hb _ H μ s t _ a1 a2 rfl a4 a5 ht ((z _).2 rfl)
  have e := Nat.mul_le_mul_right (ee H s) (hn ⟨_, a3, rfl⟩)
  exact ⟨this.1.trans (by exact_mod_cast e), conductorBound_mono this.2 e⟩
theorem up1 (V : ValuationSubring K) : ∃ s : ClosureValuationSubring K, below s = V := by
  obtain ⟨s, h, h'⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K (Cl K)).comp V.subtype)
  refine ⟨s, le_antisymm (fun x hx => by_contra fun e => ?_) fun x hx => h ⟨x, hx⟩⟩
  have x0 : x ≠ 0 := fun z => e (z ▸ V.zero_mem)
  have := h'.1 ⟨_, (V.mem_or_inv_mem x).resolve_left e⟩ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by simp [x0])))
  rw [V.valuation_eq_one_iff] at this
  exact e ((V.valuation_le_one_iff x).1 (le_of_eq (by simpa using this)))
theorem nt {s : ClosureValuationSubring K} (h : below s ≠ ⊤) : s ≠ ⊤ := fun e => h (by rw [e]; rfl)
theorem sne {C : CoordinateChart K} (h : IsAdmissibleCurveCoordinates C ka S) (V : ValuationSubring K) (hV : V ≠ ⊤) : ∃ v : B.HPlace ka K, v.1 ∈ S := by
  obtain ⟨-, -, _, hK, -, h, -⟩ := h
  by_contra e
  push Not at e
  obtain ⟨s, rfl⟩ := up1 V
  obtain ⟨v, -⟩ := exists_place_eq_below (ka := ka) (nt hV)
  have hB := base_holds ka K hK
  choose t ht using hB.1
  obtain ⟨a, ha, c, -, c1, c2⟩ := (h _ (e v)).2 _ ((v.1.valuation_le_one_iff _).1 (ht v).1.le)
  have a1 : v.1.valuation a = v.1.valuation (t v) := by rw [← c2, map_mul, c1, mul_one]
  have t0 := fun w => zero_lt_iff.2 (B.Voc_unif_ne_zero w (ht w))
  have a0 : a ≠ 0 := fun z => (t0 v).ne (by rw [← a1, z, map_zero])
  obtain ⟨D, hD⟩ := hB.2.2.2.2.1 a a0
  have d1 : D v = 1 := zpow_right_injective₀ (t0 v) (ht v).1.ne (by simp only [← hD v _ (ht v), a1, zpow_one])
  refine (hB.2.2.2.2.2.1 a D a0 hD).not_gt (Finset.sum_pos' (fun w _ => mul_nonneg ?_ (by positivity)) ⟨v, by simp [d1], ?_⟩)
  · have : a ∈ w.1 := Algebra.adjoin_induction (p := fun x _ => x ∈ w.1) (by rintro _ ⟨i, rfl⟩; exact (h _ (e w)).1 i) w.2.1
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) ha
    rwa [← w.1.valuation_le_one_iff, hD w _ (ht w), zpow_le_one_iff_right_of_lt_one₀ (t0 w) (ht w).1] at this
  · have := (hB.2.2.2.2.2.2.1 v).1
    simp only [d1]; omega
theorem wc {N : OpenNormalSubgroup (GK K)} (g : GK K) : ∀ h ∈ WildInertiaOver p S ∩ N, g * h * g⁻¹ ∈ WildInertiaOver p S ∩ N := fun h ⟨⟨⟨s, a, b, c⟩, d⟩, e⟩ =>
  ⟨⟨⟨act g s, act_ne g a, by rwa [below_act], inert_conj g c⟩, fun U => (d U).imp fun n hn => by
    rw [conj_pow]; exact U.isNormal'.conj_mem _ hn g⟩, N.isNormal'.conj_mem _ e g⟩
theorem c0 (hB : IsFunctionFieldCharPrimeToEll l p ka K) {φ : K} {y : Cl K} (ψ : AddChar (Cl K) (PadicAlgClosure₃ l)) (hy : y ^ p - y = algebraMap K _ φ) (h : ∀ s, IsPlaceOff S s → algebraMap K _ φ ∈ s) :
    ∃ c : GK K → PadicAlgClosureIntegers₅ l, IsOpenKernelRepresentation ⊤ (InertiaOff₂ S) (o1 c) ∧ (∀ g, c g ^ p = 1) ∧ ∀ g, up _ c g = ψ (g y - y) := by
  obtain ⟨hp, -, _, _, -⟩ := hB
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have e : ∀ n : ℕ, ψ 1 ^ n = ψ n := fun n => by rw [← nsmul_one, AddChar.map_nsmul_eq_pow]
  have e1 : ψ 1 ^ p = 1 := by simp [e]
  let z : PadicAlgClosureIntegers₅ l := ⟨ψ 1, IsIntegral.of_pow hp.pos (e1 ▸ isIntegral_one)⟩
  let ζ := Units.ofPowEqOne z p (Subtype.ext e1) hp.ne_zero
  have hζ : ζ ^ p = 1 := Units.ext (Subtype.ext e1)
  refine ⟨fun g => artinSchreierChar p φ y hy ζ hζ g, isOpenKernelRepresentation_of_trivial_on ⟨isMultiplicativeOn_rankOne_iff.2 (by simp), fun g hg => o1_one.2 (congrArg Units.val hg)⟩ le_top artinSchreierChar_open ?_, fun g => ?_, fun g => ?_⟩
  · rintro g - ⟨s, a, b⟩
    exact artinSchreierChar_inert s (artinSchreierChar_int hp.two_le hy s (h s a)) g b
  · simp only [artinSchreierChar_ap g _ (galois_apply_eq_add_artinSchreierShift p φ y hy g)]
    rw [← Units.val_pow_eq_pow_val, pow_right_comm, hζ, one_pow, Units.val_one]
  · rw [sub_eq_of_eq_add' (galois_apply_eq_add_artinSchreierShift p φ y hy g), ← e]; rfl
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RankOneTwistsMain
namespace PadicSections.G
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory RankOneTwistsMain HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula ComapCoprimePartFixed FinitelyManyRamifiedPlaces DifferentAndSwanConductor CoverConductors GaussSumTwisting ConductorBound₂
theorem rankOneImplicationOfDerivations_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RankOneImplicationOfDerivations := by
  intro hD hR hK hE _ hI hN hF hb hA hG l _ ka K _ _ _ C _ S _ _ ok hl _
  obtain ⟨hp, hc, _, hk, fS, -⟩ := id ok
  have := Fintype.ofFinite ka
  have hB : IsFunctionFieldCharPrimeToEll l C.p ka K := ⟨hp, hl, ‹_›, charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hc), hk⟩
  have E : LocalFrobeniusFacts C.p K := fun H h => (hE l _ ka K hB H h).2
  choose n hn using bd hD hF hb hB fS
  refine ⟨fun N => 2 * n N + 1, fun Rr fR dj ⟨V, hV, hV'⟩ => ⟨_, ta hD hF hB hN E Rr, ?_⟩⟩
  rintro N m hm ch D ⟨-, -, hpm, φ, y, ψ, h1, hy, h2, h3⟩
  obtain ⟨D', d1, d2⟩ : ∃ D' : ClosureValuationSubring K → ℤ, D' ⊤ = 0 ∧ ∀ (x : P ka K) s, below s = x.1 → D' s = D x :=
    ⟨fun s => if hs : s ≠ ⊤ then D (exists_place_eq_below hs).choose else 0, by simp, fun x s e => by
      have hs := nt (e ▸ x.2.2)
      simp only [dif_pos hs]
      exact congrArg D (Subtype.ext ((exists_place_eq_below hs).choose_spec.trans e))⟩
  have d3 : ∀ s, D' s ≠ 0 → IsPlaceOff S s ∧ below s ∈ Subtype.val '' (D.support : Set (P ka K)) := fun s h => by
    have hs : s ≠ ⊤ := fun e => h (e ▸ d1)
    obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
    obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hk).1 v
    rw [d2 v s hv.symm] at h
    exact ⟨⟨hs, fun z => h ((h3 v t ht).1 (hv ▸ z)).1⟩, v, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h), hv⟩
  have L := lc hD hB (le_trans (by simp) hm) hpm φ D D' d2 h3
  obtain ⟨c, c1, c2, c3⟩ := c0 (S := S) hB ψ hy fun s hs => (L s hs.1).2.1 hs.2
  obtain ⟨v, hv⟩ := sne ok V hV'
  obtain ⟨s₀, e₀⟩ := up1 v.1
  refine ⟨c, D', fun g => (c3 _).trans (h2 g).symm, d2, ⟨⟨fR, fS, dj, ⟨V, hV, hV'⟩, ⟨_, hv, v.2.2⟩, fun g _ s => ?_,
    (fin_r E (H := ⊤) isOpen_univ (D.support.finite_toSet.image Subtype.val)).subset fun o ho => ⟨(d3 _ ho).1.1, (d3 _ ho).2⟩, fun s h => (d3 s h).1⟩,
    Set.inter_subset_left, wc, c1, c2, fun s hs hs' => by_contra fun e => ?_⟩,
    fb hR hK hE hI hD hF hA hG hB (nt (e₀ ▸ v.2.2)) (e₀ ▸ hv) L h1 hy c1 c3 hm (hn N) fR fS dj fun s h => (d3 s h).1⟩
  · by_cases hs : s = ⊤
    · subst hs; rfl
    · obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
      rw [d2 v s hv.symm, d2 v _ ((below_act g s).trans hv.symm)]
  push Not at e
  obtain ⟨ka', K', _, _, _, j, i, r, b, pi, Dc⟩ := ex (H := ⊤) hE hI hB isOpen_univ
  obtain ⟨A, hA'⟩ := fs Dc fS
  obtain ⟨g, K0, om, ψ', c', -, a2, -, a4, a5⟩ := st Dc hD hF hA hG hB hs L h1 hy c1 c3 hA' hm fun v hv =>
    (hn N ⊤ 1 _ isOpen_univ (b v).2 ((hA' v).1 hv) (fun _ _ => trivial) (rf_o1_one (H := ⊤) isOpen_univ)).1
  have a6 := (a5 0 0 1 1 p0 (by simp) p0.1 (by simp) fun v _ => by simpa using by positivity).1
  rw [mul_one, mul_one] at a6
  have q := bel Dc hs (pl Dc hs)
  generalize b.symm _ = w at q
  have wA := (hA' w).2 (q ▸ hs')
  have := conductor_le_of_conductorBound Dc a6 a2 (hn N ⊤ c _ isOpen_univ (b w).2 (q ▸ hs') (fun _ _ => trivial) ⟨c1.1, c1.2.1, fun x _ hx => o1_one.2 ?_⟩).2
  · have := a4 w wA
    simp only [Finsupp.sub_apply, Finsupp.filter_apply, wA, if_true, Finsupp.zero_apply] at *
    push_cast at *
    omega
  obtain ⟨s', -, u, u'⟩ := hx.1.1
  obtain ⟨g, rfl⟩ := InfinitelyManyPlacesLemmas.conj s' s (Eq.trans u q.symm)
  have := e _ (wc g x ⟨wildInertiaOver_mono (by simpa [← q] using hs') hx.1, hx.2⟩) (inert_conj g u')
  have m := isMultiplicativeOn_rankOne_iff.1 c1.1
  rwa [m.2 _ trivial _ trivial, m.2 _ trivial _ trivial, mul_right_comm, ← m.2 _ trivial _ trivial, mul_inv_cancel, m.1, one_mul] at this
end PadicSections.G
