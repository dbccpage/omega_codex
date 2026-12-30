import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace ArithmeticGroupCohomology.LargeDecompositionPlaces
variable {l : ℕ} {F : Fld} [NumberField F]
def p0 (l : ℕ) : Ideal (𝓞 ℚ) := Ideal.span {(l : 𝓞 ℚ)}
theorem p0_prime (hl : l.Prime) : Prime (l : 𝓞 ℚ) := by
  have h : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl
  have e : Rat.ringOfIntegersEquiv (l : 𝓞 ℚ) = (l : ℤ) := map_natCast _ _
  exact (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).1 (e ▸ h)
theorem p0_ne (hl : l.Prime) : p0 l ≠ ⊥ := by
  simpa [p0] using (p0_prime hl).ne_zero
theorem p0_max (hl : l.Prime) : (p0 l).IsMaximal :=
  ((Ideal.span_singleton_prime (p0_prime hl).ne_zero).2 (p0_prime hl)).isMaximal (p0_ne hl)
theorem p0_norm (l : ℕ) : Ideal.absNorm (p0 l) = l := by
  rw [p0, Ideal.absNorm_span_singleton, show (l : 𝓞 ℚ) = algebraMap ℤ _ (l : ℤ) by simp, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Module.finrank_self, pow_one]
  simp
theorem map_p0 (l : ℕ) : (p0 l).map (algebraMap (𝓞 ℚ) (𝓞 F)) = Ideal.span {(l : 𝓞 F)} := by
  rw [p0, Ideal.map_span, Set.image_singleton, map_natCast]
theorem under_eq (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) : w.asIdeal.under (𝓞 ℚ) = p0 l := by
  have := p0_max hl
  refine ((p0_max hl).eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under _ _)) ?_).symm
  rw [p0, Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact hw
theorem lies (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) : w.asIdeal.LiesOver (p0 l) := ⟨(under_eq hl hw).symm⟩
theorem f_iff (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) :
    (p0 l).inertiaDeg' w.asIdeal = 1 ↔ Nat.card (𝓞 F ⧸ w.asIdeal) = l := by
  have := lies hl hw
  have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (p0 l) (p0_max hl).isPrime (p0_ne hl)
  rw [p0_norm] at e
  have e' : Nat.card (𝓞 F ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := rfl
  rw [e', e]
  exact ⟨fun h => by rw [h, pow_one], fun h => Nat.pow_right_injective hl.two_le (by simpa using h)⟩
theorem v_eq (w : Pl F) (x : 𝓞 F) : Valued.v (algebraMap F (Fv w) (x : F)) = w.intValuation x := by
  have e := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (x : F)
  exact e.trans (w.valuation_of_algebraMap x)
theorem e_iff (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) :
    (p0 l).ramificationIdx' w.asIdeal = 1 ↔ Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ) := by
  have hle : (p0 l).map (algebraMap (𝓞 ℚ) (𝓞 F)) ≤ w.asIdeal := by
    rw [map_p0, Ideal.span_singleton_le_iff_mem]; exact hw
  have hv : Valued.v (l : Fv w) = w.intValuation (l : 𝓞 F) := by
    have := v_eq w (l : 𝓞 F)
    rwa [show algebraMap F (Fv w) (((l : 𝓞 F)) : F) = (l : Fv w) by simp] at this
  have hx0 : (l : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h0 := w.intValuation_ne_zero _ hx0
  obtain ⟨a, ha⟩ : ∃ a : ℤ, w.intValuation (l : 𝓞 F) = WithZero.exp a :=
    ⟨WithZero.log _, (WithZero.exp_log h0).symm⟩
  have m1 : a ≤ -1 := by
    have := (w.intValuation_le_pow_iff_mem (l : 𝓞 F) 1).2 (by rw [pow_one]; exact hw)
    rw [ha, WithZero.exp_le_exp] at this
    omega
  have m2 : a ≤ -2 ↔ (l : 𝓞 F) ∈ w.asIdeal ^ 2 := by
    rw [← w.intValuation_le_pow_iff_mem, ha, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  have k : (p0 l).ramificationIdx' w.asIdeal ≠ 1 ↔ a ≤ -2 := by
    rw [Ideal.ramificationIdx'_ne_one_iff hle, map_p0, Ideal.span_singleton_le_iff_mem, m2]
  rw [hv, ha, WithZero.exp_injective.eq_iff]
  constructor
  · intro h
    have : ¬ a ≤ -2 := fun c => k.2 c h
    omega
  · rintro rfl
    by_contra c
    have := k.1 c
    omega
theorem degOne_of_decomposition_le (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) (P : Ideal Zb) [P.IsMaximal]
    (hu : P.under (𝓞 F) = w.asIdeal) (hD : Dec P ≤ Gal F) : DegOne l w := by
  obtain ⟨e1, f1⟩ := (dict ℚ F P).2.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal]; exact inf_le_left.trans hD)
  rw [hu] at e1 f1
  have := lies hl hw
  have := p0_max hl
  have := w.isMaximal
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p0 l) _ (p0_ne hl)] at e1
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg (p0 l)] at f1
  exact ⟨hw, (f_iff hl hw).1 f1, (e_iff hl hw).1 e1⟩
theorem conjPlace_mem_placesOver₇ [IsCMField F] {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) : cP (E := F) w ∈ UnitaryTraceFormula.ovP F l := by
  change IsCMField.ringOfIntegersComplexConj F (l : 𝓞 F) ∈ w.asIdeal
  rw [map_natCast]
  exact hw
theorem conjPlace_ne_of_decomposition_le₂ [IsCMField F] {w : Pl F} (P : Ideal Zb) (hm : P.IsMaximal)
    (hu : P.under (𝓞 F) = w.asIdeal) (hD : Dec P ≤ Gal F) : cP (E := F) w ≠ w := by
  intro e
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have h1 : (c⁻¹ • P).under (𝓞 F) = w.asIdeal := by
    rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc hu]; exact congrArg _ e
  have := LocalLiftingRing.smul_max c⁻¹ hm
  obtain ⟨g, hg, e2⟩ := CharactersWithLocalConditions.trans_primes F P (c⁻¹ • P) (hu.trans h1.symm)
  have h3 : g⁻¹ * c⁻¹ ∈ Dec P := CharactersWithLocalConditions.mem_Dec.2 (by rw [mul_smul, e2, inv_smul_smul])
  have hcF : c ∈ Gal F := by
    have := mul_mem hg (hD h3)
    simpa using this
  refine IsCMField.complexConj_ne_one F (AlgEquiv.ext fun x => Subtype.ext ?_)
  exact (AutomorphicRepresentationsGL.La.cc_eq hc x).trans (CharactersWithLocalConditions.mem_Gal.1 hcF x x.2)
theorem pair_sub {α : Type} (c : α → α) (hc : ∀ x, c (c x) = x) (A : Finset α)
    (hA : ∀ x ∈ A, c x ∈ A ∧ c x ≠ x) (j : ℕ) (hj : 2 * j ≤ A.card) :
    ∃ J ⊆ A, J.card = 2 * j ∧ ∀ x ∈ J, c x ∈ J := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨J, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨x, hx, hxJ⟩ : ∃ x ∈ A, x ∉ J := by
      by_contra! h
      have := Finset.card_le_card (show A ⊆ J from h)
      omega
    have hcJ : c x ∉ J := fun m => hxJ (hc x ▸ h3 _ m)
    have hne : x ≠ c x := (hA x hx).2.symm
    refine ⟨insert x (insert (c x) J), ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hx
      · exact (hA x hx).1
      · exact h1 hy
    · rw [Finset.card_insert_of_notMem (by simp [hne, hxJ]), Finset.card_insert_of_notMem hcJ, h2]
      ring
    · intro y hy
      simp only [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inr (.inl rfl)
      · exact .inl (hc x)
      · exact .inr (.inr (h3 _ hy))
theorem exists_finset_placesOver_card_eq_finrank (hl : l.Prime) (H : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w) :
    ∃ T : Finset (Pl F), (∀ w, w ∈ T ↔ w ∈ UnitaryTraceFormula.ovP F l) ∧ T.card = Module.finrank ℚ F := by
  have := p0_max hl
  have s := Ideal.sum_ramification_inertia (𝓞 F) ℚ F (p0_ne hl)
  set S := IsDedekindDomain.primesOverFinset (p0 l) (𝓞 F) with hS
  have mem : ∀ Q, Q ∈ S ↔ Q ∈ (p0 l).primesOver (𝓞 F) := fun Q =>
    IsDedekindDomain.mem_primesOverFinset_iff (p0_ne hl) (𝓞 F)
  have toW : ∀ Q ∈ S, ∃ w ∈ UnitaryTraceFormula.ovP F l, w.asIdeal = Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := (mem Q).1 hQ
    have hlQ : (l : 𝓞 F) ∈ Q := by
      have : (l : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) := by
        rw [← h2.over]; exact Ideal.mem_span_singleton_self _
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
      exact this
    have n0 : Q ≠ ⊥ := fun e => (Nat.cast_ne_zero.2 hl.ne_zero : (l : 𝓞 F) ≠ 0) (by simpa [e] using hlQ)
    exact ⟨⟨Q, h1, n0⟩, hlQ, rfl⟩
  have toS : ∀ w ∈ UnitaryTraceFormula.ovP F l, w.asIdeal ∈ S := fun w hw => (mem _).2 ⟨w.isPrime, lies hl hw⟩
  have inj : Function.Injective (fun w : Pl F => w.asIdeal) := fun a b e =>
    IsDedekindDomain.HeightOneSpectrum.ext e
  have fin : (UnitaryTraceFormula.ovP F l).Finite := Set.Finite.of_finite_image
    (S.finite_toSet.subset (by rintro _ ⟨w, hw, rfl⟩; exact toS w hw)) inj.injOn
  refine ⟨fin.toFinset, fun w => by simp, ?_⟩
  have im : fin.toFinset.image (fun w : Pl F => w.asIdeal) = S := by
    ext Q
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact toS w hw, fun hQ => by
      obtain ⟨w, hw, e⟩ := toW Q hQ
      exact ⟨w, hw, e⟩⟩
  have one : ∀ Q ∈ S, (p0 l).ramificationIdx' Q * (p0 l).inertiaDeg' Q = 1 := fun Q hQ => by
    obtain ⟨w, hw, rfl⟩ := toW Q hQ
    have d := H w hw
    rw [(e_iff hl hw).2 d.2.2, (f_iff hl hw).2 d.2.1]
  rw [Finset.sum_congr rfl one] at s
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at s
  rw [← s, ← im, Finset.card_image_of_injective _ inj]
theorem split_all (C l : ℕ) (F : Fld) [NumberField F] [IsCMField F] (hl : l.Prime) (hL : PolarisedDeformation.Lrg C l F)
    (w : Pl F) (hw : w ∈ UnitaryTraceFormula.ovP F l) : DegOne l w ∧ cP (E := F) w ≠ w := by
  obtain ⟨P, hm, hu⟩ := WeilDeligneTheory.exists_over F w
  have := hm
  have hlP : (l : Zb) ∈ P := (CharactersWithLocalConditions.nat_mem_under F P l).1 (hu ▸ hw)
  have hD := hL.2 P hm hlP
  exact ⟨degOne_of_decomposition_le hl hw P hu hD, conjPlace_ne_of_decomposition_le₂ P hm hu hD⟩
theorem large_decomposition_condition_all (l : ℕ) (F : Fld) [NumberField F] [IsCMField F] (w₀ : Pl F) (n : ℕ) (hl : l.Prime)
    (H : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) (h₀ : w₀ ∈ UnitaryTraceFormula.ovP F l)
    (hn : n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F)) :
    ∃ (Js : Finset (Pl F)) (b : ℕ), b ≤ 3 ∧ 2 * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧
      ∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀ := by
  obtain ⟨T, hT, hc⟩ := exists_finset_placesOver_card_eq_finrank hl fun w hw => (H w hw).1
  set d := Fintype.card (AutomorphicRepresentationsGL.CP F) with hd
  have hfr : Module.finrank ℚ F = 2 * d := by
    rw [IsTotallyComplex.finrank, hd, InfinitePlace.nrComplexPlaces]
    congr 1
    exact congrArg (fun i => @Fintype.card _ i) (Subsingleton.elim _ _)
  have pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have cc : ∀ x : Pl F, cP (E := F) (cP (E := F) x) = x := AutomorphyLiftingStatement.cPl_cPl
  have m₀ : w₀ ∈ T := (hT _).2 h₀
  have m₁ : cP (E := F) w₀ ∈ T := (hT _).2 (conjPlace_mem_placesOver₇ h₀)
  have ne₀ : cP (E := F) w₀ ≠ w₀ := (H _ h₀).2
  set A := (T.erase w₀).erase (cP (E := F) w₀) with hA
  have cA : A.card = 2 * d - 2 := by
    rw [hA, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne₀, m₁⟩), Finset.card_erase_of_mem m₀, hc, hfr]
    omega
  have sA : ∀ x ∈ A, cP (E := F) x ∈ A ∧ cP (E := F) x ≠ x := fun x hx => by
    simp only [hA, Finset.mem_erase] at hx
    obtain ⟨a, b, m⟩ := hx
    have mo := (hT _).1 m
    refine ⟨?_, (H x mo).2⟩
    simp only [hA, Finset.mem_erase]
    refine ⟨fun e => b ?_, fun e => a ?_, (hT _).2 (conjPlace_mem_placesOver₇ mo)⟩
    · rw [← cc x, e, cc]
    · rw [← cc x, e]
  obtain ⟨J, j1, j2, j3⟩ := pair_sub (cP (E := F)) cc A sA ((4 * d - n - 1) / 4) (by omega)
  refine ⟨J, (4 * d - n - 1) % 4, by omega, by omega, fun w hw => ?_⟩
  have hwA := j1 hw
  simp only [hA, Finset.mem_erase] at hwA
  exact ⟨(hT _).1 hwA.2.2, j3 w hw, hwA.2.1⟩
end ArithmeticGroupCohomology.LargeDecompositionPlaces
end
end
section
noncomputable section
namespace ArithmeticGroupCohomology
theorem lrgSplit : ArithmeticGroupCohomology.LargePrimeSplits := fun C l F _ _ hl hL w hw => LargeDecompositionPlaces.split_all C l F hl hL w hw
theorem stablePlaceSetExists_holds : ArithmeticGroupCohomology.StablePlaceSetExists := fun l F _ _ w₀ n hl H h₀ hn => LargeDecompositionPlaces.large_decomposition_condition_all l F w₀ n hl H h₀ hn
end ArithmeticGroupCohomology
end
end
