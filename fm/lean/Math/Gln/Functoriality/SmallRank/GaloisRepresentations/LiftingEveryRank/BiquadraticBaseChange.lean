import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.SelfTwistTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.LiftingTheoremB
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
namespace GaloisAscentSplitSquares
open AutomorphicTensorProduct (Isob WBC cf)
variable {l n : ℕ} [Fact l.Prime]

lemma unit_singleton_of_unitary {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} :=
  fun _ m => Multiset.mem_singleton.1 m ▸ u

theorem step (gl : BaseChangeAndInduction.Glob) (p1 : BaseChangeAndInduction.P1) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) {K K' : Fld} [NumberField K] [NumberField K']
    [IsCMField K] [IsCMField K'] {s σ η} (C : AutomorphicRepresentationsGL.CycExt K K' 2 s σ η) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} (hn : 0 < n) (u : π.Unitary) (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal K') (gen R)) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ WBC C.le {cf π hn} {cf π' hn} := by
  have hd := Nat.prime_two
  have ua := unit_singleton_of_unitary hn u
  obtain ⟨A', uA, wA⟩ := bcw K K' C.le (.inr inferInstance) (.inr inferInstance) _ ua
  by_cases ht : AutomorphicTensorProduct.twI η {cf π hn} = {cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    obtain ⟨ξ, hξ, hs⟩ := C.hom
    obtain ⟨χ, hχ, a⟩ := C.eta
    have s1 : s ∉ Gal K' := fun m => by
      have := (hξ ⟨s, C.mem⟩).2 m
      rw [hs] at this
      exact one_ne_zero (ofAdd_eq_one.1 this)
    exact ka.no_twist hn h.1 C.le irr C.mem s1 (HalfExponentBaseChange.tr_zero gl inferInstance hn h hχ a ht')
  · have c : A'.card = 1 := by
      rw [BaseChangeAndInduction.TwistActionPoleCount.isobaricTwist_eq_map, Multiset.map_singleton, Multiset.singleton_inj] at ht
      have h0 := BaseChangeAndInduction.TwistActionPoleCount.Tt_zero η
      have c1 : BaseChangeAndInduction.ipI A' A' = 1 := by
        rw [BaseChangeAndInduction.TwistActionPoleCount.scalarProduct_weakBaseChange C hd p1 ua ua uA uA wA wA, BaseChangeAndInduction.TwistActionPoleCount.twistOrbitSum_singleton, BaseChangeAndInduction.TwistActionPoleCount.isobaricInner_singleton]
        have := BaseChangeAndInduction.TwistActionPoleCount.count_orbit (fun j => BaseChangeAndInduction.TwistActionPoleCount.HeckePowerTwist η j (cf π hn)) hd.pos fun j hj hjd => by
          obtain rfl : j = 1 := by omega
          simpa [h0] using ht
        simpa [h0] using this
      have cl := BaseChangeAndInduction.TwistActionPoleCount.card_le_isobaricInner A'
      have ne : A' ≠ 0 := by rintro rfl; rw [show BaseChangeAndInduction.ipI (0 : Isob K') 0 = 0 from rfl] at c1; omega
      have := Multiset.card_pos.2 ne; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c
    have rk := ka.rank_eq gl C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), wA⟩

theorem uniq (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {K K' : Fld} [NumberField K] [NumberField K'] {h : K ≤ K'} {A : Isob K} {B B' : Isob K'}
    (u : AutomorphicTensorProduct.Unit B) (u' : AutomorphicTensorProduct.Unit B') (w : WBC h A B) (w' : WBC h A B') : B = B' :=
  smo _ _ _ u u' (by filter_upwards [w, w'] with x a b; rw [a, b])

theorem conjSelfDual_baseChange (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) {K K' : Fld} [NumberField K] [NumberField K'] [IsCMField K']
    {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') : IsUnitaryConjSelfDual π → IsUnitaryConjSelfDual π' := by
  rintro ⟨uπ, _, hc⟩
  obtain ⟨hle, hn, wbc⟩ := bc
  refine ⟨uπ', inferInstance, ?_⟩
  have W := (wops K K' hle {cf π hn} {cf π hn} {cf π' hn} {cf π' hn}).2 wbc
  have w1 := W.2.2.2.2.1 (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj K').toRingEquiv
    fun a => AutomorphicTensorProduct.conj_incl hle a
  have w2 := W.2.2.1
  have e1 : BaseChangeAndInduction.cjI (IsCMField.complexConj K).toRingEquiv {cf π hn} = AutomorphicTensorProduct.dualI {cf π hn} := by
    simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton, hc]
  rw [e1] at w1
  have u1 : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.cjI (IsCMField.complexConj K').toRingEquiv {cf π' hn}) := BaseChangeAndInduction.TwistActionPoleCount.unitary_isobaricConj₃ _ (unit_singleton_of_unitary hn uπ')
  have u2 : AutomorphicTensorProduct.Unit (AutomorphicTensorProduct.dualI {cf π' hn}) := by
    simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton]; exact unit_singleton_of_unitary hn uπ'.dual
  have := uniq smo u1 u2 w1 w2
  simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton] at this
  exact (BaseChangeAndInduction.TwistActionPoleCount.cf_inj₂ _ _).1 (Multiset.singleton_inj.1 this)

theorem form_up (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (p1 : BaseChangeAndInduction.P1) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts)
    (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (b4 : TotallyRealFunctoriality.BiquadraticBaseChangeExists) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF)
    {F : Fld} [NumberField F] [IsCMField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B) {π : Cusp F (Fin n)}
    {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (c : IsUnitaryConjSelfDual π) (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal Q.k) (gen R))
    (hB : ∀ v ∉ B, (π.loc v).Sph) : ∃ π' : Cusp Q.k (Fin n), IsUnitaryConjSelfDual π' ∧ IsAttachedHalfExponent π' ι e R ∧
      (∀ φ, π'.inf φ = π.inf (φ.comp (AutomorphicRepresentationsGL.incl Q.le))) ∧
      ∀ x, AutomorphicTensorProduct.und Q.le x ∈ B → (π.loc (AutomorphicTensorProduct.und Q.le x)).Sph → (π'.loc x).Sph := by
  have u := c.1
  obtain ⟨π₁, u₁, w₁⟩ := step gl p1 wops bcw Q.C₁ hn u h fun V hV => irr V fun g hg => hV g (Gal_anti Q.C₂.le hg)
  have a₁ := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn h π₁ Q.C₁.le).1 ⟨_, hn, w₁⟩
  obtain ⟨π₂, u₂, w₂⟩ := step gl p1 wops bcw Q.C₂ hn u₁ a₁ irr
  have a₂ := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn a₁ π₂ Q.C₂.le).1 ⟨_, hn, w₂⟩
  have bc := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn h π₂ Q.le).2 a₂
  obtain ⟨A, uA, wA, xA⟩ := b4 F Q B (cf π hn) (.inr inferInstance) hQ u hB
  obtain rfl := uniq smo uA (unit_singleton_of_unitary hn u₂) wA bc.2.2
  refine ⟨π₂, conjSelfDual_baseChange smo wops u₂ bc c, a₂, fun φ => ?_, fun x m s =>
    (DworkFamily.BrauerFrobeniusData.exact pl sf gl ex Q hn u u₂ xA (hQ _ m).1 (hQ _ m).2.1 s rfl).1⟩
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ (unit_singleton_of_unitary hn u₁) (unit_singleton_of_unitary hn u₂)).1 w₂ φ
  have i₁ := (ibc _ _ 2 _ _ _ Q.C₁ Nat.prime_two inferInstance _ _ (unit_singleton_of_unitary hn u) (unit_singleton_of_unitary hn u₁)).1 w₁
    (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le))
  have i := i₂.trans i₁
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i
  exact i

theorem regularAlgebraic_of_arithmeticProgression {K : Fld} [NumberField K] (π : Cusp K (Fin n)) {u : ℕ} {a : ℤ} (hu : 0 < u)
    (ha : 2 * a = (n - 1) * (1 - u)) (h : HasArithmeticProgressionWeights π u) : π.IsRegularAlgebraic := by
  refine ⟨fun _ i => (1 - u : ℤ) * (i : ℤ) - a, fun τ => ⟨fun x y hab => ?_,
    (h τ).trans (kb.univ_map_eq u _ fun i => ?_).symm⟩⟩
  · have : (x : ℤ) ≤ y := by exact_mod_cast hab
    have : (1 : ℤ) ≤ u := by exact_mod_cast hu
    dsimp only; nlinarith
  · have e : (2 * a : ℂ) = (n - 1) * (1 - u) := by exact_mod_cast ha
    simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; linear_combination e / 2
end GaloisAscentSplitSquares
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open GaloisAscentSplitSquares

theorem T.upF (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (p1 : BaseChangeAndInduction.P1) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts)
    (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (b4 : TotallyRealFunctoriality.BiquadraticBaseChangeExists) (hFl : PolarisedDeformation.K.Fl) : T.UpF := by
  intro l n _ F _ _ ι π r R one c ra att L
  have hn : 0 < n := by omega
  obtain ⟨B₁, h₁⟩ := big_up L.rep L.big
  obtain ⟨B₂, h₂⟩ := DworkFamily.InitialDataFieldChoice.exists_finset_places_over_primes (F := F) {l}
  have fr : {v | ¬ (π.loc v).Sph}.Finite := Filter.eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  refine ⟨B₁ ∪ B₂ ∪ fr.toFinset, fun Q hQ => ?_⟩
  have ml : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ B₂ ∪ fr.toFinset :=
    fun P hP m => Finset.mem_union_left _ (Finset.mem_union_right _
      (h₂ P hP fun o => o l (Finset.mem_singleton_self _) Fact.out m))
  have fd := DworkFamily.InitialDataFieldChoice.sq_fd hFl Q
  have L' := lf_of_le_of_big fd Q.le L (h₁ Q.k Q.le fun P hP m =>
    DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP (Finset.mem_union_left _ (Finset.mem_union_left _ m)))
  obtain ⟨π', c', a', i', s'⟩ := form_up gl ex p1 wops smo ibc bcw b4 AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF Q hQ hn c att (irreducible_of_lf L').2
    fun v m => by
      by_contra z
      exact m (Finset.mem_union_right _ (fr.mem_toFinset.2 z))
  refine ⟨fd, Q.le, L', fun P hP m => DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP (ml P hP m), π', c', ?_, a',
    fun w τ => ⟨(w (τ.comp (AutomorphicRepresentationsGL.incl Q.le))).1, (i' τ).trans (w _).2⟩, fun P hP m s => ⟨hP, ?_⟩⟩
  · obtain ⟨a, ha⟩ := ra
    exact ⟨fun τ => a (τ.comp (AutomorphicRepresentationsGL.incl Q.le)), fun τ => ⟨(ha _).1, (i' τ).trans (ha _).2⟩⟩
  · have e := ke.under_place_point_of_le F Q.k P hP Q.le
    exact s' _ (e ▸ ml P hP m) (e ▸ s.2)

theorem automorphyLiftingStepCM_of (hE : LiftG) (hO : AutomorphyLifting.LiftG) (hU : T.UpF) (hD : T.BiquadraticDescent) (hAt : At) : AutomorphyLiftingStepCM := by
  intro l n u a _ K _ _ ι π r R one ou nd ha c ra att L fi pl
  obtain ⟨B, hB⟩ := hU l n K ι π r R one c ra att L
  refine hD l n u K ι R B one L.rep L.pol fun Q hQ => ?_
  obtain ⟨fd, le, L', sp, π', c', ra', a', -, -⟩ := hB Q hQ
  have fi' := DworkFamily.F.QuadraticStepLemmas.finI_of_le le fi
  have pl' := fun P hP m => And.intro (DworkFamily.F.QuadraticStepLemmas.pcr_of_local_le_gal (L1 := Q.k) inferInstance (sp P hP m) (pl P hP m).1)
    (DworkFamily.GaloisDataAscent.deRham_of_loc_eq (L1 := Q.k) inferInstance (DworkFamily.GaloisDataAscent.loc_eq le (sp P hP m)) (pl P hP m).2)
  have key : ∃ π₁ : Cusp Q.k (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ IsAttachedHalfExponent π₁ ι (hf n) R := by
    by_cases l2 : l = 2
    · have on : Odd n := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        exact fun d => nd (l2 ▸ d.mul_right u)
      have e : hf n = 2 * PolarisedDeformation.hf n := by
        obtain ⟨m, rfl⟩ := on
        simp only [hf, PolarisedDeformation.hf]
        omega
      have ea : a = PolarisedDeformation.hf n - u * PolarisedDeformation.hf n := by
        have : ((n : ℤ) - 1) = 2 * PolarisedDeformation.hf n := by rw [← e]; simp only [hf]; omega
        rw [this] at ha
        linarith
      obtain ⟨π₁, x, y, z⟩ := hO l n u Q.k ι π' r R on one ou nd fd c' ra'
        (((hAt l n Q.k ι π' _ r).1 _ e).1 a') L' fi' fun P hP m => ⟨(pl' P hP m).1, by
          have := (pl' P hP m).2
          rw [ea] at this
          exact this⟩
      exact ⟨π₁, x, y, ((hAt l n Q.k ι π₁ _ R).1 _ e).2 z⟩
    · exact hE l n u a Q.k ι π' r R l2 one ou nd ha fd c' ra' a' L' fi' pl'
  obtain ⟨π₁, x, y, z⟩ := key
  exact ⟨π₁, (irreducible_of_lf L').1, x, regularAlgebraic_of_arithmeticProgression π₁ ou.pos ha y, y, z⟩

theorem automorphyLiftingSplitCM_of (hE : LiftB) (hU : T.UpF) (hD : T.BiquadraticDescent) : AutomorphyLiftingSplitCM := by
  intro n
  obtain ⟨C, hC⟩ := hE n
  refine ⟨C, fun l _ K _ _ ι π r R one lg w s att L bx => ?_⟩
  obtain ⟨B, hB⟩ := hU l n K ι π r R one w.1 ⟨0, w.2⟩ att L
  obtain ⟨π₀, x, y, z⟩ := hD l n 1 K ι R B one L.rep L.pol fun Q hQ => by
    obtain ⟨fd, le, L', sp, π', c', -, a', w', s'⟩ := hB Q hQ
    obtain ⟨π₁, w₁, a₁⟩ := hC l Q.k ι π' r R one fd
      ⟨lg.1, fun P hP hl g hg => sp P hP hl ⟨hg, lg.2 P hP hl hg⟩⟩ ⟨c', w' w.2⟩
      (fun P hP m => s' P hP m (s P hP m)) a' L' fun P hP m => LiftBaseChangeFields.box_up le (sp P hP m) (bx P hP m)
    exact ⟨π₁, (irreducible_of_lf L').1, w₁.1, ⟨0, w₁.2⟩, (kb.weight_zero_iff_arith_progression_one π₁).1 w₁.2, a₁⟩
  exact ⟨π₀, ⟨x, (kb.weight_zero_iff_arith_progression_one π₀).2 y⟩, z⟩
end AutomorphyLifting.E
end
end
