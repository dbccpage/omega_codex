import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Frobenius.Semilinear
import Gln.AnabelianGeometry.PadicSection.Covers.Frobenius.Cohomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.ScaledDerivative

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (AA IsRiemannGenus)

namespace Frobenius
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] {C : Fn κ}

theorem exists_pow_eq {d : Derivation κ C.F C.F} {x a : C.F} (hx : d x = 1) (ha : d a = 0) :
    ∃ b, b ^ p = a := by
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := hs_holds p κ C d x hx
  obtain ⟨g, hg⟩ := riemann (k := κ) (F := C.F)
  lift g to ℕ using isGenus_nonneg hg
  obtain ⟨c, hc, -⟩ := operatorOnForms_of_connectionPower hs_holds scaledDerivative_holds p κ C d x hx g t K hg ht hK
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hlog : c x⁻¹ = x⁻¹ := (hc _).2.2.2.1.2 ⟨x, by rw [hx, one_div]⟩
  have hcomm : Function.Commute d (a * ·) := fun h => by simp [ha]
  refine ⟨c (a * x⁻¹) * x, ?_⟩
  rw [mul_pow, (hc _).1, show d^[p - 1] (a * x⁻¹) = a * d^[p - 1] x⁻¹ from hcomm.iterate_left _ _,
    ← mul_neg, ← (hc _).1, hlog, inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ hx0)]

variable [CharP C.F p]

theorem action_eq_of_frobeniusMap_eq_zero {d : Derivation κ C.F C.F} {x : C.F} (hx : d x = 1)
    {γ : C.F ≃ₐ[κ] C.F} (hγ : ∀ f, KaehlerDifferential.D κ C.F f ∈ SectionsAndComplements.FunctionField₂.regular κ C.F →
      KaehlerDifferential.D κ C.F (γ f) = KaehlerDifferential.D κ C.F f) (v : H1 C)
    (hv : frobeniusMap p v = 0) : action γ v = v := by
  obtain ⟨α, rfl⟩ := cls_surjective v
  obtain ⟨f, hf⟩ : ∃ f, ∀ P : Place κ C.F, α.1 P ^ p - f ∈ P.1 :=
    cls_eq_zero.1 ((frobeniusMap_cls p α).symm.trans hv)
  have hreg : KaehlerDifferential.D κ C.F f ∈ SectionsAndComplements.FunctionField₂.regular κ C.F := by
    simp only [SectionsAndComplements.FunctionField₂.regular, Submodule.mem_iInf]
    refine fun P hP => Submodule.subset_span ⟨-1, neg_mem (one_mem P), _, hf ⟨P, hP.mem, hP.ne⟩, ?_⟩
    rw [map_sub, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul C.F, CharP.cast_eq_zero, zero_smul,
      zero_sub, neg_smul_neg, one_smul]
  obtain ⟨b, hb⟩ := exists_pow_eq (p := p) (a := γ f - f) hx (by
    simpa [sub_eq_zero] using congrArg d.liftKaehlerDifferential (hγ f hreg))
  rw [action_cls]
  refine cls_eq_cls.2 ⟨b, fun P => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff,
    ← pow_le_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero, ← map_pow,
    ValuationSubring.valuation_le_one_iff]
  convert sub_mem (mem_comapPlace.1 (hf (comapPlace γ P))) (hf P) using 1
  rw [sub_pow_char, sub_pow_char, hb, mapRepartition_apply, map_sub, map_pow]
  ring

theorem pRankAtLeast_iff {n : ℕ} : PRankAtLeast p κ C.F n ↔
    ∃ w : Fin n → H1 C, (∀ i, frobeniusMap p (w i) = w i) ∧
      ∀ c : Fin n → ℕ, ∑ i, c i • w i = 0 → ∀ i, p ∣ c i := by
  have hfix (β : AA κ C.F) : frobeniusMap p (cls β) = cls β ↔
      ∃ a, ∀ P : Place κ C.F, a - (β.1 P ^ p - β.1 P) ∈ P.1 := by
    rw [frobeniusMap_cls, cls_eq_cls]
    exact exists_congr fun a => forall_congr' fun P => sub_mem_comm_iff
  have key (a : Fin n → C.F) (β : Fin n → AA κ C.F)
      (h : ∀ i (P : Place κ C.F), a i - ((β i).1 P ^ p - (β i).1 P) ∈ P.1) (c : Fin n → ℕ) :
      (∃ b, ∑ i, c i * a i = b ^ p - b) ↔ ∑ i, c i • cls (β i) = 0 := by
    simp only [← map_nsmul, ← map_sum]
    refine (wp_iff_mem_adelesOfDivisorSupField_zero fun P => ?_).trans (Submodule.Quotient.mk_eq_zero _).symm
    have hsum : (∑ i, c i • β i).1 P = ∑ i, c i * (β i).1 P := by simp
    convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (natCast_mem P.1 (c i)) (h i P) using 1
    simp only [hsum, ← frobenius_def, map_sum, map_mul, map_natCast, mul_sub, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨a, ha, hind⟩
    choose b hb using fun i (P : Place κ C.F) => ha i P.1 ⟨P.2.2, P.2.1⟩
    let β (i : Fin n) : AA κ C.F := ⟨b i, (finite_setOf_poles₃ (a i)).subset fun P hP h =>
      hP (mem_of_pow_sub_self_mem (p := p) _ (by simpa using sub_mem h (hb i P)))⟩
    exact ⟨fun i => cls (β i), fun i => (hfix _).2 ⟨a i, hb i⟩,
      fun c hc => hind c ((key a β hb c).2 hc)⟩
  · rintro ⟨w, hw, hind⟩
    obtain ⟨β, rfl⟩ := cls_surjective.comp_left w
    choose a ha using fun i => (hfix (β i)).1 (hw i)
    exact ⟨a, fun i P hP => ⟨_, ha i ⟨P, hP.mem, hP.ne⟩⟩, fun c hc => hind c ((key a β ha c).1 hc)⟩

theorem le_genus {n g : ℕ} (hg : IsRiemannGenus κ C.F g) (h : PRankAtLeast p κ C.F n) : n ≤ g := by
  obtain ⟨w, hw, hind⟩ := pRankAtLeast_iff.1 h
  have := finite_H1 (C := C)
  have hli : LinearIndependent κ w := Fintype.linearIndependent_iff.2 fun c hc => congrFun <|
    eq_zero_of_no_prime_field_relation (frobenius κ p) (fun _ => id) (Fintype.linearCombination κ w).ker
      (fun c hc => by
        simpa [Fintype.linearCombination_apply, hw] using congrArg (frobeniusMap p) (LinearMap.mem_ker.1 hc))
      (fun c hc => hind c (by simpa [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul] using hc))
      c hc
  simpa [finrank_H1 hg] using hli.fintype_card_le_finrank

theorem pRankAtLeast_four {Q : Type} [Group Q] {act : Q →* C.F ≃ₐ[κ] C.F} {g : ℕ} (hg : IsRiemannGenus κ C.F g)
    (h2 : 2 ≤ g) (hQ : (Nat.card Q).Prime) (hlt : p ^ 3 < Nat.card Q) (hfree : ActsFreely act)
    (hker : ∀ q (v : H1 C), frobeniusMap p v = 0 → action (act q) v = v) :
    PRankAtLeast p κ C.F 4 := by
  classical
  have hp : p.Prime := Fact.out
  have hpQ : p < Nat.card Q := (Nat.le_self_pow (by omega) p).trans_lt hlt
  have := Fact.mk hQ
  have := Nat.finite_of_card_ne_zero hQ.ne_zero
  have := Fintype.ofFinite Q
  have := finite_H1 (C := C)
  obtain ⟨q, v, hv, hq⟩ : ∃ q v, frobeniusMap p v = v ∧ action (act q) v ≠ v := by
    by_contra! h
    have hl : (Nat.card Q : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ p, Nat.prime_dvd_prime_iff_eq hp hQ]
      exact hpQ.ne
    have htriv (q : Q) : action (act q) = 1 := eq_one_of_fixed (frobeniusMap p) hl
      (by rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one])
      (frobeniusMap_action p _) (hker q) (h q)
    obtain ⟨P⟩ := exists_place (k := κ) (F := C.F)
    have hinj : Function.Injective fun q => comapPlace (act q) P := fun q r h =>
      mul_inv_eq_one.1 <| hfree _ P.1 ⟨P.2.2, P.2.1⟩ fun a => by
        rw [map_mul, AlgEquiv.mul_apply, ← mem_comapPlace, show comapPlace (act q) P = _ from h,
          mem_comapPlace, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
    have hcard := card_le_two hg h2 P (Finset.univ.image fun q => comapPlace (act q) P)
      (Finset.forall_mem_image.2 fun q _ => ⟨_, htriv q, rfl⟩)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
    have := hp.two_le
    omega
  let _ : MulAction Q (H1 C) := MulAction.compHom _ (action.comp act)
  have hstab := (MulAction.stabilizer Q v).eq_bot_or_eq_top_of_prime_card.resolve_right
    fun h => hq (h.ge (Subgroup.mem_top q))
  refine pRankAtLeast_iff.2 (exists_independent_fixed (frobeniusMap p) (u := fun q : Q => q • v)
    (fun q r h => inv_mul_eq_one.1 (hstab.le ?_)) (fun q => ?_) hlt)
  · rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact h.symm
  · exact (frobeniusMap_action p (act q) v).trans (congrArg _ hv)

end Frobenius
open Frobenius

theorem artinSchreierStep_of (hcoord : CoordinateStep) : ArtinSchreierStep := by
  intro p _ κ R _ _ _ _ _ a hR ha
  obtain ⟨_, _, _, -⟩ := hcoord κ R hR
  let C : Fn κ := { F := R }
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  have := finite_H1 (C := C)
  let α : AA κ C.F := ⟨fun P => a P.1, (ha.preimage (f := fun P : Place κ C.F => P.1)
    Subtype.val_injective.injOn).subset fun P hP => ⟨⟨P.2.2, P.2.1⟩, hP⟩⟩
  obtain ⟨w, hw⟩ := exists_apply_sub_eq (frobeniusMap p) (cls α)
  obtain ⟨β, rfl⟩ := cls_surjective w
  rw [frobeniusMap_cls, ← map_sub] at hw
  obtain ⟨f, hf⟩ := cls_eq_cls.1 hw.symm
  refine ⟨f, fun P hP => ⟨β.1 ⟨P, hP.mem, hP.ne⟩, ?_⟩⟩
  rw [sub_right_comm]
  exact hf ⟨P, hP.mem, hP.ne⟩

theorem hasseWittStep_of (hcoord : CoordinateStep) (hcan : CanonicalStep) : HasseWittStep := by
  intro p _ κ R _ _ _ _ _ n hR h
  obtain ⟨_, _, _, -⟩ := hcoord κ R hR
  let C : Fn κ := { F := R }
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  obtain ⟨g, hgenus, hg⟩ := (hcan p κ C).2.1
  exact (Nat.cast_le.2 (le_genus (p := p) hg h)).trans hgenus.ge

theorem ordinaryRankStep_of (hcoord : CoordinateStep) (hcan : CanonicalStep) : OrdinaryRankStep := by
  intro p l _ κ R _ _ _ _ _ act hR hl hlt hlg hfree hexact
  obtain ⟨_, _, _, d, x, hx⟩ := hcoord κ R hR
  let C : Fn κ := { F := R }
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  obtain ⟨g, hgenus, hg⟩ := (hcan p κ C).2.1
  have hcard : Nat.card (Multiplicative (ZMod l)) = l := Nat.card_zmod l
  exact pRankAtLeast_four (C := C) (act := act) hg
    (hl.two_le.trans (Nat.cast_lt.1 (hlg.trans_eq hgenus)).le) (by rwa [hcard]) (by rwa [hcard]) hfree
    fun q => action_eq_of_frobeniusMap_eq_zero (C := C) (d := d) hx (hexact q)

end MainClauses.AnabelianReciprocity.PadicSection.Covers
