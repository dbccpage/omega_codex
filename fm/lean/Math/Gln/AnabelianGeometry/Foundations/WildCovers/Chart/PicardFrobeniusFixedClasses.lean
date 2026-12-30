import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.FrobeniusFixedClassesStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Finiteness
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Lines
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FixedPlacesFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.AutomorphismPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedVectorsSpan
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FrobeniusOnDivisors

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.V PadicSections.O

theorem S5PfPicFin_place {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (Φ : ConstantPreservingAut₃ k F) {S : Set F} (hS : IntermediateField.adjoin k S = ⊤)
    (hSfix : ∀ x ∈ S, Φ.σ x = x) :
    ∃ n : ℕ, 0 < n ∧ ∃ P0 : HPlace k F, HPlace.push (ConstantPreservingAutPowers.pow Φ n) P0 = P0 := by
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ := CBaseT_base k F hF
  obtain ⟨x, hxS, hxk⟩ : ∃ x ∈ S, x ∉ Set.range (algebraMap k F) := by
    by_contra h
    push Not at h
    have h1 : IntermediateField.adjoin k S = ⊥ := by
      rw [IntermediateField.adjoin_eq_bot_iff]
      intro x hx
      exact IntermediateField.mem_bot.2 (h x hx)
    obtain ⟨-, ⟨t, ht, -⟩, -⟩ := hF
    have h2 : t ∈ (⊥ : IntermediateField k F) := by
      rw [← h1, hS]; exact IntermediateField.mem_top
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 h2
    exact ht (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := fun h => hxk ⟨0, by rw [h, map_zero]⟩
  obtain ⟨D, hD⟩ := hDiv x hx0
  have hDne : D ≠ 0 := by
    rintro rfl
    have h1 : IsDivOf k F (1 : F) 0 := fun V t _ => by simp
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_isDivOf hL0 one_ne_zero h1 hD
    exact hxk ⟨c, by rw [hc, mul_one]⟩
  have hpush : HDiv.push Φ D = D := by
    have := PadicSections.H.isDivOf_push₂ Φ hD
    rw [hSfix x hxS] at this
    exact PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU this hD
  obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.2 hDne
  have hmaps : ∀ W ∈ D.support, HPlace.push Φ W ∈ D.support := by
    intro W hW
    rw [Finsupp.mem_support_iff] at hW ⊢
    rw [← hpush, HDiv.push_apply]; exact hW
  have hmem : ∀ j : ℕ, (HPlace.push Φ)^[j] V ∈ (D.support : Set (HPlace k F)) := by
    intro j
    rw [Finset.mem_coe]
    induction j with
    | zero => exact hV
    | succ j ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem D.support.finite_toSet
  refine ⟨b - a, by omega, V, ?_⟩
  rw [place_push_autPow]
  apply (HPlace.push_injective Φ).iterate a
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
  exact heq.symm

theorem exists_rational_effective_divisor_sub_mem_prin {q : ℕ} {k F : Type} [Field k] [IsAlgClosed k] [CharP k q] [Field F]
    [Algebra k F] (hq : q.Prime) (hF : IsFunField k F) (m : FrobeniusModel q k F) (D : HDiv k F)
    (hD : HDiv.push m.pi D - D ∈ Prin k F) (hL : LSp D ≠ ⊥) :
    ∃ E : HDiv k F, m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F := by
  obtain ⟨⟨g, hg⟩, hU, hDiv, -, -, -, -⟩ := CBaseT_base k F hF
  obtain ⟨u, hu0, hu⟩ := hD
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  obtain ⟨n, b, hb⟩ := langSemilinearFixedSpan_holds q k hq (LSp D) m.s m.s_pos (TwistedFrobeniusMap m D u hu)
    (twistedFrobeniusMap_bij m hu hu0) (twistedFrobeniusMap_smul m hu)
  have hn : 0 < n := by
    have e := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at e
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.1 (e.trans h0)) hL
    · exact h0
  have hw : TwistedFrobeniusMap m D u hu (b ⟨0, hn⟩) = b ⟨0, hn⟩ := hb _
  have hw0 : ((b ⟨0, hn⟩ : LSp D) : F) ≠ 0 := fun h => b.ne_zero ⟨0, hn⟩ (Subtype.ext h)
  obtain ⟨E, hE⟩ := hDiv _ hw0
  have hfix : HDiv.push m.pi D - D + HDiv.push m.pi E = E :=
    PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (by have := twistedFrobeniusMap_div m hu hE; rwa [hw] at this) hE
  refine ⟨D + E, ?_, fun V => ?_, ?_⟩
  · show HDiv.push m.pi (D + E) = D + E
    rw [map_add]
    calc HDiv.push m.pi D + HDiv.push m.pi E
        = (HDiv.push m.pi D - D + HDiv.push m.pi E) + D := by abel
      _ = D + E := by rw [hfix]; abel
  · rw [Finsupp.add_apply]
    exact add_nonneg_of_isDivOf_of_inL hU hE (mem_lSp_iff_inL.1 (b ⟨0, hn⟩).2) V
  · rw [add_sub_cancel_left]; exact ⟨_, hw0, hE⟩

theorem frobeniusModel_rationalClasses_finite {q : ℕ} {k F : Type} [Field k] [IsAlgClosed k] [CharP k q] [Field F]
    [Algebra k F] (hq : q.Prime) (hff : IsFunField k F) (m : FrobeniusModel q k F) : m.G.Finite := by
  obtain ⟨⟨g0, hg⟩, -⟩ := CBaseT_base k F hff
  set g : ℤ := (g0 : ℤ) with hgdef
  have hdeg := CPDeg1_main k F hff
  have hdp : PrincipalDivisorDegreeZero₄.{0} := principalDegreeZeroOfBaseFacts_holds CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hP0 : HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = 1 := by
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp)]
    simp [hdeg]
  have hT := finite_fixed_effective_divisors_of_deg m.pi hdeg (fun i hi => finite_places_fixed_by_frobenius CBaseT_base hq hff (m.pow i hi)) g
  let D' : PicardZero k F → HDiv k F := fun x => (Quotient.out x).1 + g • Finsupp.single m.P0 1
  have hD'deg : ∀ x, HDiv.deg (D' x) = g := by
    intro x
    have h0 : HDiv.deg (Quotient.out x).1 = 0 := (Quotient.out x).2
    change degHom k F ((Quotient.out x).1 + g • Finsupp.single m.P0 1) = g
    rw [map_add, map_zsmul]
    change HDiv.deg (Quotient.out x).1 + g • HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = g
    rw [h0, hP0]
    simp
  have hpushP0 : HDiv.push m.pi (Finsupp.single m.P0 (1 : ℤ)) = Finsupp.single m.P0 1 := by
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      m.P0_rat]
  let S : PicardZero k F → Set (HDiv k F) := fun x =>
    {E | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D' x ∈ Prin k F}
  have hne : ∀ x ∈ m.G, ∃ E, E ∈ S x := by
    intro x hx
    have hpush : HDiv.push m.pi (D' x) - D' x ∈ Prin k F := by
      have := push_out_sub_out_mem_prin_of_mem_fixed m x hx
      change HDiv.push m.pi ((Quotient.out x).1 + g • Finsupp.single m.P0 1) -
        ((Quotient.out x).1 + g • Finsupp.single m.P0 1) ∈ Prin k F
      rw [map_add, map_zsmul, hpushP0, add_sub_add_right_eq_sub]
      exact this
    have hLne : LSp (D' x) ≠ ⊥ := by
      intro h
      have h1 := (hg.1 (D' x)).2
      rw [h, finrank_bot, hD'deg x] at h1
      simp at h1
    exact exists_rational_effective_divisor_sub_mem_prin hq hff m (D' x) hpush hLne
  let Eof : PicardZero k F → HDiv k F := fun x => Classical.epsilon fun E => E ∈ S x
  have hEof : ∀ x ∈ m.G, Eof x ∈ S x := fun x hx => Classical.epsilon_spec (hne x hx)
  refine Set.Finite.of_finite_image (f := Eof) (hT.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hEof x hx
    refine ⟨h1, h2, ?_⟩
    have h4 := hdp k F hff _ h3
    change degHom k F (Eof x - D' x) = 0 at h4
    rw [map_sub] at h4
    change HDiv.deg (Eof x) - HDiv.deg (D' x) = 0 at h4
    rw [hD'deg x] at h4
    omega
  · intro x hx y hy hxy
    have h1 := (hEof x hx).2.2
    have h2 := (hEof y hy).2.2
    rw [hxy] at h1
    rw [← QuotientAddGroup.out_eq' x, ← QuotientAddGroup.out_eq' y, pic0_mk_eq_mk_iff_sub_mem_prin₂]
    have e : (Quotient.out y).1 - (Quotient.out x).1 = (Eof y - D' x) - (Eof y - D' y) := by
      simp only [D']
      abel
    rw [e]
    exact sub_mem h1 h2

theorem frobenius_fixed_picZero_finite : FrobeniusFixedPicZeroFinite := by
  intro q _ k F _ _ _ _ _ hF Φ fr hfr hk S hS hSfix
  have hq : q.Prime := Fact.out
  obtain ⟨n, hn, P0, hP0⟩ := S5PfPicFin_place hF Φ hS hSfix
  let m : FrobeniusModel q k F :=
    { s := fr * n
      s_pos := Nat.mul_pos (by omega) hn
      pi := ConstantPreservingAutPowers.pow Φ n
      const := pow_apply_algebraMap_eq_frobenius Φ hk n
      gen := by
        rw [eq_top_iff, ← hS]
        exact IntermediateField.adjoin.mono _ _ _ fun x hx => ConstantPreservingAutPowers.pow_fix Φ x (hSfix x hx) n
      P0 := P0
      P0_rat := hP0 }
  refine (frobeniusModel_rationalClasses_finite hq hF m).subset fun x hx => ?_
  show PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow Φ n) x = x
  rw [pic0_push_autPow]
  exact Function.iterate_fixed hx n

end Y
end PadicSections

end
