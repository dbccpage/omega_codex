import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.EffectiveDivisorsFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

theorem push_out_sub_out_mem_prin_of_mem_fixed {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (m : FrobeniusModel q k F) (x : PicardZero k F) (hx : x ∈ m.G) :
    HDiv.push m.pi (Quotient.out x).1 - (Quotient.out x).1 ∈ Prin k F := by
  have h1 : (QuotientAddGroup.mk (Quotient.out x) : PicardZero k F) = x := QuotientAddGroup.out_eq' x
  have h2 : m.piP (QuotientAddGroup.mk (Quotient.out x)) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds m.pi (Quotient.out x)) := rfl
  have hx' : m.piP x = x := hx
  rw [← h1, h2, pic0_mk_eq_mk_iff_sub_mem_prin₂] at hx'
  have h3 := (Prin k F).neg_mem hx'
  rw [neg_sub] at h3
  exact h3

theorem frobeniusFixedClassesFinite_of_fixedPlaces (q : ℕ) (hL : FixedLinesCountCastEqOne.{u} q) (hF : FrobeniusFixedPlacesFinite₃.{u} q)
    (hd1 : PlacesHaveDegreeOne.{u}) (hdp : PrincipalDivisorDegreeZero₄.{u}) : FrobeniusFixedClassesFinite.{u} q := by
  intro k F _ _ _ _ _ hq hfin hff g hg m
  have hdeg := hd1 k F hff
  have hP0 : HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = 1 := by
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp)]
    simp [hdeg]
  have hT := finite_fixed_effective_divisors_of_deg m.pi hdeg (fun i hi => hF k F hq hfin hff m i hi) g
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
    obtain ⟨-, hc⟩ := hL k F hq hfin hff g hg m (D' x) hpush hLne
    have hc0 : Nat.card {E : HDiv k F // m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D' x ∈ Prin k F} ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hc
      exact zero_ne_one hc
    obtain ⟨⟨E, hE⟩⟩ := (Nat.card_ne_zero.1 hc0).1
    exact ⟨E, hE⟩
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

end

end O
end PadicSections
