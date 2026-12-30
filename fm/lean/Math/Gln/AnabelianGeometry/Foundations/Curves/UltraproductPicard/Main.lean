import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Statement
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.AbelianGroups
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.PrincipalLift
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Representatives

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroUltraproduct

open B UltralimitFunctionField LimitDivisorLift LiftedDivisorDegree PicZeroUltraproduct₂

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S}

theorem Phi_ker (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i))
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (h4 : A4 S pl)
    (hfd : ∀ i (f : L i) (r : ℕ) (Q : Fin r → HPlace (k i) (L i)) (n : Fin r → ℤ), f ≠ 0 →
      IsDivOf (k i) (L i) f (∑ j, Finsupp.single (Q j) (n j)) → (functionDegree₂ (k i) (L i) f : ℤ) ≤ ∑ j, |n j|) :
    (Phi hs hm).ker = (Prin (UP U k) S).addSubgroupOf (DegreeZeroDivisors (UP U k) S) := by
  ext D
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Phi_apply, ← QuotientAddGroup.mk_zero,
    AbelianGroupUltraproduct.mk_eq_iff]
  have e : ∀ i, ((QuotientAddGroup.mk ⟨liftDivisor hs D.1 i, hm i D.1 D.2⟩ : PicardZeroFamily k L i) =
      (0 : ∀ i, PicardZeroFamily k L i) i ↔ liftDivisor hs D.1 i ∈ Prin (k i) (L i)) := by
    intro i
    rw [Pi.zero_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  rw [Filter.eventually_congr (Filter.Eventually.of_forall e)]
  exact ⟨mem_prin_of_lift hs hS h4 hfd, eventually_liftD_mem_prin hs h4⟩

theorem Phi_surj {g : ℤ} (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i))
    (h3 : A3 S pl) (hgen : ∀ i, IsGenus (k i) (L i) g)
    (hdegL : ∀ i (V : HPlace (k i) (L i)), V.deg = 1) (hdegS : ∀ W : HPlace (UP U k) S, W.deg = 1)
    (hunif : ∀ i (V : HPlace (k i) (L i)), ∃ t, IsUnif V t)
    (hdiv : ∀ i (f : L i), f ≠ 0 → ∃ D, IsDivOf (k i) (L i) f D)
    (hprin : ∀ i, Prin (k i) (L i) ≤ DegreeZeroDivisors (k i) (L i)) (hne : ∀ i, Nonempty (HPlace (k i) (L i))) :
    Function.Surjective (Phi hs hm) := by
  classical
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let P0 : ∀ i, HPlace (k i) (L i) := fun i => Classical.choice (hne i)
  have hr := fun i => repr g (hgen i) (hdegL i) (hunif i) (hdiv i) (hprin i) (P0 i) (x i)
  choose Q hQm hQe using hr
  let P' : Fin (g.toNat + 1) → ∀ i, HPlace (k i) (L i) := Fin.cons P0 (fun j i => Q i j)
  let n' : Fin (g.toNat + 1) → ℤ := Fin.cons (-(g.toNat : ℤ)) (fun _ => 1)
  have hX : ∀ i, divAt P' n' i =
      Finsupp.single (P0 i) (-(g.toNat : ℤ)) + ∑ j, Finsupp.single (Q i j) (1 : ℤ) := by
    intro i
    simp only [divAt, Fin.sum_univ_succ, P', n', Fin.cons_zero, Fin.cons_succ]
  have hag := eventually_liftDivisor_divLim_eq_divAt hs h3 P' n'
  have hmem : divLim pl P' n' ∈ DegreeZeroDivisors (UP U k) S := by
    obtain ⟨i, hi⟩ := hag.exists
    apply AddMonoidHom.mem_ker.2
    show HDiv.deg _ = 0
    rw [← deg_liftDivisor hs hdegL hdegS _ i, hi, hX i]
    exact AddMonoidHom.mem_ker.1 (hQm i)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [Phi_apply, AbelianGroupUltraproduct.mk_eq_iff]
  filter_upwards [hag] with i hi
  rw [← hQe i]
  congr 1
  apply Subtype.ext
  show liftDivisor hs (divLim pl P' n') i = _
  rw [hi, hX i]

theorem picZero_ultraproduct_of_riemannRoch (g : ℤ) (hRR : HasRiemannRochFacts g) (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S) (h4 : A4 S pl) : U5 g S pl := by
  intro hstd hS h3 N _
  have R := fun i => hRR (k i) (L i) (hstd i).1 (hstd i).2.1 (hstd i).2.2
  have hs := h3.2.1
  have hdegL : ∀ i (V : HPlace (k i) (L i)), V.deg = 1 := fun i => (R i).1
  have hdegS := deg_limit_place_eq_one hdegL h3
  have hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i) := by
    intro i D hD
    apply AddMonoidHom.mem_ker.2
    show HDiv.deg _ = 0
    rw [deg_liftDivisor hs hdegL hdegS]
    exact AddMonoidHom.mem_ker.1 hD
  have hker := Phi_ker hs hm hS h4 (fun i => (R i).2.2.2.2.2)
  have hsurj := Phi_surj hs hm h3 (fun i => (hstd i).2.2) hdegL hdegS (fun i => (R i).2.2.1)
    (fun i => (R i).2.2.2.1) (fun i => (R i).2.2.2.2.1) (fun i => (R i).2.1)
  let e : PicardZero (UP U k) S ≃+ AbelianGroupUltraproduct.AddGroupUltraproduct U (PicardZeroFamily k L) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)
  refine ⟨Iff.trans ?_ (AbelianGroupUltraproduct.div_iff (U := U) (G := PicardZeroFamily k L) N), fun c hc => ?_⟩
  · constructor
    · intro h z
      obtain ⟨y, hy⟩ := h (e.symm z)
      exact ⟨e y, by rw [← map_nsmul, hy, AddEquiv.apply_symm_apply]⟩
    · intro h x
      obtain ⟨w, hw⟩ := h (e x)
      exact ⟨e.symm w, by rw [← map_nsmul, hw, AddEquiv.symm_apply_apply]⟩
  · have h1 : Nat.card (Pic0Tors (UP U k) S N) =
        Nat.card {z : AbelianGroupUltraproduct.AddGroupUltraproduct U (PicardZeroFamily k L) // N • z = 0} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
        show N • a = 0 ↔ N • e a = 0
        rw [← map_nsmul, AddEquiv.map_eq_zero_iff])
    rw [h1]
    apply AbelianGroupUltraproduct.card_eq
    filter_upwards [hc] with i hi
    rw [← hi]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

end PicZeroUltraproduct
end G
end PadicSections
