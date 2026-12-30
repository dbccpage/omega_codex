import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.UniformBounds.LatticeTheorem

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem Module Matrix CategoryTheory MonObj
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Rest : Prop where
  lat : LatticeUniformBounds
  num : NumericalBounds₂
  cnt : SmallSubspaceCount
  bas : PeriodBasisChange₂
  fld : CompositumDegreeBound
  frm : TorsionFrameExistence
  pol : InvariantPolarizationExistence
  nor : NormalityOfFrameSystems
  auxiliary_property_holds : HomOverGroundFieldDual
  up : GeometricPointsBaseChange
  homOverClosureDual_holds₂ : HomOverClosureDual
  marking₂ : MarkingOfAbelianVariety
  res : GaloisRestrictionExistence
  per : PeriodLatticeExistence
  tend : TorsionEndomorphismTransfer
  tnear : TorsionPointsInKernel
  tateTorsionTransfer₂ : TateTorsionTransfer
  tsub : TorsionSubgroupTransfer
  torsionCMTransfer₂ : TorsionCMTransfer
  torsionFixedPointOfPrimeGroup₂ : TorsionFixedPointOfPrimeGroup

theorem tors_up {K : Ground} {A : AbelianVariety K} {g} (Φ : Fr A g) (u) : Tors (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.tors n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.tors n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace Rest
variable (o : Rest) {g d R : ℕ} (s : IsScaleUpToGenus (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem pack {K : Ground} [NumberField K] (A B : AbelianVariety K) (e : Algebraic →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.dimension ≤ g) (b : B.dimension ≤ g) {Φ : Fr A A.dimension} {Φ' : Fr B B.dimension} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : Fld) (r : FixingAutomorphisms k →* Gal K) (c : _), Res e r ∧ IsBar c ∧ Pack Φ.L Φ'.L r c (pw 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.marking₂ K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.marking₂ K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, dk, c, hc⟩ := o.fld k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.pol K
  refine ⟨k, r, c, hr, hc, (o.lat _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.nor K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.nor K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.nor K A B e _ _ Φ Φ' p p') (o.nor K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (dk.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem sizes (h : pw 99 R d ≤ bound g d) : pw 61 R d ≤ bound g d ∧ pw 1 R (pw 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end Rest

theorem fin_of {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem coleman_of (o : Rest) : ColemanConjecture := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sizes s (h d d₀)
  have q := Rest.le s
  obtain ⟨S, c, m⟩ := fin_of (S := {O | Order (pw 61 R d) O ∧ Sat O.toAddSubgroup})
    (o.cnt (Fin g ⊕ Fin g) R (pw 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.per K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.frm K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.pack s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.tend _ _ _ _ _ _ v O (tors_up Φ u) (o.homOverClosureDual_holds₂ K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.tend _ _ _ A.toGrp _ _ v' O' Φ.tors (o.auxiliary_property_holds K A A e _ _ Φ Φ p p) b₃⟩

theorem mumfordTate_of (o : Rest) : MumfordTate := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sizes s (h d d₀)
  have q := Rest.le s
  obtain ⟨S, c, m⟩ := fin_of (o.cnt (Fin g ⊕ Fin g) R (pw 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => Datum.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.per K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.frm K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.pack s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.hdg
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem galois_of (o : Rest) : Galois := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sizes s (h d (finrank_pos.trans_le l))
  have q := Rest.le s
  obtain ⟨e, -⟩ := (o.per K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.frm K A A e
  obtain ⟨Φ', p'⟩ := o.frm K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.pack s A B e l a b p p'
  have w : pw 61 R d ^ card (ThetaBound.Rank A.dimension) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.auxiliary_property_holds K A B e _ _ Φ Φ' p p'
  have D₀ := o.auxiliary_property_holds K A A e _ _ Φ Φ p p
  have T := o.torsionCMTransfer₂ K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.tnear _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.tors Φ'.tors D w (P.iso ⊤),
    o.tnear _ _ _ _ _ _ _ _ _ _ _ (tors_up Φ u) (tors_up Φ' u') (o.homOverClosureDual_holds₂ K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.tateTorsionTransfer₂ K A B _ _ Φ Φ' _).1 D P'.tat, o.tsub K A A _ Φ _ D₀ P'.sub P'.hasPrimeProjectors₂, (o.tateTorsionTransfer₂ K A B _ _ Φ Φ' _).2 D₀ P'.img,
    T, o.torsionFixedPointOfPrimeGroup₂ K A A Φ _ T⟩

end AbelianUniformBounds
