import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Value
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.HeckeSeries.Unfolding
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.IdentityPrinciple.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.OverconvergentFarValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Positive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev frob)
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one)

section
variable {W : Type} [CommRing W] [IsCNL W] [Ints p W] {x : OneSidedWeightCharacter k 𝔨 S W} {y z : 𝕆 x.O} {P Q : ℕ → Chars S.LevelClassGroup ℂ_[p] → ℂ_[p] → Prop}
open ArtinAllFields.EF.Op.EulerCycleRatio.OverconvergentRing (isOver_iff at_ops at_C)

theorem OneSidedWeightCharacter.Has.mono (h : x.Has y P) (i : ∀ n ζ χ, x.IsAt n ζ χ → ∀ v, P n χ v → Q n χ v) : x.Has y Q := ⟨h.1, h.2.mono fun n h ζ χ a => i n ζ χ a _ (h ζ χ a)⟩

theorem OneSidedWeightCharacter.Has.ops (h : x.Has y P) (h' : x.Has z Q) :
    (x.Has (y + z) fun n χ v => ∃ a b, P n χ a ∧ Q n χ b ∧ v = a + b) ∧ x.Has (y * z) fun n χ v => ∃ a b, P n χ a ∧ Q n χ b ∧ v = a * b := by
  obtain ⟨y, rfl⟩ := isOver_iff.1 h.1
  obtain ⟨z, rfl⟩ := isOver_iff.1 h'.1
  have e := (h.2.and h'.2).and (EF.Op.EulerCycleRatio.eventually_far.1 (at_ops p y z))
  exact ⟨⟨(y + z).isOver, e.mono fun n h ζ χ a => ⟨_, _, h.1.1 ζ χ a, h.1.2 ζ χ a, (h.2 ζ a.root).1⟩⟩,
    (y * z).isOver, e.mono fun n h ζ χ a => ⟨_, _, h.1.1 ζ χ a, h.1.2 ζ χ a, (h.2 ζ a.root).2⟩⟩

theorem measureRingMap_algebraMap {O : Type} [CommRing O] [IsCNL O] (i : W →+* O) [IsLocalHom i] (c : W) : measureRingMap i (algebraMap W (𝔸 W S.LevelClassGroup) c) = algebraMap (𝕆 O) _ (algebraMap O _ (i c)) :=
  (Iwasawa.mapCoeff_algebraMap (𝕆.map i) (algebraMap W _ c)).trans (congrArg _ (BoundaryRing₂.mapAlg i c))

variable (x) in
theorem OneSidedWeightCharacter.has_const (c : W) : x.Has (x.ev (algebraMap W _ c)) fun _ _ v => v = Ints.e c := by
  rw [show x.ev (algebraMap W _ c) = (EF.Op.EulerCycleRatio.OverconvergentRing.C (x.i c)).out by rw [OneSidedWeightCharacter.ev, RingHom.comp_apply, measureRingMap_algebraMap, evAt, Pt.ofChr_algebraMap]; rfl]
  exact ⟨EF.Op.EulerCycleRatio.OverconvergentRing.isOver _, (EF.Op.EulerCycleRatio.eventually_far.1 (at_C p (O := x.O))).mono fun n h ζ χ a => (h ζ a.root _).trans (x.e_i c)⟩

theorem OneSidedWeightCharacter.has_sum {I : Type} {y : I → 𝕆 x.O} {U : ℕ → Chars S.LevelClassGroup ℂ_[p] → ℂ_[p]} {f : I → ℕ → Chars S.LevelClassGroup ℂ_[p] → ℂ_[p]}
    (h : ∀ i, x.Has (y i) fun n χ v => U n χ * v = f i n χ) (s : Finset I) : x.Has (∑ i ∈ s, y i) fun n χ v => U n χ * v = ∑ i ∈ s, f i n χ := by
  induction s using Finset.cons_induction with
  | empty => have := x.has_const 0; rw [map_zero, map_zero] at this; exact this.mono (by simp)
  | cons i s _ ih => simp only [Finset.sum_cons]; exact ((h i).ops ih).1.mono fun _ _ _ _ _ ⟨_, _, a, b, e⟩ => by rw [e, mul_add, a, b]

def OneSidedWeightCharacter.res (A : Ext p W) (x : OneSidedWeightCharacter k 𝔨 S A.O) : OneSidedWeightCharacter k 𝔨 S W :=
  ⟨⟨x.toRng, x.i.comp A.i, fun w => (x.e_i _).trans (A.e_i w)⟩, x.big, x.even, x.ψ, x.small, x.wt⟩

theorem OneSidedWeightCharacter.Has.up {A : Ext p W} {x : OneSidedWeightCharacter k 𝔨 S A.O} {θ} (h : (x.res A).Has ((x.res A).ev θ) P) : x.Has (x.ev (measureRingMap A.i θ)) P := by
  have : measureRingMap x.i (measureRingMap A.i θ) = measureRingMap (x.i.comp A.i) θ := BoundaryRing₂.eq_of_forall_cf_eq fun _ _ _ => by simp only [BoundaryRing₂.cf_amap_eq_map_cf, RingHom.comp_apply]
  rw [OneSidedWeightCharacter.ev, RingHom.comp_apply, this]
  exact ⟨h.1, h.2.mono fun n h ζ χ a => h ζ χ ⟨a.1, a.2⟩⟩
end

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W] (md : Mod 𝔬.X S) {u G : 𝔸 W S.LevelClassGroup} {z : (Af 𝔫.fld)ˣ}
  (hu : ∀ k (x : OneSidedWeightCharacter k 𝔨 S W) T, IsCocycleOnClassicalVectors k 𝔬 S T → ∀ a, ArtinAllFields.Cx.part (lv 𝔫 S) a = 1 → x.Has (x.ev u * piece 𝔬 x a) fun n χ y =>
    scal 𝔬 V n χ * y = cube 𝔬 fun r => T r (test (fun g => (χ g).1) (a * z ^ n)))
  (hG : ∀ k (x : OneSidedWeightCharacter k 𝔨 S W), x.Has (x.ev G) fun _ χ y =>
    ∀ (I : Type) [Fintype I] (a : I → (Af 𝔫.fld)ˣ) (s : I → ℂ_[p]), IsReps a → (∀ i, IsSer 𝔬 (test (fun g => (χ g).1) (a i)) (s i)) → IsPartialLValueAtZero B χ (y * ∑ i, s i))
include md hu hG

theorem theta_values (big : 20 ≤ k) : ∃ c : Wˣ, ∀ x : OneSidedWeightCharacter k 𝔨 S W, x.Has (x.ev (NumberField.Units.torsionOrder 𝔫.fld * (algebraMap W _ c.1 * (G * u * 𝔬.one W S))))
    fun n χ y => ∃ l, IsPartialLValueAtZero B χ l ∧ scal 𝔬 V n χ * y = NumberField.Units.torsionOrder 𝔫.fld * (gam k 𝔬 * l) := by
  obtain ⟨I, _, a, c, reps, one, e⟩ := one_cube (k := k) 𝔬 W md
  obtain ⟨T, d, hT, H⟩ := exists_unfold 𝔬 W md big
  refine ⟨d * c, fun x => ?_⟩
  have h := (((x.has_const d.1).ops (hG k x)).2.ops (OneSidedWeightCharacter.has_sum (fun i => hu k x T hT _ (one i)) .univ)).2
  rw [← Finset.mul_sum, ← e] at h
  refine ((congrArg (x.Has · _) (by simp only [Units.val_mul, map_mul, map_natCast]; ring)).mp h).mono ?_
  rintro n ζ χ at_ _ ⟨_, y, ⟨_, g, rfl, l, rfl⟩, ey, rfl⟩
  choose s hs es using H x n ζ χ at_
  refine ⟨_, l I (fun i => a i * z ^ n) _ (fun w => by simpa only [div_mul_eq_mul_div, div_div, mul_comm (z ^ n)] using reps (w / z ^ n)) fun _ => hs _, ?_⟩
  have := congrArg (Ints.e (p := p) d.1 * ·) ey
  simp only [Finset.mul_sum, es] at this
  rw [← Finset.mul_sum] at this
  linear_combination g * this

theorem formula (A : Ext p W) {b Ξ : 𝔸 A.O S.LevelClassGroup} (hb : ∀ k, ∃ (𝒞 : L.Fam.Coef p) (c : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ) (u : (𝕀 A.O S.LevelClassGroup)ˣ),
    ∀ x : OneSidedWeightCharacter k 𝔨 S A.O, x.Has (x.ev (inc _ _ u.1 * b * Ξ)) fun n χ y => scal 𝔬 V n χ ≠ 0 ∧
      ∀ l, IsPartialLValueAtZero B χ l → algebraMap _ (Ultra ℂ_[p]) (gam k 𝔬 * l) = 𝒞.isPoint_ultralimitRing.evHom χ c.1 * algebraMap _ _ (scal 𝔬 V n χ * y)) :
    ∃ v, IsUnit v ∧ measureRingMap A.i (G * u * 𝔬.one W S) = inc _ _ v * b * Ξ := by
  obtain ⟨k, big, id⟩ := exists_ident 𝔬 md A.toRng
  obtain ⟨d, th⟩ := theta_values 𝔬 V md hu hG big
  obtain ⟨𝒞, c, v, xi⟩ := hb k
  have w0 := NumberField.Units.torsionOrder_ne_zero 𝔫.fld
  generalize NumberField.Units.torsionOrder 𝔫.fld = w, G * u * 𝔬.one W S = θ at th w0 ⊢
  obtain ⟨t, un, e⟩ := id 𝒞 c (measureRingMap A.i (w * (algebraMap W _ d.1 * θ))) (algebraMap A.O _ w * (inc _ _ v.1 * b * Ξ)) fun x => by
    have l := (th (x.res A)).up
    have r := ((x.has_const w).ops (xi x)).2
    rw [← map_mul x.ev] at r
    refine ⟨l.1, r.1, (l.2.and r.2).mono fun n h ζ χ a => ?_⟩
    obtain ⟨l, hl, e₁⟩ := h.1 ζ χ a
    obtain ⟨_, y, rfl, ⟨ne, e₂⟩, e₃⟩ := h.2 ζ χ a
    refine mul_left_cancel₀ ((map_ne_zero (algebraMap _ (Ultra ℂ_[p]))).2 ne) ?_
    rw [e₃, ← RingHom.map_mul, e₁, RingHom.map_mul, e₂ l hl]
    simp only [map_mul, map_natCast]; ring
  rw [map_mul, map_natCast, map_natCast, mul_left_comm (inc _ _ t), ← nsmul_eq_mul, ← nsmul_eq_mul] at e
  have := Ints.isDomain p A.O; have := Ints.charZero p A.O
  replace e := BoundaryRing₂.eq_of_forall_cf_eq fun U q k => nsmul_right_injective w0 ((map_nsmul ..).symm.trans ((congrArg (BoundaryRing₂.cf U q k) e).trans (map_nsmul ..)))
  obtain ⟨s, es⟩ := ((d.isUnit.map A.i).map PowerSeries.C).map (algebraMap _ (𝕀 A.O S.LevelClassGroup))
  rw [map_mul, measureRingMap_algebraMap, ← show inc _ _ s.1 = algebraMap (𝕆 A.O) _ (algebraMap A.O _ (A.i d.1)) from es ▸ Iwasawa.mapCoeff_algebraMap ..] at e
  refine ⟨_, s⁻¹.isUnit.mul (un.mul v.isUnit), ?_⟩
  have one := congrArg (inc _ _) s.inv_mul
  simp only [map_mul, map_one] at one ⊢
  linear_combination inc _ _ s⁻¹.1 * e - measureRingMap A.i θ * one

end ArtinAllFields.EF.MC.RankOneMainConjecture
