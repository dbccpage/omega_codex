import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.Defs

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def GoodRed.RedAt (G : GoodRed E O F Fb) (V : HPlace E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∃ f : F, f ∈ G.A ∧ (∀ V' : HPlace E F, V' ≠ V → f ∈ V'.1) ∧ G.red f ∉ W.1
def GoodRed.DegreeOnePlaceReductionUnique (G : GoodRed E O F Fb) : Prop :=
  ∀ V : HPlace E F, V.deg = 1 →
    (∃ W : HPlace (IsLocalRing.ResidueField O) Fb, G.RedAt V W ∧ W.deg = 1) ∧
      ∀ W W' : HPlace (IsLocalRing.ResidueField O) Fb, G.RedAt V W → G.RedAt V W' → W = W'

def GoodRed.redPt2 (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F) (hV : V.deg = 1) :
    HPlace (IsLocalRing.ResidueField O) Fb :=
  (h V hV).1.choose

def GoodRed.redDiv2 (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) :
    HDiv E F →+ HDiv (IsLocalRing.ResidueField O) Fb :=
  Finsupp.liftAddHom fun V =>
    if hV : V.deg = 1 then Finsupp.singleAddHom (G.redPt2 h V hV) else 0

def GoodRed.pic0Red2 (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb) :
    PicardZero E F →+ PicardZero (IsLocalRing.ResidueField O) Fb :=
  QuotientAddGroup.map _ _
    (((G.redDiv2 h).comp (DegreeZeroDivisors E F).subtype).codRestrict
      (DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb) fun D => hd D D.2) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hp _ hD

def GoodRed.discRing2 (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    Subring F where
  carrier := {f | f ∈ G.A ∧ G.red f ∈ W.1 ∧ ∀ V : HPlace E F, G.RedAt V W → f ∈ V.1}
  mul_mem' := by
    rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    refine ⟨G.A.mul_mem _ _ ha hb, ?_, fun V hV => V.1.mul_mem _ _ (ha'' V hV) (hb'' V hV)⟩
    rw [Defs_red_mem G ha] at ha'
    rw [Defs_red_mem G hb] at hb'
    rw [Defs_red_mem G (G.A.mul_mem _ _ ha hb)]
    have : G.res ⟨a * b, G.A.mul_mem _ _ ha hb⟩ = G.res ⟨a, ha⟩ * G.res ⟨b, hb⟩ := by
      rw [← map_mul]; rfl
    rw [this]
    exact W.1.mul_mem _ _ ha' hb'
  one_mem' := by
    refine ⟨G.A.one_mem, ?_, fun V _ => V.1.one_mem⟩
    rw [Defs_red_mem G G.A.one_mem]
    show G.res 1 ∈ W.1
    rw [map_one]
    exact W.1.one_mem
  add_mem' := by
    rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    refine ⟨G.A.add_mem _ _ ha hb, ?_, fun V hV => V.1.add_mem _ _ (ha'' V hV) (hb'' V hV)⟩
    rw [Defs_red_mem G ha] at ha'
    rw [Defs_red_mem G hb] at hb'
    rw [Defs_red_mem G (G.A.add_mem _ _ ha hb)]
    have : G.res ⟨a + b, G.A.add_mem _ _ ha hb⟩ = G.res ⟨a, ha⟩ + G.res ⟨b, hb⟩ := by
      rw [← map_add]; rfl
    rw [this]
    exact W.1.add_mem _ _ ha' hb'
  zero_mem' := by
    refine ⟨G.A.zero_mem, ?_, fun V _ => V.1.zero_mem⟩
    rw [Defs_red_mem G G.A.zero_mem]
    show G.res 0 ∈ W.1
    rw [map_zero]
    exact W.1.zero_mem
  neg_mem' := by
    rintro a ⟨ha, ha', ha''⟩
    refine ⟨G.A.neg_mem _ ha, ?_, fun V hV => V.1.neg_mem _ (ha'' V hV)⟩
    rw [Defs_red_mem G ha] at ha'
    rw [Defs_red_mem G (G.A.neg_mem _ ha)]
    have : G.res ⟨-a, G.A.neg_mem _ ha⟩ = -G.res ⟨a, ha⟩ := by
      rw [← map_neg]; rfl
    rw [this]
    exact W.1.neg_mem _ ha'

def GoodRed.IsDiscExp2 (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (t : F) (io : G.discRing2 W →+* PowerSeries O) : Prop :=
  (∃ ht : t ∈ G.discRing2 W, io ⟨t, ht⟩ = PowerSeries.X) ∧
  (∀ (f : G.discRing2 W) (c : O), c ≠ 0 →
    ((∃ b ∈ G.A, (f : F) = algebraMap E F (c : E) * b) ↔ ∃ q : PowerSeries O, io f = c • q)) ∧
  (∀ f : G.discRing2 W, PadicSections.O.IsSer W (G.red t) (G.red f)
    (fun i => IsLocalRing.residue O (PowerSeries.coeff i (io f)))) ∧
  (∀ V : HPlace E F, V.deg = 1 → G.RedAt V W → ∀ ta : E,
    V.1.valuation (t - algebraMap E F ta) < 1 → ta ∈ O ∧ O.valuation ta < 1 ∧
      ∀ (f : G.discRing2 W) (c : E), V.1.valuation ((f : F) - algebraMap E F c) < 1 →
        ∀ n : ℕ, O.valuation (c - ∑ i ∈ Finset.range n,
          ((PowerSeries.coeff i (io f) : O) : E) * ta ^ i) ≤ O.valuation ta ^ n) ∧
  (∀ ta : E, ta ∈ O → O.valuation ta < 1 →
    (∃ V : HPlace E F, V.deg = 1 ∧ G.RedAt V W ∧ V.1.valuation (t - algebraMap E F ta) < 1) ∧
    ∀ V V' : HPlace E F, V.deg = 1 → V'.deg = 1 → G.RedAt V W → G.RedAt V' W →
      V.1.valuation (t - algebraMap E F ta) < 1 → V'.1.valuation (t - algebraMap E F ta) < 1 →
        V = V')


end V
end PadicSections
