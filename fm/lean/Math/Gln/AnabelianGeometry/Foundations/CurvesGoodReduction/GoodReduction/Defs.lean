import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

universe u

namespace PadicSections
namespace V

open B

structure GoodRed (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F]
    [Algebra E F] (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] where
  A : ValuationSubring F
  int_iff : ∀ c : E, algebraMap E F c ∈ A ↔ c ∈ O
  val_surj : ∀ a : F, ∃ c : E, A.valuation a = A.valuation (algebraMap E F c)
  res : A →+* Fb
  res_surj : Function.Surjective res
  res_eq_zero : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1
  res_const : ∀ (c : E) (hc : c ∈ O), res ⟨algebraMap E F c, (int_iff c).2 hc⟩ =
    algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨c, hc⟩)
  genus : ℤ
  fun_F : IsFunField E F
  isFunField_reduction : IsFunField (IsLocalRing.ResidueField O) Fb
  genus_F : IsGenus E F genus
  isGenus_reduction : IsGenus (IsLocalRing.ResidueField O) Fb genus

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
def GoodRed.red (G : GoodRed E O F Fb) (f : F) : Fb :=
  if h : f ∈ G.A then G.res ⟨f, h⟩ else 0

theorem Defs_red_mem (G : GoodRed E O F Fb) {f : F} (hf : f ∈ G.A) :
    G.red f = G.res ⟨f, hf⟩ := by
  unfold GoodRed.red
  rw [dif_pos hf]

def PtInt (O : ValuationSubring E) (V : HPlace E F) (f : F) : Prop :=
  f ∈ V.1 ∧ ∃ p : Polynomial O, p.Monic ∧
    V.1.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) f) < 1

def GoodRed.RedOf (G : GoodRed E O F Fb) (V : HPlace E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∀ f : F, f ∈ G.A → PtInt O V f → G.red f ∈ W.1

def GoodRed.DegreeOnePlaceUniqueReduction (G : GoodRed E O F Fb) : Prop :=
  ∀ V : HPlace E F, V.deg = 1 →
    (∃ W : HPlace (IsLocalRing.ResidueField O) Fb, G.RedOf V W ∧ W.deg = 1) ∧
      ∀ W W' : HPlace (IsLocalRing.ResidueField O) Fb, G.RedOf V W → G.RedOf V W' → W = W'

def GoodRed.redPt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceUniqueReduction) (V : HPlace E F) (hV : V.deg = 1) :
    HPlace (IsLocalRing.ResidueField O) Fb :=
  (h V hV).1.choose

def GoodRed.redDiv (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceUniqueReduction) :
    HDiv E F →+ HDiv (IsLocalRing.ResidueField O) Fb :=
  Finsupp.liftAddHom fun V =>
    if hV : V.deg = 1 then Finsupp.singleAddHom (G.redPt h V hV) else 0

variable (E F) in
def AllDegOne : Prop := ∀ V : HPlace E F, V.deg = 1

def GoodRed.pic0Red (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceUniqueReduction)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv h D ∈ Prin (IsLocalRing.ResidueField O) Fb) :
    PicardZero E F →+ PicardZero (IsLocalRing.ResidueField O) Fb :=
  QuotientAddGroup.map _ _
    (((G.redDiv h).comp (DegreeZeroDivisors E F).subtype).codRestrict
      (DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb) fun D => hd D D.2) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hp _ hD

def GoodRed.discRing (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    Subring F where
  carrier := {f | f ∈ G.A ∧ G.red f ∈ W.1 ∧ ∀ V : HPlace E F, G.RedOf V W → f ∈ V.1}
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

def GoodRed.IsDiscExp (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (t : F) (io : G.discRing W →+* PowerSeries O) : Prop :=
  (∃ ht : t ∈ G.discRing W, io ⟨t, ht⟩ = PowerSeries.X) ∧
  (∀ (f : G.discRing W) (c : O), c ≠ 0 →
    ((∃ b ∈ G.A, (f : F) = algebraMap E F (c : E) * b) ↔ ∃ q : PowerSeries O, io f = c • q)) ∧
  (∀ f : G.discRing W, PadicSections.O.IsSer W (G.red t) (G.red f)
    (fun i => IsLocalRing.residue O (PowerSeries.coeff i (io f)))) ∧
  (∀ V : HPlace E F, V.deg = 1 → G.RedOf V W → ∀ ta : E,
    V.1.valuation (t - algebraMap E F ta) < 1 → ta ∈ O ∧ O.valuation ta < 1 ∧
      ∀ (f : G.discRing W) (c : E), V.1.valuation ((f : F) - algebraMap E F c) < 1 →
        ∀ n : ℕ, O.valuation (c - ∑ i ∈ Finset.range n,
          ((PowerSeries.coeff i (io f) : O) : E) * ta ^ i) ≤ O.valuation ta ^ n) ∧
  (∀ ta : E, ta ∈ O → O.valuation ta < 1 →
    (∃ V : HPlace E F, V.deg = 1 ∧ G.RedOf V W ∧ V.1.valuation (t - algebraMap E F ta) < 1) ∧
    ∀ V V' : HPlace E F, V.deg = 1 → V'.deg = 1 → G.RedOf V W → G.RedOf V' W →
      V.1.valuation (t - algebraMap E F ta) < 1 → V'.1.valuation (t - algebraMap E F ta) < 1 →
        V = V')

def OComplete (O : ValuationSubring E) : Prop :=
  ∃ π : O, π ≠ 0 ∧ π ∈ IsLocalRing.maximalIdeal O ∧ IsAdicComplete (Ideal.span {π}) O ∧
    ∀ x : O, x ≠ 0 → ∃ n : ℕ, π ^ n ∈ Ideal.span {x}

section Forms

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

def FormRes (V : HPlace K L) (ω : KaehlerDifferential K L) (r : K) : Prop :=
  ∀ t h : L, IsUnif V t → KaehlerDifferential.D K L t ≠ 0 →
    ω = h • KaehlerDifferential.D K L t → V.1.valuation (t * h - algebraMap K L r) < 1

def HasResDiv (ω : KaehlerDifferential K L) (D : HDiv K L) : Prop :=
  PadicSections.O.FormIn (D.support.sum fun V => Finsupp.single V 1) ω ∧
    ∀ V : HPlace K L, V.deg = 1 → FormRes V ω (D V : K)

end Forms

def GoodRed.FormRedTo (G : GoodRed E O F Fb) (ω : KaehlerDifferential E F)
    (ωb : KaehlerDifferential (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∃ h t' : F, h ∈ G.A ∧ t' ∈ G.A ∧
    KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t') ≠ 0 ∧
    ω = h • KaehlerDifferential.D E F t' ∧
    ωb = G.red h • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t')

def GoodRed.IsIntForm (G : GoodRed E O F Fb) (ω : KaehlerDifferential E F) : Prop :=
  ∃ ωb, G.FormRedTo ω ωb

section Ext

variable (E F) (E' F' : Type u) [Field E'] [Field F'] [Algebra E E'] [Algebra E F']
  [Algebra E' F'] [Algebra F F'] [IsScalarTower E E' F'] [IsScalarTower E F F']

def IsConstExt : Prop :=
  Algebra.IsAlgebraic E E' ∧
    IntermediateField.adjoin E' (Set.range (algebraMap F F')) = ⊤ ∧
    ∀ s : Finset F, LinearIndependent E (fun x : s => (x : F)) →
      LinearIndependent E' (fun x : s => algebraMap F F' x)

end Ext
