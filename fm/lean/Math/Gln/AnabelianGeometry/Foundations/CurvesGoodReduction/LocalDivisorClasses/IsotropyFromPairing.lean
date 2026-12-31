import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.IsotropyStatement

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def Sec4Iso_OneModQ {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (q : ℕ) (f : F) : Prop :=
  ∃ a ∈ G.A, f = 1 + (q : F) * a

def Sec4Iso_Desc {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (E0 F0 : Type u) [Field E0] [Field F0] [Algebra E0 E]
    [Algebra E0 F0] [Algebra F0 F] [Algebra E0 F] : Prop :=
  IsFunField E0 F0 ∧ IntermediateField.adjoin E (Set.range (algebraMap F0 F)) = ⊤ ∧
    (∀ s : Finset F0, LinearIndependent E0 (fun x : s => (x : F0)) →
      LinearIndependent E (fun x : s => algebraMap F0 F x)) ∧
    IsDiscreteValuationRing (O.comap (algebraMap E0 E)) ∧
    PerfectField (IsLocalRing.ResidueField (O.comap (algebraMap E0 E))) ∧
    (∀ a : F0, ∃ c : E0, G.A.valuation (algebraMap F0 F a) = G.A.valuation (algebraMap E0 F c))

def WeilPairingClassInvariant : Prop :=
  ∀ (E F : Type u) [Field E] [IsAlgClosed E] [Field F] [Algebra E F], IsFunField E F →
    ∀ (N : ℕ), 0 < N → ∀ (f1 f1' f2 f2' : F) (D1 D1' D2 D2' : HDiv E F),
    f1 ≠ 0 → f1' ≠ 0 → f2 ≠ 0 → f2' ≠ 0 →
    IsDivOf E F f1 (N • D1) → IsDivOf E F f1' (N • D1') →
    IsDivOf E F f2 (N • D2) → IsDivOf E F f2' (N • D2') →
    Disjoint D1.support D1'.support → Disjoint D2.support D2'.support →
    D1 - D2 ∈ Prin E F → D1' - D2' ∈ Prin E F →
    ∀ c1 c1' c2 c2' : HPlace E F → E,
    (∀ P ∈ D1'.support, IsFunctionValueAtPlace P f1 (c1 P)) → (∀ P ∈ D1.support, IsFunctionValueAtPlace P f1' (c1' P)) →
    (∀ P ∈ D2'.support, IsFunctionValueAtPlace P f2 (c2 P)) → (∀ P ∈ D2.support, IsFunctionValueAtPlace P f2' (c2' P)) →
    (∏ P ∈ D1'.support, c1 P ^ D1' P) * ∏ P ∈ D2.support, c2' P ^ D2 P =
      (∏ P ∈ D2'.support, c2 P ^ D2' P) * ∏ P ∈ D1.support, c1' P ^ D1 P

def FunctionValueNeZeroOffDivisor : Prop :=
  ∀ (E F : Type u) [Field E] [IsAlgClosed E] [Field F] [Algebra E F], IsFunField E F →
    ∀ (f : F) (D : HDiv E F), f ≠ 0 → IsDivOf E F f D → ∀ P : HPlace E F, P ∉ D.support →
      ∃ c : E, c ≠ 0 ∧ IsFunctionValueAtPlace P f c

def TorsionFunctionLiftOneMod : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (E : Type u) [Field E] [IsAlgClosed E] [CharZero E]
    (O : ValuationSubring E), OComplete2 O → O.valuation (q : E) < 1 →
    ∀ (F : Type u) [Field F] [Algebra E F] (Fb : Type u) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (E0 F0 : Type u) [Field E0] [Field F0] [Algebra E0 E] [Algebra E0 F0] [Algebra F0 F]
      [Algebra E0 F] [IsScalarTower E0 E F] [IsScalarTower E0 F0 F], Sec4Iso_Desc G E0 F0 →
    ∀ (f : F) (D : HDiv E F), f ∈ Set.range (algebraMap F0 F) → f ≠ 0 →
    IsDivOf E F f (q • D) → DlogVanishesModQSeparating G F0 q f →
    ∃ (f1 : F) (D1 : HDiv E F), f1 ≠ 0 ∧ IsDivOf E F f1 (q • D1) ∧ D - D1 ∈ Prin E F ∧
      Sec4Iso_OneModQ G q f1

def TorsionFunctionMoveDivisor : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (E : Type u) [Field E] [IsAlgClosed E] [CharZero E]
    (O : ValuationSubring E), OComplete2 O → O.valuation (q : E) < 1 →
    ∀ (F : Type u) [Field F] [Algebra E F] (Fb : Type u) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (f1 : F) (D1 : HDiv E F), f1 ≠ 0 → IsDivOf E F f1 (q • D1) → Sec4Iso_OneModQ G q f1 →
    ∀ S : Finset (HPlace E F), ∃ (f2 : F) (D2 : HDiv E F), f2 ≠ 0 ∧ IsDivOf E F f2 (q • D2) ∧
      D1 - D2 ∈ Prin E F ∧ Sec4Iso_OneModQ G q f2 ∧ Disjoint S D2.support

def PairingTrivialOnOneMod : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (E : Type u) [Field E] [IsAlgClosed E] [CharZero E]
    (O : ValuationSubring E), OComplete2 O → O.valuation (q : E) < 1 →
    ∀ (F : Type u) [Field F] [Algebra E F] (Fb : Type u) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (f f' : F) (D D' : HDiv E F), f ≠ 0 → f' ≠ 0 → IsDivOf E F f (q • D) →
    IsDivOf E F f' (q • D') → Sec4Iso_OneModQ G q f → Sec4Iso_OneModQ G q f' →
    Disjoint D.support D'.support →
    ∀ c c' : HPlace E F → E, (∀ P ∈ D'.support, IsFunctionValueAtPlace P f (c P)) →
      (∀ P ∈ D.support, IsFunctionValueAtPlace P f' (c' P)) →
      ∏ P ∈ D'.support, c P ^ D' P = ∏ P ∈ D.support, c' P ^ D P

theorem Sec4Iso_glue (hP : WeilPairingClassInvariant.{u}) (hV : FunctionValueNeZeroOffDivisor.{u})
    (hL : TorsionFunctionLiftOneMod.{u}) (hM : TorsionFunctionMoveDivisor.{u}) (hD : PairingTrivialOnOneMod.{u}) :
    LogDerivPairingIsotropicRankOne.{u} := by
  intro q _ hq2 E _ _ _ O hO hqO F _ _ Fb _ _ G hG E0 F0 _ _ _ _ _ _ _ _ hF0 hadj hlin hdvr
    hperf hval f f' D D' hfr hf'r hf hf' hdf hdf' hdl hdl' hdisj c c' hc hc'
  classical
  have hdesc : Sec4Iso_Desc G E0 F0 := ⟨hF0, hadj, hlin, hdvr, hperf, hval⟩
  obtain ⟨f1, D1, hf1, hd1, hp1, ho1⟩ :=
    hL q hq2 E O hO hqO F Fb G hG E0 F0 hdesc f D hfr hf hdf hdl
  obtain ⟨f1', D1', hf1', hd1', hp1', ho1'⟩ :=
    hL q hq2 E O hO hqO F Fb G hG E0 F0 hdesc f' D' hf'r hf' hdf' hdl'
  obtain ⟨f2, D2, hf2, hd2, hp2, ho2, hS⟩ :=
    hM q hq2 E O hO hqO F Fb G hG f1' D1' hf1' hd1' ho1' D1.support
  have hsupp : ∀ X : HDiv E F, (q • X).support = X.support := fun X => by
    ext P; simp [Finsupp.mem_support_iff, (Fact.out : q.Prime).ne_zero]
  let c1 : HPlace E F → E := fun P =>
    if h : ∃ x : E, x ≠ 0 ∧ IsFunctionValueAtPlace P f1 x then h.choose else 0
  let c2 : HPlace E F → E := fun P =>
    if h : ∃ x : E, x ≠ 0 ∧ IsFunctionValueAtPlace P f2 x then h.choose else 0
  have hc1 : ∀ P ∈ D2.support, IsFunctionValueAtPlace P f1 (c1 P) ∧ c1 P ≠ 0 := by
    intro P hP
    have hPn : P ∉ (q • D1).support := by
      rw [hsupp]; exact Finset.disjoint_right.1 hS hP
    have hex := hV E F G.fun_F f1 (q • D1) hf1 hd1 P hPn
    simp only [c1, dif_pos hex]
    exact ⟨hex.choose_spec.2, hex.choose_spec.1⟩
  have hc2 : ∀ P ∈ D1.support, IsFunctionValueAtPlace P f2 (c2 P) ∧ c2 P ≠ 0 := by
    intro P hP
    have hPn : P ∉ (q • D2).support := by
      rw [hsupp]; exact Finset.disjoint_left.1 hS hP
    have hex := hV E F G.fun_F f2 (q • D2) hf2 hd2 P hPn
    simp only [c2, dif_pos hex]
    exact ⟨hex.choose_spec.2, hex.choose_spec.1⟩
  have hdisc := hD q hq2 E O hO hqO F Fb G hG f1 f2 D1 D2 hf1 hf2 hd1 hd2 ho1 ho2 hS c1 c2
    (fun P hP => (hc1 P hP).1) (fun P hP => (hc2 P hP).1)
  have hpr : D' - D2 ∈ Prin E F := by
    have := (Prin E F).add_mem hp1' hp2
    rwa [sub_add_sub_cancel] at this
  have hpair := hP E F G.fun_F q (Nat.pos_of_ne_zero (Fact.out : q.Prime).ne_zero) f f' f1 f2
    D D' D1 D2 hf hf' hf1 hf2 hdf hdf' hd1 hd2 hdisj hS hp1 hpr c c' c1 c2 hc hc'
    (fun P hP => (hc1 P hP).1) (fun P hP => (hc2 P hP).1)
  have hY : ∏ P ∈ D1.support, c2 P ^ D1 P ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun P hP => zpow_ne_zero _ (hc2 P hP).2
  rw [hdisc, mul_comm (∏ P ∈ D1.support, c2 P ^ D1 P)] at hpair
  exact mul_right_cancel₀ hY hpair

end V
end PadicSections
