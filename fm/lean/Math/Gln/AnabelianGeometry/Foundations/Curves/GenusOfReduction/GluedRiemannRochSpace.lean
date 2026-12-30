import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.PoleOrderBasis
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (Db : ∀ i, HDiv κ (M.Fb i))

def GluedRiemannRochSpace : Submodule κ (∀ i, M.Fb i) where
  carrier := {f | (∀ i, f i ∈ LSp (Db i)) ∧ (∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∃ c, Val w.2 (f w.1) c) ∧
    ∀ w w' : M.SpecialFibrePlace, ¬ M.Gd w → ¬ M.Gd w' → M.SameChartValues w w' →
      ValueAtPlace₃ w.2 (f w.1) = ValueAtPlace₃ w'.2 (f w'.1)}
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    refine ⟨fun i => Submodule.add_mem _ (hf1 i) (hg1 i), fun w hw => ?_, fun w w' hw hw' hs => ?_⟩
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨d, hd⟩ := hg2 w hw
      exact ⟨c + d, val_add_val hc hd⟩
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨d, hd⟩ := hg2 w hw
      obtain ⟨c', hc'⟩ := hf2 w' hw'; obtain ⟨d', hd'⟩ := hg2 w' hw'
      have e1 := hf3 w w' hw hw' hs
      have e2 := hg3 w w' hw hw' hs
      rw [valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hc'] at e1
      rw [valueAtPlace_eq_of_val hd, valueAtPlace_eq_of_val hd'] at e2
      simp only [Pi.add_apply]
      rw [valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val (val_add_val hc' hd'), e1, e2]
  zero_mem' := ⟨fun i => Submodule.zero_mem _, fun w _ => ⟨0, val_zero_zero _⟩,
    fun w w' _ _ _ => by
      simp only [Pi.zero_apply]
      rw [valueAtPlace_eq_of_val (val_zero_zero _), valueAtPlace_eq_of_val (val_zero_zero _)]⟩
  smul_mem' := by
    rintro a f ⟨hf1, hf2, hf3⟩
    refine ⟨fun i => Submodule.smul_mem _ a (hf1 i), fun w hw => ?_, fun w w' hw hw' hs => ?_⟩
    · obtain ⟨c, hc⟩ := hf2 w hw
      exact ⟨a * c, val_smul_const₂ a hc⟩
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨c', hc'⟩ := hf2 w' hw'
      have e1 := hf3 w w' hw hw' hs
      rw [valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hc'] at e1
      simp only [Pi.smul_apply]
      rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val (val_smul_const₂ a hc'), e1]

def BadPlaceValues : GluedRiemannRochSpace M Db →ₗ[κ] ({w : M.SpecialFibrePlace | ¬ M.Gd w} → κ) where
  toFun f e := ValueAtPlace₃ e.1.2 (f.1 e.1.1)
  map_add' f g := by
    funext e
    obtain ⟨c, hc⟩ := f.2.2.1 e.1 e.2
    obtain ⟨d, hd⟩ := g.2.2.1 e.1 e.2
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hd]
  map_smul' a f := by
    funext e
    obtain ⟨c, hc⟩ := f.2.2.1 e.1 e.2
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val hc]

theorem mem_riemannRoch_sub_of_badPlaceValues_eq_zero (hDb : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0)
    (Ei : ∀ i, Finset (HPlace κ (M.Fb i))) (hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩)
    (f : GluedRiemannRochSpace M Db) (hf : BadPlaceValues M Db f = 0) (i : Fin M.n) :
    f.1 i ∈ LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1) := by
  rw [mem_riemannRochSpace_iff_inL₃]
  have hf1 := mem_riemannRochSpace_iff_inL₃.1 (f.2.1 i)
  intro W τ hτ
  have hs := RiemannRochSpaceDimensionCount.sum_single_apply (Ei i) W
  by_cases hW : W ∈ Ei i
  · have hbad : ¬ M.Gd ⟨i, W⟩ := (hEi i W).1 hW
    obtain ⟨c, hc⟩ := f.2.2.1 ⟨i, W⟩ hbad
    have h0 := congrFun hf ⟨⟨i, W⟩, hbad⟩
    have h0' : ValueAtPlace₃ W (f.1 i) = 0 := h0
    rw [valueAtPlace_eq_of_val hc] at h0'
    subst h0'
    rw [val_iff_valuation_sub_lt_one, map_zero, sub_zero] at hc
    rw [Finsupp.coe_sub, Pi.sub_apply, hs, if_pos hW, hDb i W hbad]
    simpa using hτ.2 _ hc
  · rw [Finsupp.coe_sub, Pi.sub_apply, hs, if_neg hW, sub_zero]
    exact hf1 W τ hτ

def BadPlaceSetoid₂ (hSm : Equivalence M.SameChartValues) : Setoid {w : M.SpecialFibrePlace | ¬ M.Gd w} :=
  ⟨fun e e' => M.SameChartValues e.1 e'.1, ⟨fun e => hSm.refl _, fun h => hSm.symm h, fun h h' => hSm.trans h h'⟩⟩

theorem finrank_gluedRiemannRochSpace_le (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues)
    (hDb : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0)
    (Ei : ∀ i, Finset (HPlace κ (M.Fb i))) (hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩)
    (hfd : ∀ i, FiniteDimensional κ (LSp (Db i)))
    (hfd' : ∀ i, FiniteDimensional κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1))) :
    FiniteDimensional κ (GluedRiemannRochSpace M Db) ∧ Module.finrank κ (GluedRiemannRochSpace M Db) ≤
      ∑ i, Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) +
        Nat.card (Quotient (BadPlaceSetoid₂ M hSm)) := by
  haveI : Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w} := hfin.fintype
  haveI : Fintype (Quotient (BadPlaceSetoid₂ M hSm)) := Fintype.ofFinite _
  haveI : ∀ i, FiniteDimensional κ (LSp (Db i)) := hfd
  haveI : ∀ i, FiniteDimensional κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) := hfd'
  set R := GluedRiemannRochSpace M Db with hR
  set Ψ : (∀ i, LSp (Db i)) →ₗ[κ] (∀ i, M.Fb i) :=
    LinearMap.pi (fun i => (LSp (Db i)).subtype ∘ₗ LinearMap.proj i) with hΨ
  have hRle : R ≤ LinearMap.range Ψ := fun f hf => ⟨fun i => ⟨f i, hf.1 i⟩, rfl⟩
  haveI hfinR : FiniteDimensional κ R := Submodule.finiteDimensional_of_le hRle
  refine ⟨hfinR, ?_⟩
  set φ := BadPlaceValues M Db with hφ
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  set ψ : (Quotient (BadPlaceSetoid₂ M hSm) → κ) →ₗ[κ] ({w : M.SpecialFibrePlace | ¬ M.Gd w} → κ) :=
    LinearMap.funLeft κ κ (Quotient.mk _) with hψ
  have hr1 : LinearMap.range φ ≤ LinearMap.range ψ := by
    rintro _ ⟨f, rfl⟩
    refine ⟨Quotient.lift (fun e => φ f e) (fun e e' h => f.2.2.2 e.1 e'.1 e.2 e'.2 h), ?_⟩
    funext e; rfl
  have hr2 : Module.finrank κ (LinearMap.range φ) ≤ Nat.card (Quotient (BadPlaceSetoid₂ M hSm)) := by
    calc _ ≤ Module.finrank κ (LinearMap.range ψ) := Submodule.finrank_mono hr1
      _ ≤ Module.finrank κ (Quotient (BadPlaceSetoid₂ M hSm) → κ) := LinearMap.finrank_range_le ψ
      _ = _ := by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  set Ψ' : (∀ i, LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) →ₗ[κ] (∀ i, M.Fb i) :=
    LinearMap.pi (fun i => (LSp _).subtype ∘ₗ LinearMap.proj i) with hΨ'
  have hk1 : (LinearMap.ker φ).map R.subtype ≤ LinearMap.range Ψ' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun i => ⟨f.1 i, mem_riemannRoch_sub_of_badPlaceValues_eq_zero M Db hDb Ei hEi f hf i⟩, rfl⟩
  have hk2 : Module.finrank κ (LinearMap.ker φ) ≤
      ∑ i, Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) := by
    calc _ = Module.finrank κ ((LinearMap.ker φ).map R.subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ ≤ Module.finrank κ (LinearMap.range Ψ') := Submodule.finrank_mono hk1
      _ ≤ Module.finrank κ (∀ i, LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) :=
          LinearMap.finrank_range_le _
      _ = _ := Module.finrank_pi_fintype κ
  have e0 : Module.finrank κ R = Module.finrank κ (GluedRiemannRochSpace M Db) := rfl
  omega
end R
end PadicSections.G.LocalCurveModels
