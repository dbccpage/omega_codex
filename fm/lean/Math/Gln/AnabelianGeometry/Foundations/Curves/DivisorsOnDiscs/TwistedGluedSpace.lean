import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (Db : ∀ i, HDiv κ (M.Fb i)) (τ : ∀ w : M.SpecialFibrePlace, M.Fb w.1)
  (hSm : Equivalence M.SameChartValues) (Z : Set (Quotient (BadPlaceSetoid₂ M hSm)))

def TwistedGluedSpace : Submodule κ (∀ i, M.Fb i) where
  carrier := {f | (∀ i, f i ∈ LSp (Db i)) ∧ (∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∃ c, Val w.2 (f w.1 * τ w) c) ∧
    (∀ w w' : M.SpecialFibrePlace, ¬ M.Gd w → ¬ M.Gd w' → M.SameChartValues w w' →
      ValueAtPlace₃ w.2 (f w.1 * τ w) = ValueAtPlace₃ w'.2 (f w'.1 * τ w')) ∧
    ∀ (w : M.SpecialFibrePlace) (hw : ¬ M.Gd w), Quotient.mk _ (⟨w, hw⟩ : {w : M.SpecialFibrePlace | ¬ M.Gd w}) ∈ Z →
      ValueAtPlace₃ w.2 (f w.1 * τ w) = 0}
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
    refine ⟨fun i => Submodule.add_mem _ (hf1 i) (hg1 i), fun w hw => ?_,
      fun w w' hw hw' hs => ?_, fun w hw hz => ?_⟩
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨d, hd⟩ := hg2 w hw
      refine ⟨c + d, ?_⟩
      simp only [Pi.add_apply, add_mul]
      exact val_add_val hc hd
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨d, hd⟩ := hg2 w hw
      obtain ⟨c', hc'⟩ := hf2 w' hw'; obtain ⟨d', hd'⟩ := hg2 w' hw'
      have e1 := hf3 w w' hw hw' hs
      have e2 := hg3 w w' hw hw' hs
      rw [valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hc'] at e1
      rw [valueAtPlace_eq_of_val hd, valueAtPlace_eq_of_val hd'] at e2
      simp only [Pi.add_apply, add_mul]
      rw [valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val (val_add_val hc' hd'), e1, e2]
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨d, hd⟩ := hg2 w hw
      have e1 := hf4 w hw hz
      have e2 := hg4 w hw hz
      rw [valueAtPlace_eq_of_val hc] at e1
      rw [valueAtPlace_eq_of_val hd] at e2
      simp only [Pi.add_apply, add_mul]
      rw [valueAtPlace_eq_of_val (val_add_val hc hd), e1, e2, add_zero]
  zero_mem' := by
    refine ⟨fun i => Submodule.zero_mem _, fun w _ => ⟨0, ?_⟩, fun w w' _ _ _ => ?_, fun w _ _ => ?_⟩
    · simp only [Pi.zero_apply, zero_mul]; exact val_zero_zero _
    · simp only [Pi.zero_apply, zero_mul]
      rw [valueAtPlace_eq_of_val (val_zero_zero _), valueAtPlace_eq_of_val (val_zero_zero _)]
    · simp only [Pi.zero_apply, zero_mul]
      rw [valueAtPlace_eq_of_val (val_zero_zero _)]
  smul_mem' := by
    rintro a f ⟨hf1, hf2, hf3, hf4⟩
    refine ⟨fun i => Submodule.smul_mem _ a (hf1 i), fun w hw => ?_,
      fun w w' hw hw' hs => ?_, fun w hw hz => ?_⟩
    · obtain ⟨c, hc⟩ := hf2 w hw
      refine ⟨a * c, ?_⟩
      simp only [Pi.smul_apply, smul_mul_assoc]
      exact val_smul_const₂ a hc
    · obtain ⟨c, hc⟩ := hf2 w hw; obtain ⟨c', hc'⟩ := hf2 w' hw'
      have e1 := hf3 w w' hw hw' hs
      rw [valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hc'] at e1
      simp only [Pi.smul_apply, smul_mul_assoc]
      rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val (val_smul_const₂ a hc'), e1]
    · obtain ⟨c, hc⟩ := hf2 w hw
      have e1 := hf4 w hw hz
      rw [valueAtPlace_eq_of_val hc] at e1
      simp only [Pi.smul_apply, smul_mul_assoc]
      rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), e1, mul_zero]

def TwistedBadPlaceValues : TwistedGluedSpace M Db τ hSm Z →ₗ[κ] ({w : M.SpecialFibrePlace | ¬ M.Gd w} → κ) where
  toFun f e := ValueAtPlace₃ e.1.2 (f.1 e.1.1 * τ e.1)
  map_add' f g := by
    funext e
    obtain ⟨c, hc⟩ := f.2.2.1 e.1 e.2
    obtain ⟨d, hd⟩ := g.2.2.1 e.1 e.2
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    rw [valueAtPlace_eq_of_val (val_add_val hc hd), valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hd]
  map_smul' a f := by
    funext e
    obtain ⟨c, hc⟩ := f.2.2.1 e.1 e.2
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_mul_assoc]
    rw [valueAtPlace_eq_of_val (val_smul_const₂ a hc), valueAtPlace_eq_of_val hc]

theorem mem_riemannRoch_sub_of_twistedValues_eq_zero
    (hτ : ∀ (w : M.SpecialFibrePlace) (π : M.Fb w.1), ¬ M.Gd w → IsUnif w.2 π →
      w.2.1.valuation (τ w) = w.2.1.valuation π ^ (Db w.1 w.2))
    (Ei : ∀ i, Finset (HPlace κ (M.Fb i))) (hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩)
    (f : TwistedGluedSpace M Db τ hSm Z) (hf : TwistedBadPlaceValues M Db τ hSm Z f = 0) (i : Fin M.n) :
    f.1 i ∈ LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1) := by
  rw [mem_riemannRochSpace_iff_inL₃]
  have hf1 := mem_riemannRochSpace_iff_inL₃.1 (f.2.1 i)
  intro W π hπ
  have hs := RiemannRochSpaceDimensionCount.sum_single_apply (Ei i) W
  by_cases hW : W ∈ Ei i
  · have hbad : ¬ M.Gd ⟨i, W⟩ := (hEi i W).1 hW
    obtain ⟨c, hc⟩ := f.2.2.1 ⟨i, W⟩ hbad
    have h0 := congrFun hf ⟨⟨i, W⟩, hbad⟩
    have h0' : ValueAtPlace₃ W (f.1 i * τ ⟨i, W⟩) = 0 := h0
    rw [valueAtPlace_eq_of_val hc] at h0'
    subst h0'
    rw [val_iff_valuation_sub_lt_one, map_zero, sub_zero] at hc
    rw [Finsupp.coe_sub, Pi.sub_apply, hs, if_pos hW]
    have hπ0 : W.1.valuation π ≠ 0 := valuation_ne_zero_of_isUnif₄ hπ
    have hπ0' : π ≠ 0 := fun h => hπ0 (by rw [h, map_zero])
    have hv := hτ ⟨i, W⟩ π hbad hπ
    set D0 := Db i W with hD0
    have ha : W.1.valuation (f.1 i * π ^ D0) < 1 := by
      rw [map_mul, map_zpow₀]
      rw [map_mul] at hc
      have e : W.1.valuation (τ ⟨i, W⟩) = W.1.valuation π ^ D0 := hv
      rw [e] at hc; exact hc
    have hle := hπ.2 _ ha
    rw [map_mul, map_zpow₀] at hle
    have e2 : W.1.valuation (f.1 i) = W.1.valuation (f.1 i) * W.1.valuation π ^ D0 *
        W.1.valuation π ^ (-D0) := by
      rw [mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, mul_one]
    rw [e2, show -(D0 - 1) = 1 + -D0 by ring, zpow_add₀ hπ0, zpow_one]
    gcongr
  · rw [Finsupp.coe_sub, Pi.sub_apply, hs, if_neg hW, sub_zero]
    exact hf1 W π hπ

theorem finrank_twistedGluedSpace_le (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite)
    (hτ : ∀ (w : M.SpecialFibrePlace) (π : M.Fb w.1), ¬ M.Gd w → IsUnif w.2 π →
      w.2.1.valuation (τ w) = w.2.1.valuation π ^ (Db w.1 w.2))
    (Ei : ∀ i, Finset (HPlace κ (M.Fb i))) (hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩)
    (hfd : ∀ i, FiniteDimensional κ (LSp (Db i)))
    (hfd' : ∀ i, FiniteDimensional κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1))) :
    FiniteDimensional κ (TwistedGluedSpace M Db τ hSm Z) ∧ Module.finrank κ (TwistedGluedSpace M Db τ hSm Z) ≤
      ∑ i, Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) +
        Nat.card {q // q ∉ Z} := by
  haveI : Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w} := hfin.fintype
  haveI : Fintype (Quotient (BadPlaceSetoid₂ M hSm)) := Fintype.ofFinite _
  haveI : Fintype {q // q ∉ Z} := Fintype.ofFinite _
  haveI : ∀ i, FiniteDimensional κ (LSp (Db i)) := hfd
  haveI : ∀ i, FiniteDimensional κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) := hfd'
  set R := TwistedGluedSpace M Db τ hSm Z with hR
  set Ψ : (∀ i, LSp (Db i)) →ₗ[κ] (∀ i, M.Fb i) :=
    LinearMap.pi (fun i => (LSp (Db i)).subtype ∘ₗ LinearMap.proj i) with hΨ
  have hRle : R ≤ LinearMap.range Ψ := fun f hf => ⟨fun i => ⟨f i, hf.1 i⟩, rfl⟩
  haveI hfinR : FiniteDimensional κ R := Submodule.finiteDimensional_of_le hRle
  refine ⟨hfinR, ?_⟩
  set φ := TwistedBadPlaceValues M Db τ hSm Z with hφ
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  let ψ : ({q // q ∉ Z} → κ) →ₗ[κ] ({w : M.SpecialFibrePlace | ¬ M.Gd w} → κ) :=
    { toFun := fun c e => if h : Quotient.mk (BadPlaceSetoid₂ M hSm) e ∉ Z then c ⟨_, h⟩ else 0
      map_add' := fun c d => by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by funext e; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hr1 : LinearMap.range φ ≤ LinearMap.range ψ := by
    rintro _ ⟨f, rfl⟩
    refine ⟨fun q => Quotient.lift (fun e => φ f e) (fun e e' h => f.2.2.2.1 e.1 e'.1 e.2 e'.2 h) q.1, ?_⟩
    funext e
    show (if h : Quotient.mk (BadPlaceSetoid₂ M hSm) e ∉ Z then _ else 0) = φ f e
    split_ifs with h
    · exact (f.2.2.2.2 e.1 e.2 h).symm
    · rfl
  have hr2 : Module.finrank κ (LinearMap.range φ) ≤ Nat.card {q // q ∉ Z} := by
    calc _ ≤ Module.finrank κ (LinearMap.range ψ) := Submodule.finrank_mono hr1
      _ ≤ Module.finrank κ ({q // q ∉ Z} → κ) := LinearMap.finrank_range_le ψ
      _ = _ := by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  set Ψ' : (∀ i, LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) →ₗ[κ] (∀ i, M.Fb i) :=
    LinearMap.pi (fun i => (LSp _).subtype ∘ₗ LinearMap.proj i) with hΨ'
  have hk1 : (LinearMap.ker φ).map R.subtype ≤ LinearMap.range Ψ' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun i => ⟨f.1 i, mem_riemannRoch_sub_of_twistedValues_eq_zero M Db τ hSm Z hτ Ei hEi f hf i⟩, rfl⟩
  have hk2 : Module.finrank κ (LinearMap.ker φ) ≤
      ∑ i, Module.finrank κ (LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) := by
    calc _ = Module.finrank κ ((LinearMap.ker φ).map R.subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ ≤ Module.finrank κ (LinearMap.range Ψ') := Submodule.finrank_mono hk1
      _ ≤ Module.finrank κ (∀ i, LSp (Db i - ∑ W ∈ Ei i, Finsupp.single W 1)) :=
          LinearMap.finrank_range_le _
      _ = _ := Module.finrank_pi_fintype κ
  have e0 : Module.finrank κ R = Module.finrank κ (TwistedGluedSpace M Db τ hSm Z) := rfl
  omega
end R
end PadicSections.G.LocalCurveModels
