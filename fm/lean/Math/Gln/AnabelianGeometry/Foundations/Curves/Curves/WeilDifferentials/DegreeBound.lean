import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem inL_of_mem_LSp {D : HDiv k F} {f : F} (hf : f ∈ LSp D) : InL D f := by
  unfold LSp at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t _; simp
  | add x y _ _ hx hy =>
    intro V t ht
    exact (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul c x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hx V t ht)

theorem L_neg_eq_bot (hb : FunctionFieldBasicFacts k F) (V : HPlace k F) :
    LSp (-(Finsupp.single V (1 : ℤ)) : HDiv k F) = ⊥ := by
  obtain ⟨t, ht⟩ := hb.1 V
  have h1 : (1 : F) ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (fun W s _ => by simp)
  have h1ne : (⟨1, h1⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hfL := inL_of_mem_LSp hf
  have hf0 : f ∈ LSp (0 : HDiv k F) := by
    apply Submodule.subset_span
    intro W s hs
    have h := hfL W s hs
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    refine h.trans ?_
    by_cases hW : V = W
    · subst hW
      rw [Finsupp.single_eq_same, zpow_one]
      exact hs.1.le
    · simp [hW]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1ne).1 hb.2.2.1 ⟨f, hf0⟩
  have hfc : f = algebraMap k F c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  by_cases hc0 : c = 0
  · rw [hfc, hc0, map_zero]
  exfalso
  have hV := hfL V t ht
  simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, Finsupp.single_eq_same, zpow_one] at hV
  rw [hfc] at hV
  have hx1 : V.1.valuation (algebraMap k F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hx0 : algebraMap k F c ≠ 0 := by simpa using hc0
  have hlt : V.1.valuation (algebraMap k F c * (algebraMap k F c)⁻¹) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hx1).trans_lt (hV.trans_lt ht.1)
  rw [mul_inv_cancel₀ hx0, map_one] at hlt
  exact lt_irrefl _ hlt

theorem divisor_deg_single_one_of_basicFacts (hb : FunctionFieldBasicFacts k F) (V : HPlace k F) :
    HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hb.2.2.2.2 V]
  simp

end

theorem weilDifferential_deg_le (h3 : WeilDifferentialDimension.{u}) (h4 : WeilDifferentialSmulMem.{u}) (h4a : FunctionalActionModule.{u}) :
    WeilDifferentialDegreeBound.{u} := by
  intro k F _ _ _ hb g hg D ω hω hω0
  have := hb.2.2.2.1
  obtain ⟨V⟩ := Infinite.nonempty (HPlace k F)
  set B : HDiv k F := D + Finsupp.single V 1 with hBdef
  have hDB : D - B = -(Finsupp.single V 1) := by rw [hBdef]; abel
  have hfd := (h3 k F hb g hg (D - B)).1
  have hdim := (h3 k F hb g hg (D - B)).2
  let Φ : LSp B →ₗ[k] WeilDifferentialsOfDivisor (D - B) :=
    { toFun := fun f => ⟨RepartitionDualSmul (f : F) ω, h4 k F D B f ω f.2 hω⟩
      map_add' := fun f f' => by
        apply Subtype.ext
        show RepartitionDualSmul ((f + f' : LSp B) : F) ω = RepartitionDualSmul (f : F) ω + RepartitionDualSmul (f' : F) ω
        rw [Submodule.coe_add]
        exact (h4a k F f f' 0 ω ω).2.2.1
      map_smul' := fun c f => by
        apply Subtype.ext
        show RepartitionDualSmul ((c • f : LSp B) : F) ω = c • RepartitionDualSmul (f : F) ω
        rw [Submodule.coe_smul, Algebra.smul_def, (h4a k F (algebraMap k F c) f c ω ω).2.1,
          (h4a k F 1 1 c (RepartitionDualSmul (f : F) ω) ω).2.2.2.2.1] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hne
    apply hω0
    have hf' : RepartitionDualSmul (f : F) ω = 0 := congrArg Subtype.val hf
    exact (h4a k F f 1 0 ω ω).2.2.2.2.2.2 (fun h => hne ((Submodule.coe_eq_zero).1 h)) hf'
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hL0 : Module.finrank k (LSp (D - B)) = 0 := by
    rw [hDB, L_neg_eq_bot hb V, finrank_bot]
  have hgB := (hg.1 B).2
  have hdegB : HDiv.deg B = HDiv.deg D + 1 := by
    rw [hBdef]
    show degHom k F (D + Finsupp.single V 1) = _
    rw [map_add]
    show HDiv.deg D + HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = _
    rw [divisor_deg_single_one_of_basicFacts hb]
  have hdegDB : HDiv.deg (D - B) = -1 := by
    rw [hDB]
    show degHom k F (-(Finsupp.single V 1)) = -1
    rw [map_neg]
    show -HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = -1
    rw [divisor_deg_single_one_of_basicFacts hb]
  rw [hL0, hdegDB] at hdim
  have hle' : (Module.finrank k (LSp B) : ℤ) ≤ (Module.finrank k (WeilDifferentialsOfDivisor (D - B)) : ℤ) :=
    Nat.cast_le.2 hle
  omega

end K
end PadicSections
