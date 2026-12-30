import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.DiscPointInjective
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.SmallRadiusTorsionFree
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem divisor_nonneg_of_mem_place {V : HPlace K F} {t f : F} {E : HDiv K F} (ht : IsUnif V t) (hE : IsDivOf K F f E)
    (hf : f ∈ V.1) : 0 ≤ E V := by
  have h1 := (V.1.valuation_le_one_iff f).2 hf
  rw [hE V t ht, ← zpow_zero (V.1.valuation t)] at h1
  exact (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 h1

theorem mem_place_of_divisor_nonneg {V : HPlace K F} {t f : F} {E : HDiv K F} (ht : IsUnif V t) (hE : IsDivOf K F f E)
    (h0 : 0 ≤ E V) : f ∈ V.1 := by
  apply (V.1.valuation_le_one_iff f).1
  rw [hE V t ht, ← zpow_zero (V.1.valuation t)]
  exact (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).2 h0

theorem divisor_eq_of_valuation_eq_zpow {V : HPlace K F} {t f : F} {E : HDiv K F} (ht : IsUnif V t) (hE : IsDivOf K F f E) (n : ℤ)
    (hf : V.1.valuation f = V.1.valuation t ^ n) : E V = n := by
  rw [hE V t ht] at hf
  exact le_antisymm ((valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 hf.ge) ((valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 hf.le)

theorem valuation_constant_eq_one₅ (V : HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h2 := V.2.1 c⁻¹
  rw [map_inv₀] at h2
  exact valuation_eq_one_of_mem_of_inv_mem₁₆ _ _ (V.2.1 c) h2 ((_root_.map_ne_zero _).2 hc)

theorem eq_of_valuation_one_add_mul_lt_one (V : HPlace K F) {f : F} {c c' : K}
    (h : V.1.valuation (1 + algebraMap K F c * f) < 1) (h' : V.1.valuation (1 + algebraMap K F c' * f) < 1) : c = c' := by
  by_contra hne
  have e : algebraMap K F (c' - c) = algebraMap K F c' * (1 + algebraMap K F c * f) - algebraMap K F c * (1 + algebraMap K F c' * f) := by
    rw [map_sub]; ring
  have hd : V.1.valuation (algebraMap K F (c' - c)) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c'))) h
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))) h'
  rw [valuation_constant_eq_one₅ V (sub_ne_zero.2 (Ne.symm hne))] at hd
  exact lt_irrefl _ hd
end V

section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gauss_valuation_algebraMap_lt_one (M : GaussModel b F) (i : Fin M.n) {e : Ω} (he : ‖b.j e‖ < 1) :
    (M.V i).valuation (algebraMap Ω F e) < 1 := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have heO : e ∈ b.O := (b.ok.2.2.1 e).2 he.le
  have hm : algebraMap Ω F e ∈ M.V i := (hG.1 e).2 heO
  refine lt_of_le_of_ne (((M.V i).valuation_le_one_iff _).2 hm) fun h1 => ?_
  have he0 : e ≠ 0 := by intro h0; rw [h0, map_zero, map_zero] at h1; exact zero_ne_one h1
  have hinv : algebraMap Ω F e⁻¹ ∈ M.V i := by
    apply ((M.V i).valuation_le_one_iff _).1
    rw [map_inv₀, map_inv₀, h1, inv_one]
  have := (b.ok.2.2.1 e⁻¹).1 ((hG.1 _).1 hinv)
  rw [map_inv₀, norm_inv] at this
  have hpos : 0 < ‖b.j e‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 he0)
  have := (inv_le_one₀ hpos).1 this
  linarith

theorem reduction_one_add_eq_one (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : (M.V i).valuation x < 1) : M.red i (1 + x) = 1 := by
  have hxm : x ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hx.le
  have h1m : 1 + x ∈ M.V i := add_mem (one_mem _) hxm
  have hRx : M.R i ⟨x, hxm⟩ = 0 := by
    by_contra hne
    have hu : IsUnit (M.R i ⟨x, hxm⟩) := isUnit_iff_ne_zero.2 hne
    have : IsLocalHom (M.R i) := (M.rd i).2.1
    have hxu : IsUnit (⟨x, hxm⟩ : M.V i) := IsUnit.of_map (M.R i) _ hu
    have := ((M.V i).valuation_eq_one_iff ⟨x, hxm⟩).1 hxu
    rw [this] at hx
    exact lt_irrefl _ hx
  unfold GaussModel.red
  rw [dif_pos h1m]
  have e : (⟨1 + x, h1m⟩ : M.V i) = 1 + ⟨x, hxm⟩ := rfl
  rw [e, map_add, map_one, hRx, add_zero]

end M
end PadicSections.G.LocalCurveModels
