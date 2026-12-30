import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.DualGraphRank
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mul_mem_place_of_mem_LSp {D : HDiv k L} {f u : L} {W : HPlace k L} (hf : f ∈ LSp D) {π : L} (hπ : IsUnif W π)
    (hu : W.1.valuation u = W.1.valuation π ^ D W) : f * u ∈ W.1 := by
  rw [← W.1.valuation_le_one_iff, map_mul, hu]
  have h1 := (mem_riemannRochSpace_iff_inL₃.1 hf) W π hπ
  have h0 := valuation_ne_zero_of_isUnif₄ hπ
  calc W.1.valuation f * W.1.valuation π ^ D W ≤ W.1.valuation π ^ (-(D W)) * W.1.valuation π ^ D W :=
        mul_le_mul_left h1 _
    _ = 1 := by rw [← zpow_add₀ h0]; simp

theorem valuation_le_of_val_mul_eq_zero {D : HDiv k L} {f u : L} {W : HPlace k L} {π : L} (hπ : IsUnif W π)
    (hu : W.1.valuation u = W.1.valuation π ^ D W) (h0 : Val W (f * u) 0) :
    ∀ t, IsUnif W t → W.1.valuation f ≤ W.1.valuation t ^ (-(D W - 1)) := by
  intro t ht
  rw [ZeroSetFiniteness.unif_eq ht hπ]
  rw [val_iff_valuation_sub_lt_one, map_zero, sub_zero] at h0
  have h1 := hπ.2 _ h0
  have hne := valuation_ne_zero_of_isUnif₄ hπ
  rw [map_mul, hu] at h1
  have e : W.1.valuation f = W.1.valuation f * W.1.valuation π ^ D W * W.1.valuation π ^ (-(D W)) := by
    rw [mul_assoc, ← zpow_add₀ hne]; simp
  rw [e]
  calc W.1.valuation f * W.1.valuation π ^ D W * W.1.valuation π ^ (-(D W))
      ≤ W.1.valuation π * W.1.valuation π ^ (-(D W)) := mul_le_mul_left h1 _
    _ = W.1.valuation π ^ (-(D W - 1)) := by
      rw [← zpow_one_add₀ hne]; congr 1; ring

theorem order_add_eq_zero_of_val_mul_ne_zero {D : HDiv k L} {f u : L} {W : HPlace k L} {π : L} (hπ : IsUnif W π)
    (hu : W.1.valuation u = W.1.valuation π ^ D W) {c : k} (hc : c ≠ 0) (hv : Val W (f * u) c)
    {E : HDiv k L} (hE : IsDivOf k L f E) : E W + D W = 0 := by
  have h1 : W.1.valuation (f * u) = 1 := by
    rw [val_iff_valuation_sub_lt_one] at hv
    have hc1 := valuation_algebraMap_const_eq_one₉ W hc
    have h2 := Valuation.map_add_eq_of_lt_right W.1.valuation (x := f * u - algebraMap k L c)
      (y := algebraMap k L c) (by rw [hc1]; exact hv)
    rw [sub_add_cancel, hc1] at h2
    exact h2
  rw [map_mul, hE W π hπ, hu, ← zpow_add₀ (valuation_ne_zero_of_isUnif₄ hπ)] at h1
  have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (E W + D W) 0).1 (by rw [h1, zpow_zero])
  have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ 0 (E W + D W)).1 (by rw [h1, zpow_zero])
  omega

end

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem sum_single_one_apply_place (S : Finset (HPlace k L)) (V : HPlace k L) :
    (∑ W ∈ S, Finsupp.single W (1 : ℤ)) V = if V ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  simp [Finset.sum_ite_eq']

theorem deg_sum_single_one_eq_card₆ (hd : ∀ V : HPlace k L, V.deg = 1) (S : Finset (HPlace k L)) :
    HDiv.deg (∑ W ∈ S, Finsupp.single W (1 : ℤ)) = S.card := by
  show degHom k L _ = _
  rw [map_sum]
  simp only [show ∀ W, degHom k L (Finsupp.single W (1 : ℤ)) = 1 from fun W => by
    show HDiv.deg _ = _
    rw [divisor_deg_single₃, hd]; simp]
  simp

variable [IsAlgClosed k]

theorem exists_mem_LSp_prescribed_leading_values (hF : IsFunField k L) (g : ℕ) (hg : IsGenus k L g) (D : HDiv k L)
    (S : Finset (HPlace k L)) (hdeg : 2 * (g : ℤ) - 1 ≤ D.deg - S.card) (u : HPlace k L → L)
    (hu : ∀ W ∈ S, ∃ π, IsUnif W π ∧ W.1.valuation (u W) = W.1.valuation π ^ D W) (v : HPlace k L → k) :
    ∃ f ∈ LSp D, ∀ W ∈ S, Val W (f * u W) (v W) := by
  have hd : ∀ V : HPlace k L, V.deg = 1 := (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1
  have hval : ∀ f ∈ LSp D, ∀ W ∈ S, ∃ c, Val W (f * u W) c := by
    intro f hf W hW
    obtain ⟨π, hπ, hπu⟩ := hu W hW
    exact ZeroSetFiniteness.val_ex hF W (mul_mem_place_of_mem_LSp hf hπ hπu)
  let Φ : LSp D →ₗ[k] (S → k) :=
    { toFun := fun f W => ValueAtPlace₃ W.1 (f.1 * u W.1)
      map_add' := by
        intro f f'
        funext W
        obtain ⟨c, hc⟩ := hval f.1 f.2 W.1 W.2
        obtain ⟨c', hc'⟩ := hval f'.1 f'.2 W.1 W.2
        have h3 := val_add_val hc hc'
        rw [← add_mul] at h3
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [valueAtPlace_eq_of_val h3, valueAtPlace_eq_of_val hc, valueAtPlace_eq_of_val hc']
      map_smul' := by
        intro a f
        funext W
        obtain ⟨c, hc⟩ := hval f.1 f.2 W.1 W.2
        have h3 := val_smul_const₂ a hc
        rw [← smul_mul_assoc] at h3
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [valueAtPlace_eq_of_val h3, valueAtPlace_eq_of_val hc] }
  have hfd := (hg.1 D).1
  set D1 := D - ∑ W ∈ S, Finsupp.single W (1 : ℤ) with hD1
  have hfd1 := (hg.1 D1).1
  have hdeg1 : D1.deg = D.deg - S.card := by
    rw [hD1, divisor_deg_sub₄, deg_sum_single_one_eq_card₆ hd]
  have r0 := PadicSections.K.riemann_roch_large_degree k L hF g hg D (by omega)
  have r1 := PadicSections.K.riemann_roch_large_degree k L hF g hg D1 (by omega)
  have hker : (LinearMap.ker Φ).map (LSp D).subtype ≤ LSp D1 := by
    rintro x ⟨f, hf, rfl⟩
    replace hf : Φ f = 0 := LinearMap.mem_ker.1 hf
    rw [mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    have hfD := mem_riemannRochSpace_iff_inL₃.1 f.2 V t ht
    by_cases hV : V ∈ S
    · obtain ⟨π, hπ, hπu⟩ := hu V hV
      obtain ⟨c, hc⟩ := hval f.1 f.2 V hV
      have hc0 : c = 0 := by
        have := congrFun hf ⟨V, hV⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [valueAtPlace_eq_of_val hc] at this
        exact this
      rw [hc0] at hc
      have := valuation_le_of_val_mul_eq_zero hπ hπu hc t ht
      simp only [Submodule.subtype_apply]
      rw [hD1, Finsupp.sub_apply, sum_single_one_apply_place, if_pos hV]
      exact this
    · simp only [Submodule.subtype_apply]
      rw [hD1, Finsupp.sub_apply, sum_single_one_apply_place, if_neg hV, sub_zero]
      exact hfD
  have hk1 : Module.finrank k (LinearMap.ker Φ) ≤ Module.finrank k (LSp D1) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LSp D).subtype Subtype.val_injective (LinearMap.ker Φ))]
    exact Submodule.finrank_mono hker
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hS : Module.finrank k (S → k) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hr : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hS]
    omega
  obtain ⟨f, hf⟩ : ∃ f, Φ f = fun W => v W.1 := by
    have : (fun W : S => v W.1) ∈ LinearMap.range Φ := by rw [hr]; trivial
    exact this
  refine ⟨f.1, f.2, fun W hW => ?_⟩
  obtain ⟨c, hc⟩ := hval f.1 f.2 W hW
  have := congrFun hf ⟨W, hW⟩
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [valueAtPlace_eq_of_val hc] at this
  rw [← this]
  exact hc

end

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]

theorem exists_valuation_eq_unif_zpow (hF : IsFunField k L) (W : HPlace k L) (n : ℤ) :
    ∃ u : L, ∃ π, IsUnif W π ∧ W.1.valuation u = W.1.valuation π ^ n := by
  obtain ⟨π, hπ⟩ := ZeroSetFiniteness.unif_ex hF W
  exact ⟨π ^ n, π, hπ, map_zpow₀ _ _ _⟩

theorem hdiv_eq_zero_of_nonneg_of_deg_eq_zero (hd : ∀ V : HPlace k L, V.deg = 1) {D : HDiv k L} (h0 : 0 ≤ D) (h : D.deg = 0) : D = 0 := by
  have hs : HDiv.deg D = ∑ V ∈ D.support, D V := by
    unfold HDiv.deg Finsupp.sum
    apply Finset.sum_congr rfl
    intro V _
    simp [hd]
  rw [hs] at h
  have hnn : ∀ V ∈ D.support, 0 ≤ D V := fun V _ => Finsupp.le_def.1 h0 V
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  ext V
  by_cases hV : V ∈ D.support
  · simpa using this V hV
  · simpa using Finsupp.notMem_support_iff.1 hV

theorem exists_generator_LSp_of_genus_zero (hF : IsFunField k L) (hg0 : IsGenus k L 0) (D : HDiv k L) (hD : D.deg = 0) :
    ∃ φ ∈ LSp D, φ ≠ 0 ∧ (∀ ψ ∈ LSp D, ∃ c : k, ψ = c • φ) ∧ ∀ E, IsDivOf k L φ E → E + D = 0 := by
  obtain ⟨-, hu, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base k L hF
  have hg0' : IsGenus k L ((0 : ℕ) : ℤ) := by simpa using hg0
  have r := PadicSections.K.riemann_roch_large_degree k L hF 0 hg0' D (by rw [hD]; norm_num)
  rw [hD] at r
  have hfd := (hg0.1 D).1
  have h1 : Module.finrank k (LSp D) = 1 := by omega
  obtain ⟨φ, hφ0, hφ⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨φ.1, φ.2, fun h => hφ0 (Subtype.ext h), fun ψ hψ => ?_, fun E hE => ?_⟩
  · obtain ⟨c, hc⟩ := hφ ⟨ψ, hψ⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · have hpos := (mem_riemannRochSpace_iff_nonneg hu hE).1 (mem_riemannRochSpace_iff_inL₃.1 φ.2)
    have hdE : HDiv.deg E = 0 := PadicSections.K.deg_principal_eq_zero k L hF E ⟨φ.1, fun h => hφ0 (Subtype.ext h), hE⟩
    exact hdiv_eq_zero_of_nonneg_of_deg_eq_zero hd hpos (by rw [divisor_deg_add₄, hdE, hD]; rfl)

end
end PadicSections.G.LocalCurveModels.X
