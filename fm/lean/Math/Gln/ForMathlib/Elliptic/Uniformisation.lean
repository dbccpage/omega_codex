import Gln.ForMathlib.Elliptic.WeierstrassFunction
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Real Filter Topology

namespace Modular

noncomputable def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := LinearIndependent.pair_iff.2 fun s t h => by
    have ht : t = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
    simpa [ht] using h

noncomputable def latticePoint (τ : ℍ) : (Fin 2 → ℤ) →+ ℂ :=
  .mk' (fun v => v 0 - v 1 * (τ : ℂ)) fun v w => by
    push_cast [Pi.add_apply]
    ring

@[simp] theorem latticePoint_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    latticePoint τ v = v 0 - v 1 * (τ : ℂ) := rfl

theorem latticePoint_injective (τ : ℍ) : Function.Injective (latticePoint τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  have second : v 1 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
  simpa [funext_iff, second] using h

theorem mem_periodPair_lattice {τ : ℍ} {z : ℂ} :
    z ∈ (periodPair τ).lattice ↔ ∃ v, latticePoint τ v = z := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, n, h⟩ => ⟨![m, -n], by simpa [periodPair] using h⟩,
    fun ⟨v, h⟩ => ⟨v 0, -v 1, by simpa [periodPair, sub_eq_add_neg] using h⟩⟩

theorem periodPair_G {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (periodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let e : (Fin 2 → ℤ) ≃ (periodPair τ).lattice :=
    (finTwoArrowEquiv ℤ).trans <| (Equiv.prodComm ℤ ℤ).trans (periodPair τ).latticeEquivProd.symm
  have e_apply (v : Fin 2 → ℤ) : (e v : ℂ) = v 1 * 1 + v 0 * τ :=
    (periodPair τ).latticeEquiv_symm_apply (v 1, v 0)
  calc (periodPair τ).G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
        simp [PeriodPair.G, ← e.tsum_eq, e_apply, EisensteinSeries.eisSummand, add_comm]
    _ = 2 * riemannZeta k * (1 / 2 * eisensteinSeries (N := 1) 0 k τ) := by
        rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
        ring

theorem _root_.riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel
  have euler := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at euler
  linear_combination euler

end Modular

namespace WeierstrassCurve

open PeriodPair

variable (W : WeierstrassCurve ℂ) (L : PeriodPair) {z w : ℂ}

def IsPeriodPair : Prop := L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def uniformisingX (z : ℂ) : ℂ := ℘[L] z - W.b₂ / 12

noncomputable def uniformisingY (z : ℂ) : ℂ := (℘'[L] z - W.a₁ * W.uniformisingX L z - W.a₃) / 2

theorem hasDerivAt_uniformisingX (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingX L)
    (2 * W.uniformisingY L z + W.a₁ * W.uniformisingX L z + W.a₃) z :=
  ((L.hasDerivAt_weierstrassP hz).sub_const _).congr_deriv (by grind [uniformisingY])

namespace IsPeriodPair

variable {W L} (h : W.IsPeriodPair L)
include h

theorem equation_iff (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * (x + W.b₂ / 12) ^ 3 - L.g₂ * (x + W.b₂ / 12) - L.g₃ := by
  rw [Affine.equation_iff, h.1, h.2]
  simp only [c₄, c₆, b₂, b₄, b₆]
  exact ⟨fun hxy => by linear_combination 4 * hxy, fun hxy => by linear_combination hxy / 4⟩

theorem hasDerivAt_uniformisingY (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingY L)
    (3 * W.uniformisingX L z ^ 2 + 2 * W.a₂ * W.uniformisingX L z + W.a₄ -
      W.a₁ * W.uniformisingY L z) z := by
  have dx := (W.hasDerivAt_uniformisingX L hz).const_mul W.a₁
  refine ((((L.hasDerivAt_derivWeierstrassP hz).sub dx).sub_const _).div_const 2).congr_deriv ?_
  simp only [h.1, uniformisingX, c₄, b₂, b₄]
  ring

variable [W.IsElliptic]

theorem nonsingular (hz : z ∉ L.lattice) :
    W.toAffine.Nonsingular (W.uniformisingX L z) (W.uniformisingY L z) := by
  rw [← Affine.equation_iff_nonsingular, h.equation_iff, uniformisingY, uniformisingX]
  linear_combination L.derivWeierstrassP_sq z hz

open Classical in
noncomputable def point (z : ℂ) : W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (h.nonsingular hz)

theorem point_of_notMem (hz : z ∉ L.lattice) : h.point z = .some _ _ (h.nonsingular hz) :=
  dif_neg hz

theorem point_eq_zero_iff : h.point z = 0 ↔ z ∈ L.lattice := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, Affine.Point.some_ne_zero]

theorem point_add_of_mem (z : ℂ) (hw : w ∈ L.lattice) : h.point (z + w) = h.point z := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, uniformisingX, uniformisingY,
    L.lattice.add_mem_iff_left hw, L.weierstrassP_add_coe z ⟨w, hw⟩,
    L.derivWeierstrassP_add_coe z ⟨w, hw⟩]

theorem point_surjective : Function.Surjective h.point := by
  rintro (_ | ⟨x, y, hxy⟩)
  · exact ⟨0, h.point_eq_zero_iff.2 (zero_mem _)⟩
  · obtain ⟨z, hz, hx, hy⟩ := L.exists_weierstrassP_eq_and_deriv_eq ((h.equation_iff x y).1 hxy.1)
    refine ⟨z, ?_⟩
    simp only [h.point_of_notMem hz, Affine.Point.some.injEq, uniformisingY, uniformisingX, hx, hy]
    constructor <;> ring

theorem eventually_point_add_add_point_sub_eq {L' : PeriodPair} (h' : W.IsPeriodPair L')
    (hz : z ∉ L.lattice) (hw : w ∉ L'.lattice) (ne : ℘[L] z ≠ ℘[L'] w) :
    ∀ᶠ t in 𝓝 0, h.point (z + t) + h'.point (w - t) = h.point z + h'.point w := by
  let x₁ t := W.uniformisingX L (z + t)
  let y₁ t := W.uniformisingY L (z + t)
  let x₂ t := W.uniformisingX L' (w - t)
  let y₂ t := W.uniformisingY L' (w - t)
  let m t := (y₁ t - y₂ t) / (x₁ t - x₂ t)
  let x₃ t := m t ^ 2 + W.a₁ * m t - W.a₂ - x₁ t - x₂ t
  let y₃ t := m t * (x₃ t - x₁ t) + y₁ t
  have chord : ∀ᶠ t in 𝓝 0, z + t ∉ L.lattice ∧ w - t ∉ L'.lattice ∧
      ℘[L] (z + t) ≠ ℘[L'] (w - t) := by
    have off {L : PeriodPair} {f : ℂ → ℂ} (hf : Continuous f) (start : f 0 ∉ L.lattice) :
        ∀ᶠ t in 𝓝 0, f t ∉ L.lattice :=
      (L.isClosed_lattice.preimage hf).isOpen_compl.eventually_mem start
    have analytic : AnalyticAt ℂ (fun t ↦ ℘[L] (z + t) - ℘[L'] (w - t)) 0 := by
      fun_prop (disch := simpa)
    refine (off (by fun_prop) (by simpa)).and ((off (by fun_prop) (by simpa)).and ?_)
    simpa [sub_eq_zero, ne] using analytic.continuousAt.eventually_ne (y := 0)
  obtain ⟨r, r_pos, chord⟩ := Metric.eventually_nhds_iff_ball.1 chord
  have velocity (t) (ht : t ∈ Metric.ball 0 r) : HasDerivAt (fun t ↦ (x₃ t, y₃ t)) 0 t := by
    obtain ⟨h₁, h₂, ne⟩ := chord t ht
    replace ne : x₁ t - x₂ t ≠ 0 := by simpa [x₁, x₂, uniformisingX, sub_eq_zero]
    have eq₁ := (Affine.equation_iff ..).1 (h.nonsingular h₁).1
    have eq₂ := (Affine.equation_iff ..).1 (h'.nonsingular h₂).1
    have dx₁ := (W.hasDerivAt_uniformisingX L h₁).comp_const_add
    have dy₁ := (h.hasDerivAt_uniformisingY h₁).comp_const_add
    have dx₂ := (W.hasDerivAt_uniformisingX L' h₂).comp_const_sub
    have dy₂ := (h'.hasDerivAt_uniformisingY h₂).comp_const_sub
    have dm : HasDerivAt m (x₁ t - x₂ t) t :=
      ((dy₁.fun_sub dy₂).fun_div (dx₁.fun_sub dx₂) ne).congr_deriv <|
        div_eq_of_eq_mul (pow_ne_zero 2 ne) (by linear_combination 2 * (eq₂ - eq₁))
    have dx₃ : HasDerivAt x₃ 0 t :=
      (((((dm.fun_pow 2).add (dm.const_mul _)).sub_const _).sub dx₁).sub dx₂).congr_deriv (by grind)
    have dy₃ : HasDerivAt y₃ 0 t := ((dm.fun_mul (dx₃.fun_sub dx₁)).add dy₁).congr_deriv <| by
      simp only [x₃, m]
      field_simp
      linear_combination eq₂ - eq₁
    exact dx₃.prodMk dy₃
  filter_upwards [Metric.ball_mem_nhds 0 r_pos] with t ht
  have rest : (x₃ t, y₃ t) = (x₃ 0, y₃ 0) :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
      (fun t ht ↦ (velocity t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (velocity t ht).deriv) ht (Metric.mem_ball_self r_pos)
  obtain ⟨h₁, h₂, ne'⟩ := chord t ht
  simp (disch := simpa [uniformisingX]) only [point_of_notMem, Affine.Point.add_of_X_ne',
    Affine.slope_of_X_ne, neg_inj, Affine.Point.some.injEq]
  simpa [x₃, y₃, m, x₁, y₁, x₂, y₂] using rest

theorem point_add_sub_point_eq {u v : ℂ} (hu : u ∉ L.lattice ∧ u + w ∉ L.lattice)
    (hv : v ∉ L.lattice ∧ v + w ∉ L.lattice) :
    h.point (u + w) - h.point u = h.point (v + w) - h.point v := by
  let f (u : ℂ) := h.point (u + w) - h.point u
  have near (u) (hu : u ∉ L.lattice ∧ u + w ∉ L.lattice) : ∀ᶠ u' in 𝓝 u, f u = f u' := by
    obtain ⟨z, hz, ne, ne'⟩ : ∃ z ∉ L.lattice, ℘[L] u ≠ ℘[L] z ∧ ℘[L] (u + w) ≠ ℘[L] z := by
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset {℘[L] u, ℘[L] (u + w)}
      grind [L.exists_weierstrassP_eq x]
    rw [← map_add_left_nhds_zero, eventually_map]
    filter_upwards [h.eventually_point_add_add_point_sub_eq h hu.1 hz ne,
      h.eventually_point_add_add_point_sub_eq h hu.2 hz ne'] with t left right
    simp only [f, add_right_comm u t]
    linear_combination (norm := abel) left - right
  exact (L.isPreconnected_notMem_lattice w).induction₂ (f · = f ·)
    (fun u hu ↦ (near u hu).filter_mono nhdsWithin_le_nhds) (by grind) (by grind) hu hv

theorem point_sub_of_ne (ne_zero : h.point z ≠ 0) (ne : h.point z ≠ h.point w) :
    h.point (z - w) = h.point z - h.point w := by
  by_cases hw : w ∈ L.lattice
  · simpa [h.point_eq_zero_iff.2 hw] using (h.point_add_of_mem (z - w) hw).symm
  obtain ⟨v, hv⟩ : ∃ v, h.point (v + (z - w)) = h.point z - h.point w :=
    h.point_surjective.comp (add_right_surjective (z - w)) _
  suffices mem : v ∈ L.lattice by rw [← hv, add_comm, h.point_add_of_mem _ mem]
  by_contra off
  have off' : v + (z - w) ∉ L.lattice := by rwa [← h.point_eq_zero_iff, hv, sub_eq_zero]
  have same : h.point (v + (z - w)) - h.point v = h.point (w + (z - w)) - h.point w :=
    h.point_add_sub_point_eq ⟨off, off'⟩ ⟨hw, by simpa [← h.point_eq_zero_iff]⟩
  have zero : h.point v = 0 := by simpa [hv] using same
  exact off (h.point_eq_zero_iff.1 zero)

theorem point_add (z w : ℂ) : h.point (z + w) = h.point z + h.point w := by
  have : Infinite W.toAffine.Point := .of_surjective (·.xRep 0) fun x ↦ by
    obtain ⟨t, ht, hx⟩ := L.exists_weierstrassP_eq (x + W.b₂ / 12)
    exact ⟨h.point t, by simp [h.point_of_notMem ht, uniformisingX, hx]⟩
  obtain ⟨P, general⟩ :=
    Infinite.exists_notMem_finset {0, h.point z, h.point (z + w), h.point z + h.point w}
  obtain ⟨t, rfl⟩ := h.point_surjective P
  have first : h.point (t - z) = h.point t - h.point z := h.point_sub_of_ne (by grind) (by grind)
  refine sub_right_injective (b := h.point t) ?_
  calc h.point t - h.point (z + w) = h.point (t - z - w) := by
        rw [sub_sub, h.point_sub_of_ne] <;> grind
    _ = h.point t - (h.point z + h.point w) := by rw [h.point_sub_of_ne] <;> grind

theorem lattice_eq {L' : PeriodPair} (h' : W.IsPeriodPair L') : L.lattice = L'.lattice := by
  let φ := AddMonoidHom.mk' h.point h.point_add
  let φ' := AddMonoidHom.mk' h'.point h'.point_add
  obtain ⟨z, hz, zero⟩ := L.exists_weierstrassP_eq 0
  obtain ⟨w, hw, one⟩ := L'.exists_weierstrassP_eq 1
  have near : ∀ᶠ t in 𝓝 0, φ t = φ' t := by
    filter_upwards [h.eventually_point_add_add_point_sub_eq h' hz hw (by simp [zero, one])]
      with t (euler : φ (z + t) + φ' (w - t) = φ z + φ' w)
    rw [map_add, map_sub] at euler
    linear_combination (norm := abel) euler
  have isOpen := (φ.eqLocus φ').isOpen_of_mem_nhds near
  have agree : ∀ z, h.point z = h'.point z := Set.eq_univ_iff_forall.1 <|
    IsClopen.eq_univ ⟨AddSubgroup.isClosed_of_isOpen _ isOpen, isOpen⟩ ⟨0, zero_mem (φ.eqLocus φ')⟩
  ext z
  rw [← h.point_eq_zero_iff, ← h'.point_eq_zero_iff, agree]

end IsPeriodPair

open Modular in
theorem exists_isPeriodPair (τ : ℍ) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * W.c₄ = E₄ τ)
    (h₆ : d ^ 6 * W.c₆ = E₆ τ) :
    ∃ L, W.IsPeriodPair L ∧ ∀ z, 2 * π * d * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
  have ne : 2 * π * d ≠ 0 := by simpa
  obtain ⟨L, hL⟩ := (periodPair τ).exists_mul_mem_iff ne
  refine ⟨L, ⟨?_, ?_⟩, hL⟩
  · rw [g₂, G_eq_div_of_mul_mem_iff ne hL, periodPair_G (by norm_num), ← h₄, Nat.cast_ofNat,
      riemannZeta_four]
    field
  · rw [g₃, G_eq_div_of_mul_mem_iff ne hL, periodPair_G (by norm_num), ← h₆, Nat.cast_ofNat,
      riemannZeta_six]
    field

end WeierstrassCurve

namespace Modular

variable (τ : ℍ)

noncomputable def weierstrassCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -E₄ τ / 48, -E₆ τ / 864⟩

@[simp] theorem weierstrassCurve_c₄ : (weierstrassCurve τ).c₄ = E₄ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

@[simp] theorem weierstrassCurve_c₆ : (weierstrassCurve τ).c₆ = E₆ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₆]

@[simp] theorem weierstrassCurve_Δ : (weierstrassCurve τ).Δ = discriminant τ := by
  grind [discriminant_eq_E₄_cube_sub_E₆_sq, (weierstrassCurve τ).c_relation, weierstrassCurve_c₄,
    weierstrassCurve_c₆]

instance : (weierstrassCurve τ).IsElliptic := ⟨by simp [discriminant_ne_zero]⟩

end Modular
