import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.LinearDichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.CosetMean
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.KernelHomology.FoxVectors

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix AbsoluteGrothendieck.SecondMomentDistributions Finset PowerSeries
open scoped Classical MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Nat
variable {p : ℕ} [hp : Fact p.Prime] {U : Type} [Group U] {ψ : Pt p U} {g : U → ℂ_[p]}
theorem cocycle_conj_of_mem_ker (hg : ∀ a b, g (a * b) = g a + ψ a * g b) {o : U} (m : ψ o = 1) (w : U) : g (w⁻¹ * o * w) = ψ w⁻¹ * g o := by
  have := hg w⁻¹ w
  rw [inv_mul_cancel, twistedCocycle_one hg] at this
  rw [mul_assoc, hg, hg, m]
  linear_combination -this
theorem exists_ker_cocycle_eq_neg_mul (hg : ∀ a b, g (a * b) = g a + ψ a * g b) {m : ℕ} {a : U} (h : ψ a ^ m = 1) (n : ψ a ≠ 1) {z : ℂ_[p]} (e : ∃ o : ψ.ker, g o = (ψ a - 1) * z) : ∃ o : ψ.ker, g o = -m * z := by
  let G : AddSubmonoid ℂ_[p] := ⟨⟨{t | ∃ o : ψ.ker, g o = t}, fun ⟨o, u⟩ ⟨o', w⟩ => ⟨o * o', by rw [Subgroup.coe_mul, hg, o.2, one_mul, u, w]⟩⟩, 1, twistedCocycle_one hg⟩
  have : ∀ j, (ψ a ^ j - 1) * z ∈ G := fun j => by
    induction j with
    | zero => simp
    | succ j i =>
      obtain ⟨o, u⟩ := i
      convert G.add_mem e ⟨⟨a⁻¹⁻¹ * o * a⁻¹, ψ.normal_ker.conj_mem' _ o.2 _⟩, cocycle_conj_of_mem_ker hg o.2 _⟩ using 1
      rw [inv_inv, u]; ring
  convert G.sum_mem (t := range m) fun j _ => this j using 1
  rw [← sum_mul, sum_sub_distrib, (mul_eq_zero.1 ((mul_geom_sum _ m).trans (by rw [h, sub_self]))).resolve_left (sub_ne_zero.2 n)]
  simp [G]
theorem exists_ker_cocycle_eq_sq_mul_sub (hg : ∀ a b, g (a * b) = g a + ψ a * g b) {m : ℕ} (h : ∀ a, ψ a ^ m = 1) {a b : U} (n : ψ a ≠ 1) (n' : ψ b ≠ 1) {σ σ' : ℂ_[p]} (e : g a = σ * (ψ a - 1)) (e' : g b = σ' * (ψ b - 1)) :
    ∃ o : ψ.ker, g o = (m * m : ℕ) * (σ - σ') := by
  have w : ψ (b * a * (a * b)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ψ b), ← map_mul, ← map_mul]; simp
  have := hg (b * a * (a * b)⁻¹) (a * b)
  rw [inv_mul_cancel_right, w, hg, hg a, e, e'] at this
  obtain ⟨o, u⟩ := exists_ker_cocycle_eq_neg_mul hg (h a) n (z := (ψ b - 1) * (σ - σ')) ⟨⟨_, w⟩, by linear_combination -this⟩
  exact (exists_ker_cocycle_eq_neg_mul hg (h b) n' (z := -m * (σ - σ')) ⟨o, by rw [u]; ring⟩).imp fun o u => by rw [u]; push_cast; ring
theorem powerSeries_rescale_smul (a c : ℂ_[p]) (f : ℂ_[p]⟦X⟧) : rescale a (c • f) = c • rescale a f := PowerSeries.ext fun n => by simp [coeff_rescale, mul_left_comm]
def xeR (hg : ∀ a b, g (a * b) = g a + ψ a * g b) (ω : Pt p U) : U →* Module.End ℂ_[p] ℂ_[p]⟦X⟧ where
  toFun a := ⟨⟨fun f => ω a • (rescaledExpSeries (g a) * rescale (ψ a) f), fun _ _ => by simp [mul_add]⟩, fun c f => by dsimp only; rw [powerSeries_rescale_smul, mul_smul_comm, smul_comm]; rfl⟩
  map_one' := LinearMap.ext fun f => by simp [twistedCocycle_one hg, rescaledExpSeries_zero, -rescale_zero]
  map_mul' a b := LinearMap.ext fun f => by
    show ω (a * b) • (rescaledExpSeries (g (a * b)) * rescale (ψ (a * b)) f) = ω a • (rescaledExpSeries (g a) * rescale (ψ a) (ω b • (rescaledExpSeries (g b) * rescale (ψ b) f)))
    rw [hg, rescaledExpSeries, ← exp_mul_exp_eq_exp_add, powerSeries_rescale_smul, map_mul (rescale _), rescale_rescale, rescale_rescale, map_mul ψ, map_mul ω, mul_comm (g b), mul_comm (ψ b), mul_smul_comm, smul_smul, mul_assoc]
theorem series_action_apply_eq_smul_rescaledExpSeries (hg : ∀ a b, g (a * b) = g a + ψ a * g b) (ω : Pt p U) (a f) : xeR hg ω a f = ω a • (rescaledExpSeries (g a) * rescale (ψ a) f) := rfl
theorem average_cosets_coeff_rescaledExpSeries [TopologicalSpace U] [IsTopologicalGroup U] [Fintype (U ⧸ ψ.ker)] (o : IsOpen (ψ.ker : Set U)) (hg : ∀ a b, g (a * b) = g a + ψ a * g b) {χ : Pt p U} (hχ : χ * ψ = 1) (n : ℕ)
    {β : ψ.ker → ℂ_[p]⟦X⟧} (cβ : Continuous β) (hβ : ∀ a b, β (a * b) = β a + rescaledExpSeries (g a) * β b) : ∃ B : U → ℂ_[p]⟦X⟧, IsTensorCocycle (fun _ : Fin (n + 1) => ψ) (fun _ => g) (χ ^ (n + 1)) (fun a S => (#S)! * coeff #S (B a)) ∧
      ∀ (k : U) (m : ψ k = 1) (s : ℂ_[p]), g k = 0 → coeff n (rescaledExpSeries s * B k) = (Fintype.card (U ⧸ ψ.ker) : ℂ_[p])⁻¹ *
        ∑ q : U ⧸ ψ.ker, χ q.out * coeff n (rescaledExpSeries (χ q.out * (s + g q.out)) * β ⟨q.out⁻¹ * k * q.out, ψ.normal_ker.conj_mem' _ m _⟩) := by
  have := QuotientGroup.discreteTopology o
  have c1 : ∀ a, χ a * ψ a = 1 := DFunLike.congr_fun hχ
  let r : U → ψ.ker := fun a => ⟨a * ((a⁻¹ : U) : U ⧸ ψ.ker).out, by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((a⁻¹ : U) : U ⧸ ψ.ker)).symm⟩
  have cr : Continuous r := (continuous_id.mul (continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp continuous_inv))).subtype_mk _
  have mr : ∀ (y : ψ.ker) a, r (y * a) = y * r a := fun y a => Subtype.ext (by
    show y.1 * a * _ = y.1 * (a * _)
    rw [_root_.mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (inv_mem y.2), mul_assoc])
  have hr : ∀ (y : ψ.ker) a, (β ∘ r) (y * a) = β y + xeR hg (χ ^ (n + 1)) y ((β ∘ r) a) := fun y a => by
    have : χ y = 1 := by simpa [show ψ y = 1 from y.2] using c1 y
    simp [series_action_apply_eq_smul_rescaledExpSeries, mr, hβ, this, show ψ y = 1 from y.2]
  refine ⟨crT ψ.ker (xeR hg (χ ^ (n + 1))) (β ∘ r), ⟨continuous_pi fun S => continuous_const.mul ((continuous_powerSeries_coeff _).comp ?_), fun a b => funext fun S => ?_⟩, fun k m s k0 => ?_⟩
  · refine Continuous.congr ?_ fun a => (cosetMean_apply _ _ _ a).symm
    refine continuous_powerSeries_of_coeff fun j => ?_
    simp only [map_smul, map_sum, series_action_apply_eq_smul_rescaledExpSeries, smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul ((continuous_powerSeries_coeff j).comp (continuous_const.mul (continuous_powerSeries_of_coeff fun i => ?_))))
    simp only [coeff_rescale]
    exact continuous_const.mul ((continuous_powerSeries_coeff i).comp (((cβ.comp cr).comp (continuous_const_mul _)).sub continuous_const))
  · rw [Pi.add_apply]
    beta_reduce
    rw [cosetMean_mul (fun u m => ⟨_, hr ⟨u, m⟩⟩), map_add, mul_add, tv, add_right_inj, series_action_apply_eq_smul_rescaledExpSeries, map_smul, smul_eq_mul, mul_left_comm, ← sum_powerset_factorial_coeff_rescaledExpSeries, mul_sum]
    exact sum_congr rfl fun J _ => by rw [coeff_rescale, prod_const (b := ψ a)]; ring
  · rw [cosetMean_apply, mul_smul_comm, map_smul, mul_sum, map_sum, smul_eq_mul]
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    have e := hr ⟨q.out⁻¹ * k * q.out, ψ.normal_ker.conj_mem' _ m _⟩ q.out⁻¹
    rw [mul_inv_cancel_right] at e
    rw [e, series_action_apply_eq_smul_rescaledExpSeries, series_action_apply_eq_smul_rescaledExpSeries]
    dsimp only
    have u : ψ (q.out⁻¹ * k * q.out) = 1 := ψ.normal_ker.conj_mem' _ m _
    have u' : χ (q.out⁻¹ * k * q.out) = 1 := by simpa only [u, mul_one] using c1 (q.out⁻¹ * k * q.out)
    rw [cocycle_conj_of_mem_ker hg m, k0, mul_zero, u, MonoidHom.pow_apply _ _ (_ * _), u', one_pow, one_smul, rescale_one, rescaledExpSeries_zero, one_mul, RingHom.id_apply, add_sub_cancel_right,
      mul_smul_comm, ← mul_assoc, exp_mul_exp_eq_exp_add, show rescale (s + g q.out) (exp ℂ_[p]) = rescale (ψ q.out) (rescaledExpSeries (χ q.out * (s + g q.out))) by rw [rescale_rescale, mul_right_comm, c1, one_mul],
      ← map_mul, map_smul, coeff_rescale, MonoidHom.pow_apply, smul_eq_mul, ← mul_assoc, pow_succ', mul_assoc (χ _), ← mul_pow, c1, one_pow, mul_one]
theorem cocycleLineStatement_of_nodalFibres (_ : LineDenseInHull) : CocycleLineStatement := by
  intro p _ Y U τ ψ lc g y s oU hτ nz sb gB lm χ hχ c mc
  obtain rfl | ⟨t₀, m₀⟩ := τ.eq_empty_or_nonempty
  · simp
  obtain ⟨_, x₀, ω₀, u₀⟩ := universalStatement_holds p Y.Q _ _ _ MulAut.conj.range Y.odd (C.proP_surfaceGroup Y) Y.sf le_rfl (by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) U oU
  have ub := ub_of_uv (C.proP_surfaceGroup Y) u₀
  have := ub.1
  have o : IsOpen (ψ.ker : Set U) := IsLocallyConstant.isOpen_fiber lc 1
  obtain ⟨h, x, ω, u⟩ := universalStatement_holds p U _ _ _ MulAut.conj.range Y.odd ub.2.2.1 u₀.2.1 le_rfl (by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) ψ.ker o
  have := ψ.ker.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (U ⧸ ψ.ker)
  obtain ⟨d, hd⟩ := ub.2.2.1 ψ.ker o inferInstance
  have pw : ∀ a, ψ a ^ p ^ d = 1 := fun a => by rw [← hd, ← map_pow]; exact ψ.ker.pow_index_mem a
  obtain ⟨cg, hg⟩ := mem_Zc_iff_continuous_cocycle.1 sb.1
  have c1 : ∀ a, χ a * ψ a = 1 := DFunLike.congr_fun hχ
  have c2 : ∀ a, ψ a⁻¹ = χ a := fun a => by rw [← one_mul (ψ a⁻¹), ← c1 a, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have k1 : ∀ t : τ, ψ t.1.2 = 1 := fun t => congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits (hτ _ t.2).2)
  have k0 : ∀ t : τ, g t.1.2 = 0 := fun t => by rw [sb.2 _ t.2 _ (hτ _ t.2).1, k1, sub_self, mul_zero]
  choose a a1 a2 using fun t : τ => SetLike.not_le_iff_exists.1 (nz _ t.2)
  have n1 : ψ ≠ 1 := fun e => a2 ⟨t₀, m₀⟩ (by simp [e])
  choose υ hυ using fun j : (U ⧸ ψ.ker) × τ => exists_ker_cocycle_eq_sq_mul_sub hg pw (a := j.1.out⁻¹ * a j.2 * j.1.out) (σ := χ j.1.out * (s j.2.1.1 + g j.1.out)) (σ' := s t₀.1)
    (by rw [map_mul, map_mul, mul_right_comm, c2, c1, one_mul]; exact a2 _) (a2 ⟨t₀, m₀⟩) (by
      have := hg j.1.out⁻¹ j.1.out
      rw [inv_mul_cancel, twistedCocycle_one hg, c2] at this
      rw [map_mul, map_mul, mul_right_comm (ψ _), c2, c1, one_mul, mul_assoc _ (a _), hg, hg, c2, sb.2 _ j.2.2 _ (a1 _)]
      linear_combination -this) (sb.2 _ m₀ _ (a1 ⟨t₀, m₀⟩))
  have N0 : p ^ d * p ^ d ≠ 0 := by simp [(Fact.out : p.Prime).ne_zero]
  have cd : (Fintype.card (U ⧸ ψ.ker) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have rs : ∀ {θ : Pt p U} {c}, c ∈ ContinuousTwistedCocycles θ → (∀ o : ψ.ker, θ o = 1) → c ∘ Subtype.val ∈ ContinuousTwistedCocycles (1 : Pt p ψ.ker) := fun m k =>
    mem_cocycles_one_iff_continuous_additive.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp continuous_subtype_val, fun a b => ((mem_Zc_iff_continuous_cocycle.1 m).2 _ _).trans (by rw [k, one_mul]; rfl)⟩
  have g0 : g ∘ (Subtype.val : ψ.ker → U) ≠ 0 := fun e => gB (mem_coboundaries_of_vanish_on_ker n1 sb.1 le_rfl fun y m => congrFun e ⟨y, m⟩)
  refine (sum_cocycle_eq_zero_or_mem_padic_line Y.odd ub.2.2.1 u univ (fun j : (U ⧸ ψ.ker) × τ => ⟨j.1.out⁻¹ * j.2.1.2 * j.1.out, ψ.normal_ker.conj_mem' _ (k1 _) _⟩) υ (fun j => y j.2 * χ j.1.out) N0 (rs sb.1 fun o => o.2) (fun β cβ hβ => ?_) g0).elim (fun H => ?_) fun ⟨z, H⟩ => ?_
  rotate_left
  · have := H _ (rs mc fun o => by simpa [show ψ o = 1 from o.2] using c1 o)
    have e : ∀ (q : U) (t : τ), y t * χ q * c (q⁻¹ * t.1.2 * q) = y t * c t.1.2 := fun q t => by
      rw [cocycle_conj_of_mem_ker (mem_Zc_iff_continuous_cocycle.1 mc).2 (by simpa [k1] using c1 t.1.2), mul_assoc, ← mul_assoc (χ q), ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp only [Fintype.sum_prod_type, Function.comp_apply, e, sum_const, nsmul_eq_mul, card_univ] at this
    rw [← sum_coe_sort]
    exact (mul_eq_zero.1 this).resolve_left cd
  · obtain ⟨o, n⟩ := Function.ne_iff.1 g0
    refine absurd (MonoidHom.ext fun w => ?_) n1
    obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 (H o)
    obtain ⟨b', e'⟩ := Submodule.mem_span_singleton.1 (H ⟨w⁻¹⁻¹ * o * w⁻¹, ψ.normal_ker.conj_mem' _ o.2 _⟩)
    replace e' := e'.trans (cocycle_conj_of_mem_ker hg o.2 w⁻¹)
    have b0 : b ≠ 0 := fun k => n (by rw [← e, k, zero_smul]; rfl)
    have : ψ w = algebraMap ℚ_[p] ℂ_[p] (b' / b) := mul_right_cancel₀ n (by
      rw [inv_inv] at e'
      rw [← Algebra.smul_def, ← e, smul_smul, div_mul_cancel₀ _ b0, e', e]; rfl)
    rw [this, padic_eq_one_of_pow_prime_pow_eq_one (a := b' / b) Y.odd d ((algebraMap ℚ_[p] ℂ_[p]).injective (by rw [map_pow, ← this, pw, map_one])), map_one]; rfl
  · have : ∑ j : (U ⧸ ψ.ker) × τ, (y j.2 * χ j.1.out) • (rescaledExpSeries (χ j.1.out * (s j.2.1.1 + g j.1.out)) * β ⟨j.1.out⁻¹ * j.2.1.2 * j.1.out, ψ.normal_ker.conj_mem' _ (k1 _) _⟩) = 0 := PowerSeries.ext fun n => by
      obtain ⟨B, zB, hB⟩ := average_cosets_coeff_rescaledExpSeries o hg hχ n cβ hβ
      have := lm (n + 1) _ _ (by rw [prod_const, card_fin, ← mul_pow, hχ, one_pow]) zB
      simp only [sum_powerset_factorial_coeff_rescaledExpSeries, card_erase_of_mem (mem_univ _), card_fin, Nat.add_sub_cancel, sum_const, nsmul_eq_mul, mul_left_comm _ (n ! : ℂ_[p]), ← mul_sum] at this
      replace this := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero))).resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero)
      rw [← sum_coe_sort, sum_congr rfl fun t _ => by rw [hB _ (k1 t) _ (k0 t), mul_left_comm], ← mul_sum, mul_eq_zero, or_iff_right (inv_ne_zero cd)] at this
      rw [map_sum, map_zero, ← this, Fintype.sum_prod_type_right]
      exact sum_congr rfl fun t _ => by rw [mul_sum]; exact sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul, mul_assoc]
    rw [← mul_zero (rescaledExpSeries (-s t₀.1)), ← this, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, exp_mul_exp_eq_exp_add, Function.comp_apply, hυ, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N0), neg_add_eq_sub]
end ProPGrothendieck.SO.X
