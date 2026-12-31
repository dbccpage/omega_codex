import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.KoszulExtension
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Period
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
set_option linter.unusedSectionVars false
open scoped Topology Classical
namespace ArtinAllFields.Cx.BruhatCochains
open Filter Kron.EulerLocalisation Lc
open Kron (IsTest IsDist kuhn)
variable {F R : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing R] (β : Fˣ →* R)

def tail (x : F) : R := if h : x = 0 then 0 else β (.mk0 x h)

@[simp] theorem tail_unit (a : Fˣ) : tail β a = β a := by simp [tail]
@[simp] theorem tail_zero : tail β 0 = 0 := dif_pos rfl

theorem tail_mul (a : Fˣ) (x : F) : tail β (a * x) = β a * tail β x := by
  obtain rfl | ⟨u, rfl⟩ := GroupWithZero.eq_zero_or_unit x
  · simp
  · rw [← Units.val_mul, tail_unit, tail_unit, map_mul]

def Line : Submodule R ((F → R) × R) where
  carrier := {w | IsLocallyConstant w.1 ∧ ∀ᶠ y in cocompact F, w.1 y = w.2 * tail β y}
  zero_mem' := ⟨.const _, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, (a.2.and b.2).mono fun _ h => by simp [h.1, h.2, add_mul]⟩
  smul_mem' r _ a := ⟨a.1.comp (r * ·), a.2.mono fun _ h => by simp [h, mul_assoc]⟩

def frame (γ : F × Fˣ) : F ≃ₜ F := (Homeomorph.smul γ.2).trans (.addLeft γ.1)
theorem frame_apply (γ : F × Fˣ) (y) : frame γ y = γ.1 + γ.2 * y := rfl

def atInf : Line β →ₗ[R] R := LinearMap.snd R _ _ ∘ₗ (Line β).subtype

def cutOff (r : ℝ) (x : F) : R := if r < ‖x‖ then tail β x else 0

variable {β} (lc : IsLocallyConstant β)
section
include lc

theorem tail_near : ∃ ε > (0 : ℝ), ∀ x y : F, ‖x - y‖ < ε * ‖y‖ → ‖x‖ = ‖y‖ ∧ tail β x = tail β y := by
  have : ∀ᶠ x in 𝓝 (1 : F), tail β x = 1 := by
    rw [← Units.val_one (α := F), ← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
    simpa using lc.eventually_eq 1
  obtain ⟨ε, pos, h⟩ := Metric.eventually_nhds_iff.1 (this.and
    ((IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).eventually_mem (by simp)))
  refine ⟨ε, pos, fun x y lt => ?_⟩
  obtain rfl | ⟨u, rfl⟩ := GroupWithZero.eq_zero_or_unit y
  · exact ((norm_nonneg x).not_gt (by simpa using lt)).elim
  obtain ⟨z, rfl⟩ : ∃ z, x = u * z := ⟨_, (u.mul_inv_cancel_left x).symm⟩
  rw [← mul_sub_one, norm_mul, mul_comm, ← dist_eq_norm] at lt
  have := h (lt_of_mul_lt_mul_right lt (norm_nonneg _))
  simp [tail_mul, this.1, mem_sphere_zero_iff_norm.1 this.2]

theorem tail_far (b : F) : ∀ᶠ y in cocompact F, tail β (b + y) = tail β y := by
  obtain ⟨ε, pos, h⟩ := tail_near lc
  exact ((tendsto_norm_cocompact_atTop.const_mul_atTop pos).eventually_gt_atTop ‖b‖).mono fun y k => (h _ _ (by simpa)).2

theorem cutOff_near (a : Fˣ) : ∃ ε > (0 : ℝ), ∀ x y : F, dist x y < ε → cutOff β ‖(a : F)‖ x = cutOff β ‖(a : F)‖ y := by
  obtain ⟨ε, pos, h⟩ := tail_near lc
  have key : ∀ x y : F, dist x y < ε * ‖(a : F)‖ → ‖(a : F)‖ < ‖y‖ → cutOff β ‖(a : F)‖ x = cutOff β ‖(a : F)‖ y := fun x y k l => by
    have := h x y (dist_eq_norm x y ▸ k.trans (by gcongr))
    rw [cutOff, this.1, this.2, cutOff]
  refine ⟨_, mul_pos pos a.norm_pos, fun x y k => ?_⟩
  by_cases l : ‖(a : F)‖ < ‖y‖
  · exact key x y k l
  by_cases l' : ‖(a : F)‖ < ‖x‖
  · exact (key y x (by rwa [dist_comm]) l').symm
  · exact (if_neg l').trans (if_neg l).symm

def move (γ : F × Fˣ) : Line β →ₗ[R] Line β :=
  ((LinearMap.funLeft R R (frame γ)).prodMap (LinearMap.mulLeft R (β γ.2))).restrict fun w h => ⟨h.1.comp_continuous (frame γ).continuous, by
    filter_upwards [(frame γ).isClosedEmbedding.tendsto_cocompact.eventually (h.2.and (tail_far lc (-γ.1)))] with y k
    show w.1 (frame γ y) = β γ.2 * w.2 * tail β y
    rw [k.1, ← k.2, frame_apply, neg_add_cancel_left, tail_mul]; ring⟩

theorem move_val (γ : F × Fˣ) (w : Line β) : (move lc γ w).1 = (fun y => w.1.1 (frame γ y), β γ.2 * w.1.2) := rfl

def split (g : F × Fˣ) : Line β := ⟨(fun y => cutOff β ‖(g.2 : F)‖ (y - g.1), 1), by
  obtain ⟨ε, pos, h⟩ := cutOff_near lc g.2
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => Metric.eventually_nhds_iff.2 ⟨ε, pos, fun x k => h _ _ (by simpa)⟩, ?_⟩
  filter_upwards [tail_far lc (-g.1), (tendsto_dist_right_cocompact_atTop g.1).eventually_gt_atTop ‖(g.2 : F)‖] with y k l
  rw [cutOff, if_pos (dist_eq_norm y g.1 ▸ l), sub_eq_neg_add, k, one_mul]⟩

theorem split_val (g : F × Fˣ) : (split lc g).1 = (fun y => cutOff β ‖(g.2 : F)‖ (y - g.1), 1) := rfl

theorem split_lc : IsLocallyConstant (split lc) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  obtain ⟨ε, pos, h⟩ := cutOff_near lc g.2
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds g.1 pos)
    (((IsUltrametricDist.isOpen_sphere (0 : F) g.2.norm_pos.ne').preimage Units.continuous_val).mem_nhds (x := g.2) (by simp))] with x k
  rw [Subtype.ext_iff, split_val, split_val, mem_sphere_zero_iff_norm.1 k.2]
  exact Prod.ext (funext fun y => h _ _ ((dist_sub_left _ _ _).trans_lt k.1)) rfl
end

theorem isSch_of_atInf {w : Line β} (h : atInf β w = 0) : IsSch .univ w.1.1 :=
  ⟨w.2.1, hasCompactSupport_iff_eventuallyEq.2 (by
    rw [coclosedCompact_eq_cocompact]; exact w.2.2.mono fun y k => k.trans (mul_eq_zero_of_left h _)), Set.subset_univ _⟩

variable {p f n : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] R] {χ₀ : Fˣ →* ℤ_[p]} {tr : List (F × Fˣ) → Set F → ℤ_[p]} {χ θ : Fˣ →* R}

theorem alg_lc (nil : IsNilpotent (p : R)) : IsLocallyConstant (algebraMap ℤ_[p] R) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  obtain ⟨m, hm⟩ := nil
  filter_upwards [Metric.closedBall_mem_nhds x (ε := (p : ℝ) ^ (-m : ℤ)) (by have := hp.out.pos; positivity)] with y hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 hy))
  rw [← sub_eq_zero, ← map_sub, hz]; simp [hm]

variable (nil : IsNilpotent (p : R)) (h : IsAffTrace f χ₀ tr) (hχ : ∀ x, χ x = algebraMap ℤ_[p] R (χ₀ x)) (hβ : ∀ x, χ x * θ x = β x)
include nil h hχ hβ

theorem exists_ext : ∃ τ, IsExt χ θ (move lc) (atInf β) (split lc) τ ∧
    ∀ w s, atInf β w = 0 → τ w s = integ (fun U => algebraMap ℤ_[p] R (tr s U)) w.1.1 := by
  have dist : ∀ s, IsDist .univ fun U => algebraMap ℤ_[p] R (tr s U) := fun s =>
    (h.cocycle.dist s trivial).map (algebraMap ℤ_[p] R).toAddMonoidHom
  have one : ∀ g, atInf β (split lc g) = 1 := fun _ => rfl
  obtain ⟨P, sch, fix⟩ : ∃ P : Line β →ₗ[R] Line β, (∀ w, IsSch .univ (P w).1.1) ∧ ∀ w, atInf β w = 0 → P w = w :=
    ⟨.id - (atInf β).smulRight (split lc 1), fun w => isSch_of_atInf (by simp [one]), fun w k => by simp [k]⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Line β →ₗ[R] List (F × Fˣ) → R, ∀ w, τ w = fun s => integ (fun U => algebraMap ℤ_[p] R (tr s U)) (P w).1.1 :=
    ⟨⟨⟨fun w s => integ (fun U => algebraMap ℤ_[p] R (tr s U)) (P w).1.1,
      fun a b => funext fun s => by rw [map_add]; exact integ_add (dist s) (sch a) (sch b)⟩,
      fun r a => funext fun s => by dsimp only; rw [map_smul]; exact integ_smul (dist s) (sch a) r⟩, fun _ => rfl⟩
  refine ⟨τ, ⟨fun γ w => by rw [hβ]; rfl, one, fun γ g => ?_, split_lc lc, fun w => ?_, fun w => ?_, fun w _ => funext fun s => ?_,
    fun γ w z => funext fun s => ?_⟩, fun w s z => by rw [hτ, fix w z]⟩
  · rw [hβ]
    refine Subtype.ext (Prod.ext (funext fun y => ?_) rfl)
    simp [move_val, split_val, frame_apply, affineMul, ← mul_sub, cutOff, tail_mul]
  · simp only [hτ, fun s => (sch w).integ_eq (μ := fun U => algebraMap ℤ_[p] R (tr s U)) (dist s).empty, ← Finset.sum_fn]
    refine sum_mem fun r _ Y _ y₀ s => ?_
    obtain rfl | r0 := eq_or_ne r 0
    · simp
    by_cases l : s.length = f + 1
    · obtain ⟨g, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
      simp only [List.map_ofFn]
      exact (((alg_lc nil).comp_continuous ((h.cont _ ((sch w).fibre r0)).comp (continuous_pi fun i => (g i).continuous))).comp (· • r)).eventually_eq y₀
    · exact .of_forall fun y => by rw [h.cocycle.deg _ (by simpa), h.cocycle.deg _ (by simpa)]
  · rw [hτ]; exact integ_eq_zero (sch w) fun U _ _ => by simp [h.cocycle.nil]
  · rw [hτ, D_apply, ← integ_cob (fun t _ => dist t) (sch w)]
    exact integ_eq_zero (sch w) fun U u _ => by rw [← ArtinSoluble.Z.K.map_cob, h.cocycle.closed s U trivial u, map_zero]
  · have z' : atInf β (move lc γ w) = 0 := mul_eq_zero_of_right _ z
    simp only [hτ, fix _ z, fix _ z', Pi.smul_apply, pull_apply]
    rw [← integ_mul_left (μ := fun U => algebraMap ℤ_[p] R (tr _ U)) (dist _).empty (isSch_of_atInf z), ← integ_image (frame γ).surjective _ w.1.1]
    refine integ_congr (isSch_of_atInf z') fun U u _ => ?_
    rw [hχ, ← map_mul, ← h.cocycle.sym _ ⟨γ, rfl⟩ s U trivial u]; rfl

theorem exists_local' {U : Subgroup Fˣ} {t : Fin f → Fˣ} (per : IsPeriod p f n tr U t) (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1)
    (one : ∀ x, (p : R) ∣ χ x - 1) {I : Ideal R} (hI : ∀ x, θ x - 1 ∈ I) :
    ∃ (c : R) (m : _), c - p ^ n ∈ I ∧ IsKos χ θ (move lc) (atInf β) I (fun k => θ (Matrix.vecCons (.mk0 _ p0) t k) - 1) c m := by
  obtain ⟨τ, ex, hτ⟩ := exists_ext lc nil h hχ hβ
  refine ex.exists_kos (π := .mk0 _ p0) p1 hI (Fin.cons (.ofMul (.mk0 _ p0)) fun i => .ofMul (t i)) fun H le mem => ?_
  have count := per.count
  set A : Set Fˣ := {x | ‖(p : F)‖ < ‖(x : F)‖ ∧ ‖(x : F)‖ ≤ 1} with hA
  have cA : IsCompact A := by
    convert Units.isOpenEmbedding_val.isInducing.isCompact_preimage'
      ((isCompact_closedBall (0 : F) 1).diff (IsUltrametricDist.isOpen_closedBall 0 (norm_ne_zero_iff.2 p0)))
      fun x k => ⟨.mk0 x fun e => k.2 (by simp [e]), rfl⟩
    ext; simp [hA, and_comm]
  have sub : (U : Set Fˣ) ⊆ A := fun u hu => by simpa [hA, per.norm u hu]
  have unit := per.unit
  have test : IsTest .univ (Units.val '' (U : Set Fˣ)) := ⟨(cA.of_isClosed_subset (U.isClosed_of_isOpen per.isOpen) sub).image Units.continuous_val,
    Units.isOpenMap_val _ per.isOpen, Set.subset_univ _⟩
  have m0 : (0 : F) ∉ Units.val '' (U : Set Fˣ) := by simp
  have m1 : ∀ u : Fˣ, (u : F) ∈ Units.val '' (U : Set Fˣ) ↔ u ∈ U := fun u => Units.val_injective.mem_set_image
  generalize Units.val '' (U : Set Fˣ) = U' at unit test m0 m1
  have ind := IsSch.ite test (1 : R)
  have sch := ind.smul (split lc (tor (.mk0 _ p0))).2.1
  obtain ⟨w, w0, wz, wu⟩ : ∃ w : Line β, w.1.2 = 0 ∧ w.1.1 0 = 0 ∧ ∀ u : Fˣ, w.1.1 u = if u ∈ U then β u else 0 := by
    refine ⟨⟨(_, 0), sch.smooth, ?_⟩, rfl, by simp [m0], fun u => ?_⟩
    · rw [← coclosedCompact_eq_cocompact]
      exact (hasCompactSupport_iff_eventuallyEq.1 sch.compact).mono fun _ k => k.trans (zero_mul _).symm
    · by_cases k : u ∈ U
      · simp [m1, k, split_val, tor, cutOff, (sub k).1]
      · simp [m1, k]
  have f0 : ∀ x : Fˣ, frame (tor x) 0 = 0 := fun x => by simp [frame_apply, tor]
  have f1 : ∀ x y : Fˣ, frame (tor x) y = (x * y : Fˣ) := fun x y => zero_add _
  have := QuotientGroup.discreteTopology per.isOpen
  obtain ⟨s, hs⟩ := (cA.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.exists_finset_coe
  have ms : ∀ y : Fˣ, (y : Fˣ ⧸ U) ∈ s ↔ y ∈ A := fun y => (Set.ext_iff.1 hs _).trans ⟨fun ⟨x, hx, e⟩ => by
    have := per.norm _ (QuotientGroup.eq.1 e)
    rw [← mul_inv_cancel_left x y]
    generalize x⁻¹ * y = u at this
    simpa [hA, this] using hx, fun k => ⟨y, k, rfl⟩⟩
  have key := ex.period (π := .mk0 _ p0) (fun x => le (hI x)) (U := U) (ts := .ofFn fun i => .ofMul (t i)) (List.forall_mem_ofFn_iff.2 per.mem)
    (fun x u hu => Subtype.ext (by simp [split_val, tor, per.norm u hu])) (w := w) w0 (fun u hu => by
      refine Subtype.ext (Prod.ext (funext fun y => ?_) (by simp [move_val, w0]))
      obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y
      · simp [move_val, f0, wz]
      · simp [move_val, f1, -Units.val_mul, wu, hβ, U.mul_mem_cancel_left hu]) (s := s) (x := Quotient.out) (by
      rw [Subtype.ext_iff, Submodule.coe_sum]
      refine Prod.ext (funext fun y => ?_) (by simp [Prod.snd_sum, move_val, split_val, w0])
      obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y
      · simp [Prod.fst_sum, move_val, f0, wz]; simp [split_val, tor, cutOff]
      · simp only [Prod.fst_sum, Finset.sum_apply, Submodule.coe_smul, move_val, Prod.smul_fst, Pi.smul_apply, f1, wu, hβ, smul_eq_mul, mul_ite,
          mul_zero, ← map_mul, mul_inv_cancel_left, ← QuotientGroup.eq, QuotientGroup.out_eq', Finset.sum_ite_eq', ms]
        by_cases k : 1 < ‖(y : F)‖
        · simp [split_val, tor, cutOff, hA, k, p1.trans k, k.not_ge]
        · simp [split_val, tor, cutOff, hA, k, not_lt.1 k])
  have isU : IsUnit (Ideal.Quotient.mk H (ω 1 (.ofFn fun i => Additive.ofMul (t i)) (pull tor (τ w)))) := by
    obtain ⟨m, hm⟩ := nil.map (Ideal.Quotient.mk H)
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := .span {Ideal.Quotient.mk H p}) ⟨m, by rw [Ideal.span_singleton_pow, hm]; simp⟩, ← RingHom.comp_apply]
    set φ := (Ideal.Quotient.mk (.span {Ideal.Quotient.mk H p})).comp (Ideal.Quotient.mk H) with hφ
    have φβ : ∀ x, φ (β x) = 1 := fun x => by
      have := map_dvd φ (one x)
      rw [show φ p = 0 from Ideal.Quotient.mk_singleton_self _, zero_dvd_iff, map_sub, sub_eq_zero, map_one] at this
      rw [← hβ, map_mul, this, one_mul, hφ, RingHom.comp_apply, (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (le (hI x)), map_one]
    have e : ∀ s, φ (τ w s) = φ (algebraMap ℤ_[p] R (tr s U')) := fun s => by
      have dist : IsDist .univ fun U => algebraMap ℤ_[p] R (tr s U) := (h.cocycle.dist s trivial).map (algebraMap ℤ_[p] R).toAddMonoidHom
      have := integ_mem (μ := fun U => algebraMap ℤ_[p] R (tr s U)) dist.empty ((isSch_of_atInf w0).minus ind) (M := RingHom.ker φ) fun y => by
        obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y
        · simp [wz, m0]
        · by_cases k : y ∈ U <;> simp [wu, m1, k, φβ]
      rwa [integ_sub dist (isSch_of_atInf w0) ind, integ_ite (μ := fun U => algebraMap ℤ_[p] R (tr s U)) dist.empty, ← hτ w s w0, smul_eq_mul,
        mul_one, RingHom.sub_mem_ker_iff] at this
    convert (unit.map (algebraMap ℤ_[p] R)).map φ using 1
    simp only [← kuhn_eq, kuhn, map_sum, map_zsmul, pull_apply, e, List.map_ofFn, Function.comp_def, ← ofMul_prod, ofMul_vadd, smul_eq_mul, mul_one, tor]
  rw [List.ofFn_cons, ← Ideal.Quotient.eq_zero_iff_mem, key, neg_eq_zero, nsmul_eq_mul, isU.mul_left_eq_zero, ← map_natCast (Ideal.Quotient.mk H),
    Ideal.Quotient.eq_zero_iff_mem] at mem
  have pos : s.card ≠ 0 := Finset.card_ne_zero.2 ⟨_, (ms 1).2 (sub U.one_mem)⟩
  rw [← hs, Set.ncard_coe_finset] at count
  obtain ⟨e, m, nd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos p hp.out.ne_one
  have um : IsUnit (m : R) := by
    simpa using (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 nd))).map (algebraMap ℤ_[p] R)
  rw [eq, Nat.cast_mul, H.mul_unit_mem_iff_mem um, Nat.cast_pow] at mem
  exact H.pow_mem_of_pow_mem mem ((Nat.lt_pow_self hp.out.one_lt).le.trans ((Nat.le_of_dvd (by omega) ⟨m, eq⟩).trans count))

theorem exists_local {U : Subgroup Fˣ} {t : Fin f → Fˣ} (per : IsPeriod p f n tr U t) (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1)
    (one : ∀ x, (p : R) ∣ χ x - 1) {I : Ideal R} (hI : ∀ x, θ x - 1 ∈ I) :
    ∃ (a : Fin (f + 1) → R) (c : R) (m : _), c - p ^ n ∈ I ∧ IsKos χ θ (move lc) (atInf β) I a c m :=
  ⟨_, exists_local' lc nil h hχ hβ per p0 p1 one hI⟩
end ArtinAllFields.Cx.BruhatCochains
