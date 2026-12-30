import Gln.GaussianModel.AllRanks.VarietyProperties.PolytopeFibres
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Legs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CurvePathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PencilFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GlobalUnit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ContractedCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.GoodPrime

noncomputable section
namespace FormsAsCovers.Summit.Far
open Grand Grand.𝔸 Grand.Chain Real Set Filter FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField FormsAsCovers.Infinity.Pole
open scoped SchwartzMap
open Boxes
attribute [-simp] Grand.Chain.val_apply

variable {P : Type} [Limit.Divisors P] {n : ℕ} [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {c : P → Chain (base n)} {V : P → ℝ} {ε : ℝ}

theorem Boxes.Radial.IsGlobal.exists_units {S y} (h : Radial.IsGlobal c V S ε fun p => (c p).val y) : ∃ (I : Type) (_ : Fintype I) (i₀ : I) (g : I → Exponent (base n)), ∃ k > (0 : ℝ),
    (∀ p, (∀ i, 0 < (c p).val (g i)) → (c p).val (g i₀) ≤ V p) ∧ (∀ i p, (c p).val y ≤ k * ((c p).val (g i) + ((c p).z + (c p).mirror.z + ∑ m ∈ S, (c p).zp m))) ∧
    ∀ i p, IsFinite (c p) → |(c p).val (g i)| ≤ |(c p).val y| + ((log 2)⁻¹ * ((c p).zp 2 + (c p).mirror.zp 2) + ∑ m ∈ S, (c p).zp m) := by
  classical
  choose φ eq using fun m : ℕ => exists_exponent (Chain.shrink m (Chain.origin (base n)))
  let a : Bool ⊕ S → Exponent (base n) := Sum.elim (cond · (-natExp _ 2) (-(natExp _ 2).exponentFieldMirror)) (φ ·)
  have neg (c : Chain (base n)) (φ) : c.val (-φ) = -c.val φ := map_neg ..
  have smul (c : Chain (base n)) (t : ℝ) (φ) : c.val (t • φ) = t * c.val φ := map_smul c.G t φ.val
  have back (c : Chain (base n)) (φ : Exponent _) : c.val φ.exponentFieldMirror = c.fieldMirror.val φ := (c.fieldMirror_val φ).symm
  have anomaly (c : Chain (base n)) m : c.val (φ m) = c.anomaly m := (eq m c).symm
  have sum p : ∑ i, max ((c p).val (a i)) 0 = (c p).z + (c p).mirror.z + ∑ m ∈ S, (c p).zp m := by
    have e (c : Chain (base n)) : max (-c.val (natExp _ 2)) 0 = c.z := (parts_natExp one_lt_two c).2
    simp [a, neg, back, e, anomaly, ← Finset.sum_coe_sort S, Chain.zp]
  obtain ⟨k, k0, on⟩ := exists_polytope (a := fun i p => (c p).val (a i)) (V := V) (y := fun p => (c p).val y) (by simpa only [sum] using h.le)
  have pos := (Nat.cast_pos (α := ℝ)).2 k0
  refine ⟨_, inferInstance, ∅, fun s : Finset _ => (k : ℝ)⁻¹ • y - ∑ i ∈ s, a i, k, pos, ?_⟩
  simp only [map_sub, map_sum, smul, Finset.sum_empty, sub_zero]
  refine ⟨on, fun s p => (inv_mul_le_iff₀ pos).1 ?_, fun s p fin => (abs_sub ..).trans (add_le_add ?_ ?_)⟩
  · linarith [sum p, (Finset.sum_le_sum fun i (_ : i ∈ s) => le_max_left ((c p).val (a i)) 0).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right ..)]
  · rw [abs_mul, abs_of_pos (inv_pos.2 pos)]; exact mul_le_of_le_one_left (abs_nonneg _) k.cast_inv_le_one
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans_eq ?_)
  have e {c : Chain (base n)} (z : c.z = 0) (m : ℕ) : |c.anomaly m| = c.zp m := by rw [← zp_eq_anomaly_of_z_eq_zero z]; exact abs_of_nonneg (le_max_right ..)
  have two {c : Chain (base n)} (z : c.z = 0) : |c.val (natExp _ 2)| = (log 2)⁻¹ * c.zp 2 := by rw [val_natExp, abs_mul, e z, abs_of_nonneg (by positivity)]; rfl
  simp [a, neg, back, anomaly, e fin.1, two fin.1, two (c := (c p).fieldMirror) (by simpa using fin.2), ← Finset.sum_coe_sort S, mul_add]

theorem Boxes.exists_below (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld n))) : ∃ m ≠ (0 : ℕ), ∃ r > (0 : ℝ), ∀ ⦃c : Chain n⦄, c.IsFixed → 0 < c.zFin v → c.zp m = r * c.zFin v := by
  have m0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  refine ⟨_, m0, -log (FinitePlace.mk v (v.asIdeal.absNorm : Fld n)), neg_pos.2 (log_neg (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 m0)) ?_), fun c fixed pos => ?_⟩
  · simpa using! (FinitePlace.norm_lt_one_iff_mem (Fld n) v _).2 v.asIdeal.absNorm_mem
  rw [Horoball.primeOrder_eq_neg_mul_log fixed (FormsAsCovers.Blur.Hodge.of_zFin_pos pos).1 m0, (FormsAsCovers.Blur.Hodge.of_zFin_pos pos).2]; ring

set_option maxHeartbeats 800000 in
theorem Scales.Ball.Lens.IsTrue.exists_fibres [Subsingleton (InfinitePlace (Fld n))] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {N o r η ψ} {pr : P → Pair n} {A : Exact.TubeFamily N pr r} (band : A.IsBand o ψ V)
    (bell : Near.IsBell η ψ) {v graph w l} (deep : 0 < l) {B : Scales.Ball (pr · |>.chain.z) V graph (range fun g p => (pr p).det.G g) w l}
    {L : B.Lens (pr · |>.det.zFin v) (pr · |>.det.fieldMirror.zFin v)} (h : L.IsTrue (pr · |>.det)) (good : ∀ p, 0 < (pr p).det.zFin v → ∀ m ∈ [2, N, A.d], (pr p).det.zp m = 0)
    (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (chains : IsChains (pr · |>.det)) : ∃ (I : Type) (_ : Fintype I) (i₀ : I) (g : I → _) (a : Exponent (base n)),
      L.Fibres (Wild.orders (pr · |>.det)) g a a.exponentFieldMirror (-natExp _ 2) ∧ (∃ κ > (0 : ℝ), IsFast (κ • a)) ∧ (∀ p, (∀ i, 0 < (pr p).det.val (g i)) → (pr p).det.val (g i₀) ≤ V p) ∧
      ∃ y, Scales.IsCapped (pr · |>.det) (pr · |>.det.val y) ∧ ∀ i p, letI c := (pr p).det
        IsFinite c → |c.val (g i)| ≤ |c.val y| + ((log 2)⁻¹ * (c.zp 2 + c.mirror.zp 2) + ∑ m ∈ {N, A.d}, c.zp m) := by
  obtain ⟨⟨C, C0, theta⟩, m, m0, ρ, ρ0, below⟩ := And.intro ((eventually_gt_atTop 0).and h.theta).exists (exists_below v)
  obtain ⟨Y, cap, global⟩ := Radial.exists_capped hi two band bell (ε := (C * (1 + C) + 3 * ρ)⁻¹) (by positivity)
  obtain ⟨I, _, i₀, g, k, k0, on, large, bound⟩ := global.exists_units
  obtain ⟨M, M0, pole, prime⟩ := ((eventually_ge_atTop 0).and (global.pole.and (global.prime m m0))).exists
  obtain ⟨a, κ, κ0, val⟩ : ∃ a : Exponent (base n), ∃ κ > (0 : ℝ), ∀ c : Chain (base n), c.IsFixed → c.val a = c.zFin v - κ⁻¹ * c.z := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
    refine (Export.exists_seg (n := base n) v w).imp fun a h => ⟨w.mult, Nat.cast_pos.2 InfinitePlace.mult_pos, fun c f => ?_⟩
    rw [← div_eq_inv_mul, ← (h c f).1, ← (h c f).2.trans (show c.zInf w = c.z / w.mult from ite_eq_left (Subsingleton.elim (α := InfinitePlace (Fld n)) ..))]; simp [Toric.seg]
  have back (c : Chain (base n)) (φ : Exponent _) : c.val φ.exponentFieldMirror = c.fieldMirror.val φ := (c.fieldMirror_val φ).symm
  have parts (c : Chain (base n)) (f : c.IsFixed) : max (c.val a) 0 = c.zFin v := by
    rw [val c f]; obtain e | p := c.z_nonneg.eq_or_lt
    exacts [by simp [← e, zFin_nonneg], by rw [zFin_of_z_pos _ p]; exact max_eq_right (sub_nonpos.2 (by positivity))]
  have z p : (pr p).chain.z = (pr p).det.z := (legs_det _).1.symm
  refine ⟨I, ‹_›, i₀, g, a, ⟨?_, fun _ ⟨f, e⟩ => (exists_exponent f).imp fun _ k => (funext fun _ => (k _).symm).trans e,
    fun p => ⟨parts _ (pr p).det_fixed, (congrArg (max · 0) (back ..)).trans (parts _ (pr p).det_fixed.isFixed_fieldMirror), by rw [map_neg, z]; exact (parts_natExp one_lt_two _).2⟩,
    fun p k => ?_, ⟨⌈κ⁻¹ * 2⌉₊, fun p k => ?_⟩, ?_⟩, ⟨κ, κ0, fun c f => ?_⟩, on, Y, cap, bound⟩
  · obtain ⟨D, D1, x, y⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (C * k)).and (eventually_ge_atTop (3 + (M * (1 + ρ) + C) / k)))).exists
    refine ⟨D, by positivity, fun p near i => ?_⟩
    have z0 := (pr p).det.z_nonneg; have e0 := (pr p).det.zFin_nonneg v
    obtain ⟨up, down⟩ := theta p (near.imp_right fun k => ⟨k.1, k.2.2.2⟩)
    dsimp only at up down ⊢; rw [z] at up down ⊢
    obtain ⟨V0, fibres, le⟩ : 0 < V p ∧ (pr p).det.z + (pr p).det.mirror.z + ∑ m ∈ {N, A.d}, (pr p).det.zp m ≤ 3 * ((pr p).det.z + (pr p).det.zFin v) ∧
        (pr p).det.val (thetaUnit _ 0) ≤ (pr p).det.val Y + M * (1 + ρ) * ((pr p).det.z + (pr p).det.zFin v) := by
      obtain k | ⟨region, pos, far, -⟩ := near
      · have pos : 0 < (pr p).det.z := z p ▸ k.trans_le ((B.shape _ (by simp)).1 p)
        have far : (pr p).det.z ≤ V p := (le_mul_of_one_le_left z0 (Nat.one_le_cast.2 deep)).trans (z p ▸ (B.on k).2.le)
        have V0 := pos.trans_le far
        rw [zFin_of_z_pos _ pos, add_zero] at up ⊢
        refine ⟨V0, by simp only [zp_eq_zero_of_z_pos _ pos, Finset.sum_const_zero]; linarith [(h.ratio k).2, z p],
          (pole p pos V0 ((inv_mul_le_iff₀ (by positivity)).2 (by grw [up, far]; nlinarith only [V0, ρ0]))).trans (by gcongr; nlinarith only [M0, ρ0])⟩
      have fast := (FormsAsCovers.Blur.Hodge.of_zFin_pos pos).1
      replace region := region.resolve_left fun k => (k.trans_le ((B.shape _ (by simp)).1 p)).ne' (L.apart pos)
      replace far := (le_mul_of_one_le_left e0 D1).trans far.le
      have V0 := pos.trans_le far; have first := below (pr p).det_fixed pos
      have second : (pr p).det.mirror.zp m = ρ * (pr p).det.fieldMirror.zFin v := by simpa using below (pr p).det_fixed.isFixed_fieldMirror region.1
      rw [fast, zero_add] at up
      refine ⟨V0, ?_, (prime p (by rw [first]; positivity) V0 ((inv_mul_le_iff₀ (by positivity)).2 ?_)).trans (by rw [first, fast]; nlinarith only [M0, e0])⟩
      · rw [Finset.sum_eq_zero fun m k => good p pos m (List.mem_cons_of_mem _ (by simpa using k)), show (pr p).det.mirror.z = 0 by simpa using (FormsAsCovers.Blur.Hodge.of_zFin_pos region.1).1]; linarith
      rw [first, second]; linear_combination up + (C * C + 3 * ρ) * far + ρ / 2 * region.2 + ρ / 2 * e0
    have key : V p ≤ C * k * ((pr p).det.val (g i) + D * ((pr p).det.z + (pr p).det.zFin v)) := by grw [← y, down, le, large i p, fibres]; exact le_of_eq (by field_simp; ring)
    exact key.trans (mul_le_mul_of_nonneg_right x (pos_of_mul_pos_right (V0.trans_le key) (by positivity)).le)
  · rw [map_neg]; exact neg_nonneg.2 (posPart_eq_zero.1 ((parts_natExp one_lt_two _).1.trans (by simp [good p k 2 (.head _)])))
  · have z0 := (pr p).det.z_nonneg; have ratio := (h.ratio k).2
    change -(pr p).det.val a ≤ _ ∧ -(pr p).det.val a.exponentFieldMirror ≤ _
    rw [z] at ratio ⊢; rw [back, val _ (pr p).det_fixed, val _ (pr p).det_fixed.isFixed_fieldMirror, show (pr p).det.fieldMirror.z = (pr p).det.mirror.z by simp]
    constructor <;> grw [← Nat.le_ceil, ← zFin_nonneg]
    exacts [by linear_combination κ⁻¹ * z0, by linear_combination κ⁻¹ * ratio]
  · obtain ⟨⟨t, legs⟩, E, other⟩ := And.intro (exists_legs band.strict bell.nonneg chains near bell.le v) L.legs
    refine ⟨t + ⌈E⌉₊, fun p pos far => ?_⟩
    have x := mul_nonneg t.cast_nonneg pos.le; have y := mul_nonneg ⌈E⌉₊.cast_nonneg pos.le
    rw [Nat.cast_add, add_mul] at far
    exact (legs p ⟨(FormsAsCovers.Blur.Hodge.of_zFin_pos pos).1, by simpa using (FormsAsCovers.Blur.Hodge.of_zFin_pos (other p pos (by grw [Nat.le_ceil E]; linarith)).1).1⟩ pos (by dsimp; linarith)).1
  rw [show c.val (κ • a) = κ * c.val a from map_smul c.G κ a.val, negPart_def, ← mul_neg, ← mul_zero κ, ← mul_max_of_nonneg _ _ κ0.le,
    show max (-c.val a) 0 = κ⁻¹ * c.z by have x := parts c f; have y := val c f; clear * - x y; grind, mul_inv_cancel_left₀ κ0.ne']

end FormsAsCovers.Summit.Far
