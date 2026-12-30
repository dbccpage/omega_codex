import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SiegelLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.Twist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Tiles

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D Q U V u v : P → ℝ}

abbrev space : Space (Fn Y) := { R := Coeff Y, N := SectionAmbientModule Y, G := Rk, φ := (act Y).comp (low Y) }

structure IsMonomial (u : P → ℝ) (x : (Fn Y)ˣ) : Prop where
  unit : u ∈ units P
  central (a) : Commute x.1 a
  mem : x.1 ∈ sec Y u
  inv_mem : x⁻¹.1 ∈ sec Y (-u)

variable {Y} {x ξ : (Fn Y)ˣ}

theorem row_congr (e : U = V := by module) : row Y U ≤ row Y V := e ▸ le_rfl

theorem row_iter (q : IsConvex Q) (x : IsConvex U) (y : IsConvex V) (n k : ℕ) :
    row Y (Q + (n + k + d) • (U ⊔ V)) ≤ row Y (Q + n • U + (k + d) • (U ⊔ V)) ⊔ row Y (Q + k • V + (n + d) • (U ⊔ V)) := by
  have w := IsConvex.nsmul' (Divisors.sup_mem x y)
  induction n generalizing k Q with
  | zero => exact le_sup_of_le_left row_congr
  | succ n first =>
  induction k generalizing Q with
  | zero => exact le_sup_of_le_right row_congr
  | succ k second =>
    refine le_trans row_congr ((row_skoda Y (q.plus (w (n + k + 1))) x y).trans (sup_le
      (le_trans row_congr ((first (q.plus x) (k + 1)).trans (sup_le_sup row_congr (row_mono Y ((q.plus (y.nsmul' _)).plus (w _)) ?_))))
      (le_trans row_congr ((second (q.plus y)).trans (sup_le_sup (row_mono Y ((q.plus (x.nsmul' _)).plus (w _)) ?_) row_congr)))))
    exacts [(le_add_of_nonneg_right (sub_nonneg.2 (le_sup_left (a := U) (b := V)))).trans_eq (by module),
      (le_add_of_nonneg_right (sub_nonneg.2 (le_sup_right (a := U) (b := V)))).trans_eq (by module)]

theorem Rk_rows (c : IsConvex U) (k : IsConvex V) (l : U ≤ V) : Rk (row Y V) (row Y U) = .ofReal (X.vol V - X.vol U) := by
  have := Rk.sup_left (row Y U) (row Y V) ⊥
  rw [sup_eq_right.2 (row_mono Y k l), sup_bot_eq, Rk_row Y c, Rk_row Y k] at this
  rw [ENNReal.ofReal_sub _ (Summit.Free.vol_nonneg X c), this, ENNReal.add_sub_cancel_left (by simp)]

theorem tendsto_rows (c : IsConvex D) (k : IsConvex U) (p : 0 ≤ U) : Tendsto (fun θ : ℝ => Rk (row Y (θ • U + D)) (row Y D)) (𝓝[>] 0) (𝓝 0) :=
  .congr' (eventually_mem_nhdsWithin.mono fun θ z => (Rk_rows c (Divisors.add_mem (Divisors.smul_mem (le_of_lt z) k) c) (le_add_of_nonneg_left (smul_nonneg (le_of_lt z) p))).symm)
    (by simpa using ENNReal.tendsto_ofReal ((X.tendsto_vol k c).sub_const (X.vol D)))

namespace IsMonomial
variable (h : IsMonomial Y u x)

theorem one : IsMonomial Y 0 1 := ⟨zero_mem _, .one_left, one_mem_sec le_rfl, one_mem_sec (by simp)⟩

include h

theorem inv : IsMonomial Y (-u) x⁻¹ := ⟨neg_mem h.1, (h.2 · |>.units_inv_left), h.4, (neg_neg u).symm ▸ h.3⟩

theorem mul (k : IsMonomial Y v ξ) : IsMonomial Y (u + v) (x * ξ) := ⟨add_mem h.1 k.1, fun a => (h.2 a).mul_left (k.2 a), sec_mul h.3 k.3, neg_add_rev u v ▸ sec_mul k.4 h.4⟩

theorem pow (n : ℕ) : IsMonomial Y (n • u) (x ^ n) := n.rec (by simpa using one) fun n i => by rw [succ_nsmul, pow_succ]; exact i.mul h

theorem convex : IsConvex u := Divisors.unit_mem h.1

theorem poles (n : ℕ) : IsConvex (n • u⁺) := (Fibres.Finer.convex_pos h.1).nsmul' n

theorem map_row (c : IsConvex D) : (row Y D).map ((space Y).φ x) = row Y (u + D) := le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => act_mem Y h.convex c h.3)
  fun w m => ⟨(space Y).φ x⁻¹.1 w, neg_add_cancel_left u D ▸ act_mem Y h.inv.convex (h.convex.plus c) h.4 m, by rw [← Module.End.mul_apply, ← map_mul, x.mul_inv, map_one]; rfl⟩

theorem divide (c : IsConvex D) (a b : ℕ) : Rk (row Y (D + (a + b) • u⁺)) (row Y (D + a • u⁺) ⊔ (row Y (D + b • u⁺)).map ((space Y).φ (x ^ a))) = 0 := by
  rw [← Units.val_pow_eq_pow_val, (h.pow a).map_row (c.plus (h.poles b))]
  have t {E} (c : IsConvex E) := (tendsto_rows (Y := Y) c (h.poles d) (nsmul_nonneg (posPart_nonneg u) d)).comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)
  refine bot_unique ((ge_of_tendsto ((t (c.plus (h.poles a))).add (t ((h.pow a).convex.plus (c.plus (h.poles b))))) ?_).trans (add_zero _).le)
  filter_upwards [eventually_gt_atTop 0] with N p
  have z : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have l := row_iter (Y := Y) c (Divisors.unit_mem (zero_mem _)) (Divisors.smul_mem z h.convex) (b * N) (a * N)
  rw [show 0 ⊔ (N : ℝ)⁻¹ • u = (N : ℝ)⁻¹ • u⁺ by ext; simp [posPart_def, mul_max_of_nonneg _ _ z, max_comm]] at l
  refine (Rk.mono_left ((row_mono Y (Divisors.add_mem (Divisors.smul_mem z (h.poles d)) (c.plus (h.poles (a + b))))
    (le_add_of_nonneg_left (smul_nonneg z (nsmul_nonneg (posPart_nonneg u) d)))).trans ?_)).trans (Rk.sup_sup ..)
  dsimp only [Function.comp]
  refine le_trans (row_congr ?_) (l.trans (sup_le_sup (row_congr ?_) (row_congr ?_))) <;> match_scalars <;> field

end IsMonomial

variable (Y) in
structure Pencils where
  {u v : P → ℝ}
  {x ξ : (Fn Y)ˣ}
  slow : IsMonomial Y u x
  fast : IsMonomial Y v ξ
  area : ℝ
  pos : 0 < area
  vol (t s : ℕ) : X.vol (t • u⁺ + s • v⁺) = t * s * area
  A : P → ℝ
  chart : IsConvex A ∧ 0 ≤ A
  poles : ∃ t : ℕ, u⁺ + v⁺ ≤ t • A
  node (p : P) : u p < 0 → v p < 0 → A p ≤ 0

namespace Pencils
variable (π : Pencils Y)

abbrev deg (t s : ℕ) : P → ℝ := t • π.u⁺ + s • π.v⁺

theorem convex (t s) : IsConvex (π.deg t s) := (π.slow.poles t).plus (π.fast.poles s)

theorem nonneg (t s) : 0 ≤ π.deg t s := add_nonneg (nsmul_nonneg (posPart_nonneg _) t) (nsmul_nonneg (posPart_nonneg _) s)

theorem deg_add (t s t' s') : π.deg (t + t') (s + s') = π.deg t s + π.deg t' s' := by unfold deg; module

theorem exists_le (t s) : ∃ n : ℕ, π.deg t s ≤ n • π.A := let ⟨n, l⟩ := π.poles
  ⟨(t + s) * n, (le_add_of_nonneg_right (add_nonneg (nsmul_nonneg (sub_nonneg.2 l) (t + s)) (π.nonneg s t))).trans_eq (by unfold deg; module)⟩

abbrev grid : Grid (ConstantUltraPower Y) (Fn Y) where
  sec t s := sec Y (π.deg t s)
  one t s := one_mem_sec (π.nonneg t s)
  mul a b := π.deg_add .. ▸ sec_mul a b
  x := π.x
  ξ := π.ξ
  central a := ⟨π.slow.2 a, π.fast.2 a⟩
  mem := ⟨sec_mono (by simpa [deg] using le_posPart _) π.slow.3, sec_mono (by simpa [deg] using le_posPart _) π.fast.3⟩

theorem divides (k t s) : Rk (row Y (π.deg (k + t) s)) (row Y (π.deg k s) ⊔ (row Y (π.deg t s)).map ((space Y).φ (π.x ^ k))) = 0 := by
  simpa only [add_comm (s • π.v⁺)] using π.slow.divide (π.fast.poles s) k t

abbrev free : Free π.grid where
  toSpace := space Y
  row t s := row Y (π.deg t s)
  u := π.area
  pos := π.pos
  keeps a b := by rw [deg_add, add_comm (π.deg _ _)]; exact act_mem Y (π.convex ..) (π.convex ..) a b
  vol t s := (Rk_row Y (π.convex t s)).trans (congrArg _ (π.vol t s))
  step t s := bot_unique <| (π.fast.divide (π.slow.poles t) 1 (s + 1)).le.trans' <| Rk.mono (row_congr (by unfold deg; module)) <| by
    rw [pow_one, sup_comm]
    exact sup_le_sup_left (row_mono Y (π.convex t (s + 1)) ((le_add_of_nonneg_left (π.nonneg 0 s)).trans_eq (by unfold deg; module))) _
  div t s := by
    let R n := row Y (π.deg n s)
    have vol (n : ℕ) : Rk (R (n + 1)) (R n) = .ofReal (s * π.area) :=
      (Rk_rows (π.convex ..) (π.convex ..) ((le_add_of_nonneg_right (π.nonneg 1 0)).trans (π.deg_add ..).ge)).trans (congrArg _ (by simp only [deg, π.vol]; push_cast; ring))
    have mono (n k) : R n ≤ R (n + k) := row_mono Y (π.convex ..) ((le_add_of_nonneg_right (π.nonneg k 0)).trans (π.deg_add ..).ge)
    have le : R t ≤ R (t + 1) ⊓ (R (t + 1)).comap ((space Y).φ π.x) := le_inf (mono ..) fun _ m =>
      row_congr (by unfold deg; module) (act_mem Y (π.convex 1 0) (π.convex t s) π.grid.mem.1 m)
    have big : Rk (R (t + 1 + 1)) (R (t + 1)) ≤ Rk (R (t + 1)) (R (t + 1) ⊓ (R (t + 1)).comap ((space Y).φ π.x)) := by
      grw [add_comm (t + 1), Rk.triangle _ (R 1 ⊔ (R (t + 1)).map ((space Y).φ (π.x ^ 1))), π.divides, zero_add, pow_one, Rk.self_inf, ← Rk.map_left, Rk.sup_le_add,
        Rk.eq_zero (add_comm 1 t ▸ mono 1 t), zero_add]
    have e := Rk.sup_left (R (t + 1) ⊓ (R (t + 1)).comap ((space Y).φ π.x)) (R (t + 1)) (R t)
    rw [sup_eq_right.2 inf_le_left, sup_eq_left.2 le, vol] at e
    rw [vol] at big
    exact bot_unique (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top ((add_le_add le_rfl big).trans (e.ge.trans (zero_add _).ge)))

theorem free_divides : π.free.Divides := π.divides

theorem hasModels : π.free.HasModels (models Y) where
  add := areModels.add
  smul := areModels.smul
  mem m := (areModels.mem (π.convex ..) m).mono fun _ m => π.grid.of_le m (Nat.le_succ _) (Nat.le_succ _)
  null {_ _ v a} _ h := Rk.eq_zero (Submodule.span_singleton_eq_bot.2 (eq_zero_of_models ((h.and (areModels.smul a v)).mono fun _ k => k.2.trans k.1))).le

abbrev zeroBand : Band (ConstantUltraPower Y) (Fn Y) := π.grid.coordinateFibreBand π.x.isUnit

abbrev box (m : ℕ) : Box π.zeroBand := π.free_divides.box _ (π.free.monic.pow m)

theorem exists_twist : ∃ η, η * (π.grid.ξ - 1) = 1 := (isUnit_of_central (fun a => (π.fast.2 a).sub_left (.one_left _)) fun e => by
  have h := π.free.step 1 0
  rw [show π.grid.ξ = 1 from sub_eq_zero.1 e, map_one, Module.End.one_eq_id, Submodule.map_id, sup_idem] at h
  have := π.free.G.triangle (π.free.row 1 2) (π.free.row 1 1) ⊥
  rw [h, zero_add, π.free.vol, π.free.vol, ENNReal.ofReal_le_ofReal_iff (by simp [π.pos.le])] at this
  push_cast at this; linarith [π.pos]).exists_left_inv

theorem hasModels_twist {η} (inv : η * (π.grid.ξ - 1) = 1) : (π.free.twist inv).HasModels (models Y) := π.hasModels.twist inv (areModels.mem (π.convex ..))

end Pencils
end FormsAsCovers.Summit.Far.Wild.Base
