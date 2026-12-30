import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.DeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Wider
open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Transport Transport.Frame Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Robustness.Covers (Cvx In IsDeep)
open Summit.Model (dim reach IsExactAt)
open Summit.Model.Over (mul Kernels)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {N : Y.Mod H} {a b e h u v w A : Deg H} {J K θ : ℝ} {s t : Y.Ring}

def InConvexWindow (J : ℝ) (h b : Deg H) : Prop := Cvx b ∧ Cvx (J • h - b)

theorem InConvexWindow.add (x : InConvexWindow J h a) (y : InConvexWindow K h b) : InConvexWindow (J + K) h (a + b) := ⟨x.1.add y.1, (x.2.add y.2).congr⟩

theorem InConvexWindow.smul (x : InConvexWindow J h a) (p : 0 ≤ θ) : InConvexWindow (θ * J) h (θ • a) := ⟨x.1.smul p, (x.2.smul p).congr⟩

theorem InConvexWindow.mono (x : InConvexWindow J h a) (c : Cvx h) (l : J ≤ K) : InConvexWindow K h a := ⟨x.1, (x.2.add (c.smul (sub_nonneg.2 l))).congr⟩

theorem InConvexWindow.self (c : Cvx h) (p : 0 ≤ θ) : InConvexWindow θ h (θ • h) := ⟨c.smul p, Cvx.zero.congr⟩

theorem InConvexWindow.mem (x : InConvexWindow J h a) : In J h a := .of x.1 x.2

theorem InConvexWindow.dom (x : InConvexWindow J h a) : Dom (Y.all.rich H) (J • h) a := x.mem

theorem chi_le (am : IsAmple (Y.all.rich H) h) (x : In J h b) (E : Y.Cx H) : |E.obj.chi b| ≤ cost d J * size h E := (abs_chi_le_row E _).trans (row_le am.nef x E)

theorem chi_sub_le (am : IsAmple (Y.all.rich H) h) (x : In J h b) (m : θ ∈ Set.Icc 0 1) (y : In θ h v) (E : Y.Cx H) :
    |E.obj.chi (b + v) - E.obj.chi b| ≤ cost d J * Frame.slope d * θ * size h E := by
  have := Frame.abs_tw_le am (GenericFibreTheory.Test.additive_chi b) (cost_twist_constant_pos d J).le (chi_le am x) m.1 m.2 y E
  rw [chi_shift] at this; linarith

theorem eq_zero_of_exact {𝔸 : Axes (Y.all.deg H) d} (ex : IsExactAt 𝔸 N b) (y : N.obj b) (z : ∀ i, N.act b (b + 𝔸.h) (𝔸.x i) y = 0) : y = 0 := by
  suffices ∀ a c, a = b + (∅ : Finset (Fin (d + 1))).card • 𝔸.h → c = b + 1 • 𝔸.h → ∀ y : N.obj a, (∀ i, N.act a c (𝔸.x i) y = 0) → y = 0 from this b _ (by simp) (by simp) y z
  rintro _ _ rfl rfl y z
  obtain ⟨w, e⟩ := (ex (Pi.single ∅ y)).1 <| funext fun U => (Summit.Model.koszul_apply ..).trans <| Finset.sum_eq_zero fun i m => by
    obtain rfl | ne := eq_or_ne U {i}
    · rw [Finset.erase_singleton, Pi.single_eq_same]; exact smul_eq_zero_of_right _ (z i)
    rw [Pi.single_eq_of_ne (by simp [Finset.erase_eq_empty_iff, ne, Finset.ne_empty_of_mem m])]; simp
  exact (Pi.single_eq_same (M := fun U : Finset (Fin (d + 1)) => N.obj (b + U.card • 𝔸.h)) ∅ y).symm.trans ((congrFun e ∅).symm.trans ((Summit.Model.koszul_apply ..).trans Finset.sum_empty))

theorem reach_le (am : IsAmple (Y.all.rich H) A) (ex : IsExactAt am.axes N (b + w)) (fin : elen (N.obj (b + e)) ≠ ⊤) (broad : Y.IsBroad (w - e).1 t)
    (cA : Cvx (A - e + w)) (e0 : 0 ≤ e.1) (m : t ∈ Y.all.sec w) : reach N b (b + w) t ≤ reach N b (b + e) 1 := by
  refine ENNReal.toReal_mono (Summit.Model.Rk_row_ne_top fin _ _) ?_
  rw [Rk.range_left, Rk.range_left]
  refine Rk.anti_right fun y (z : mul N b (b + e) 1 y = 0) => eq_zero_of_exact ex _ fun i => ?_
  obtain ⟨x, mx, eq⟩ := exists_of (show am.axes.x i ∈ Y.all.deg H (b + w + A - (b + w)) by simpa using am.axes.mem i)
  have first := Summit.Model.Over.mul_mul (M := N) (Summit.Model.Over.mem_step m b) mx y
  have second := Summit.Model.Over.mul_mul (M := N) (c := b + w + A) (Summit.Model.Over.mem_step (Y.all.one e0) b) (broad.mem (show Cvx _ from cA.congr) (le_of_eq (by push_cast; abel)) mx) y
  rw [z, map_zero, mul_one] at second
  exact eq ▸ first.trans second.symm

structure Mirrors (h : Deg H) (J : ℝ) (D : Set (P → ℝ)) (N : Y'.Mod H) (E : Y.Cx H) : Prop where
  deep : ∃ ω m, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ IsDeep h (26 * ((d + 2) * (J + 1))) ω D N m
  dim ⦃a : Deg H⦄ : In J h a → dim N a = E.obj.chi a
  kernels ⦃a v u : Deg H⦄ : In J h a → Cvx v → IsAmple (Y.all.rich H) (u - v) → Kernels N a v (cost d J * thin (injective Y H) h u E)

set_option maxHeartbeats 800000 in
theorem exists_covered (d : ℕ) [NeZero d] (J1 : 1 ≤ J) : ∀ᶠ K : ℝ in atTop, ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ Λ > 0,
    ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H h D m⦄ ⦃E : Y.Cx H⦄, X.IsBig H → IsAmple (Y.all.rich H) h → 0 < m → IsFine D (K • h) E → HasModulus h ω m E →
      ∃ (N : Y.flat.Mod H) (r : ℝ) (pos : 0 < r) (φ : (Free.module Y pos H).twist h ⟶ N), r * X.vol h = Λ * m ∧ Mirrors h J D N E ∧
        ∀ b, InConvexWindow J h b → dim N b ≤ (Rk (φ.app b).hom.range ⊥).toReal + ε * m := by
  have c := cost_twist_constant_pos d J; have d0 := d.cast_nonneg (α := ℝ); have := Frame.slope_pos d
  filter_upwards [Robustness.Covers.exists_deep_losses d (K := 676 * (26 * ((d + 2) * (J + 1)))) (by positivity)] with K deep ω lim ε ε0
  obtain ⟨θ, tiny, θ0, θ1⟩ := ((((lim.const_mul (cost d J)).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (cost d J * Frame.slope d))).eventually_le_const
    (u := ε / (d + 1) / 2) (by simp; positivity)).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨cost d J ^ 2 / (ε / (d + 1) / 2 * θ ^ d), by positivity, fun P _ X Y H h D m E big am m0 fine mod => ?_⟩
  have ch : Cvx h := am.nef; have vol := Robustness.Covers.vol_pos big am
  obtain ⟨M, deep, same, ker⟩ := deep big am fine mod lim
  replace lim : Tendsto (m * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using lim.const_mul m
  replace same {a} (x : In J h a) := same a (x.mono ch (by nlinarith))
  replace ker {a} (x : In J h a) v : Kernels M a v (cost d J * thin (injective Y H) h v E) := fun t j u => by
    grw [ker a v t, cost_lossAt_le_const_mul_loss am.nef x, loss_le_thin (U := injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)]
  obtain ⟨L⟩ := deep.nonempty_flat big
  have next := deep.next am big (by positivity) L
  have one : In 1 h (-h) := (InConvexWindow.self ch zero_le_one).mem.neg.congr
  have low := one.mono ch J1
  have two : In 1 h (-h + θ • h) := ((InConvexWindow.self ch (sub_pos.2 θ1).le).mem.neg.mono ch (by linarith)).congr
  have pos : 0 < cost d J ^ 2 / (ε / (d + 1) / 2 * θ ^ d) * m / X.vol h := by positivity
  obtain ⟨φ, le⟩ := Free.exists_large_hom (v := θ • h) L big ((deep.mono (K := 2 * (d + 2)) am (by nlinarith)).steady am (by linarith) lim (one.mono ch (by linarith)))
    (ch.smul θ0.le) (Robustness.Covers.vol_pos big (am.smul θ0)) pos (ker low _)
  have mirrors : Mirrors h J D (Summit.Model.Over.spread L.mod) E := ⟨⟨_, _, Robustness.Covers.tendsto_slower lim _, next⟩, fun a x => (Robustness.Covers.dim_next L a).trans (same x),
    fun a v u x cv ⟨δ, δ0, k⟩ => Robustness.Covers.kernels_next L big deep.plain δ0 cv ((ker x u).anti (deep.finite _) (by rwa [← sub_sub]))⟩
  have start : dim (Summit.Model.Over.spread L.mod) (-h + θ • h) ≤ (Rk (φ.app (-h + θ • h + h)).hom.range ⊥).toReal + ε / (d + 1) * m := by
    have slow := le_of_abs_le (chi_sub_le am low ⟨θ0.le, θ1.le⟩ (InConvexWindow.self ch θ0.le).mem E)
    have top {a} (x : In J h a) : dim M a ≤ cost d J * m := by grw [same x, le_of_abs_le (chi_le am x E), mod.size]
    have few : dim M (-h) * (dim M (-h + θ • h) / (cost d J ^ 2 / (ε / (d + 1) / 2 * θ ^ d) * m / X.vol h * X.vol ↑(θ • h))) ≤ ε / (d + 1) / 2 * m := by
      have := Summit.Model.dim_nonneg (M := M) (a := -h)
      grw [Submodule.coe_smul, X.vol_smul ch θ0.le, top (two.mono ch J1), top low]; apply le_of_eq; field_simp
    grw [mod.size] at slow
    grw [show thin _ h (θ • h) E ≤ _ from mod.thin θ ⟨θ0, θ1.le⟩] at le
    rw [neg_add_cancel_comm, mirrors.dim (two.mono ch J1)]
    linarith [same low, mul_le_mul_of_nonneg_right (show _ + _ * θ ≤ _ from tiny) m0.le]
  clear le
  generalize Summit.Model.Over.spread L.mod = N at *
  have natural {a a' b b'} (e : a = a') (e' : b = b') x : N.act a b x ≫ eqToHom (congrArg N.obj e') = eqToHom (congrArg N.obj e) ≫ N.act a' b' x := by subst e e'; simp
  have range {V a a'} (e : a = a') (f : V ⟶ N.obj a) : Rk (f ≫ eqToHom (congrArg N.obj e)).hom.range ⊥ = Rk f.hom.range ⊥ := by subst e; simp
  obtain ⟨ψ, e⟩ : ∃ ψ : (Free.module Y pos H).twist h ⟶ N, ∀ a, Rk (ψ.app a).hom.range ⊥ = Rk (φ.app (a + h)).hom.range ⊥ :=
    ⟨⟨fun a => φ.app (a + h) ≫ eqToHom (congrArg N.obj (add_neg_cancel_right a h)), fun a b x => (φ.comm_assoc (a + h) (b + h) x _).trans
      ((congrArg _ (natural (add_neg_cancel_right a h) (add_neg_cancel_right b h) x)).trans (Category.assoc ..).symm)⟩, fun a => range (add_neg_cancel_right a h) _⟩
  refine ⟨N, _, pos, ψ, div_mul_cancel₀ _ vol.ne', mirrors, fun b win => ?_⟩
  have sum a : (Rk ⊤ (ψ.app a).hom.range).toReal + (Rk (ψ.app a).hom.range ⊥).toReal = dim N a := Rk.real_add_of_le le_top bot_le (next.finite a)
  have gap := (win.add (.self ch (sub_pos.2 θ1).le)).mem.mono (K' := J + 1) ch (by linarith)
  have ample : IsAmple (Y.flat.all.rich H) (b + (1 - θ) • h) := Robustness.Covers.ample_of am (sub_pos.2 θ1) win.1.congr _
  have step := Free.coker_succ_le (𝔸 := ample.axes) (g := -h + θ • h - d • ample.axes.h) ψ (next.exactAt (Y := Y.flat) (p := h) (K := (d + 2) * (J + 1)) am (by positivity)
    (a := -h + θ • h - d • ample.axes.h) (𝔸 := ample.axes) (.mono ((two.add (gap.smul d0).neg).congr (by rw [IsAmple.axes_h]; module)) ch (by nlinarith))
    (.mono (win.mem.congr (by rw [IsAmple.axes_h]; module)) ch (by nlinarith)))
  rw [succ_nsmul, ← add_assoc, sub_add_cancel, IsAmple.axes_h, show -h + θ • h + (b + (1 - θ) • h) = b by module] at step
  replace step := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Summit.Model.Rk_row_ne_top (next.finite _) _ _)) step
  rw [← e, ← sum, add_comm, add_le_add_iff_left] at start
  grw [← sum, add_comm, step, ENNReal.toReal_mul, start, ENNReal.toReal_add (by simp) (by simp)]
  apply le_of_eq; simp; field_simp

end FormsAsCovers.Summit.Far.Long.Wider
