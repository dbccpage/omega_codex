import Gln.GaussianModel.Arakelov.Places.Orbits

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground
open Maass.Reduction.ValuationRanks.Valuations (ord ScalesPos)
open Maass.Remote (rkAt monotone_rkAt)
variable [Ground] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {X : L.Sub ι} {z : Z} {s : Option Nat.Primes} {o : Over s v}

theorem fixes_inv (h : Fixes z v) : Fixes z⁻¹ v := fun _ _ _ m => by rw [← h (act_mem _ m), ← act_mul _ _ m, mul_inv_cancel, act_one m]

theorem isClosed_fixes (v) : IsClosed {z | Fixes z v} := isClosed_of_closure_subset fun _ h _ _ X m =>
  closure_minimal (t := {z | val v (act z X) = val v X}) (fun _ (k : Fixes _ v) => k m) (isClosed_eq ((val v).continuous.comp (continuous_act m)) continuous_const) h

theorem frequently_rational (e : periods v = QuaternionForms.Cone.Spot.periods s) (fix : Fixes z v) : ∃ᶠ w in 𝓝 z, Fixes w v ∧ ∃ r : ℚ, modulus w = r := by
  obtain _ | p := s; swap
  · obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (e.le fix.period)
    exact fun h => h.self_of_nhds ⟨fix, p.1 ^ k, by rw [modulus_apply, ← e, zsmul_eq_mul, ← Real.log_zpow, Real.exp_log (zpow_pos (mod_cast p.2.pos) _)]; simp⟩
  obtain ⟨w, m, k⟩ : z.1 ∈ Prod.fst '' closure {w : Z | Fixes w v ∧ ∃ r : ℚ, modulus w = r} := isClosedMap_fst_of_compactSpace.closure_image_subset _ <| mem_closure_iff.2 fun U o m => by
    obtain ⟨r, t, m, k⟩ := Rat.denseRange_cast.exists_mem_open (Real.isOpenEmbedding_exp.isOpenMap _ (o.preimage continuous_ofAdd)) ⟨_, z.1.toAdd, m, rfl⟩
    obtain ⟨w, mod, fix⟩ := exists_fixes (t := t) (e.ge trivial)
    exact ⟨_, m, w, ⟨fix, r, mod.trans k⟩, Real.exp_injective mod⟩
  have h := fix.mul (fixes_inv (closure_minimal (fun _ => And.left) (isClosed_fixes v) m))
  exact ((continuous_const_mul (z * w⁻¹)).tendsto' w z (by simp)).frequently ((mem_closure_iff_frequently.1 m).mono fun u a => ⟨h.mul a.1, by simpa [modulus_apply, k] using a.2⟩)

theorem Measures.scales (h : Measures o) (e : periods v = QuaternionForms.Cone.Spot.periods s) (f : Mat ι κ) (x : Kbar X) (fix : Fixes z v) (a) :
    tailOf f (act z X) v (modulus z * a) = tailOf f X v a := by
  wlog a0 : 0 ≤ a generalizing a
  · have zero {a} (l : a ≤ 0) (X) : tailOf f X v a = tailOf f X v 0 := congrFun (Continuous.ext_on Degrees.dense (continuous_tailOf f v a) (continuous_tailOf f v 0)
      fun _ b => by simp [tailOf_eq f b, tail, ENNReal.ofReal_of_nonpos l]) X
    rw [zero (le_of_not_ge a0), zero (mul_nonpos_of_nonneg_of_nonpos (modulus_pos z).le (le_of_not_ge a0)), ← this 0 le_rfl, mul_zero]
  have key {z X a} (x : Kbar X) (fix : Fixes z v) (a0 : 0 ≤ a) : rkAt v a f X ≤ rkAt v (modulus z * a) f (act z X) :=
    ge_of_tendsto ((continuousWithinAt_rkAt ..).mono Set.Ioi_subset_Ici_self) <| eventually_mem_nhdsWithin.mono fun b l =>
      isClosed_Ici.mem_of_frequently_of_tendsto (((frequently_rational e fix).and_eventually (ContinuousAt.eventually_lt (f := (modulus · * a))
        (((continuous_toAdd.comp continuous_fst).rexp.mul_const a).continuousAt) continuousAt_const l)).mono fun _ k => h.rkAt_le k.1.1 k.1.2 f x a0 k.2)
        (((Maass.Remote.continuous_rkAt v b f).comp (continuous_act x)).tendsto z)
  have := key (act_mem z x) (fixes_inv fix) (mul_nonneg (modulus_pos z).le a0)
  rw [← mul_assoc, ← _root_.map_mul, ← act_mul _ _ x, inv_mul_cancel, act_one x, _root_.map_one, one_mul] at this
  exact sub_right_inj.1 (this.antisymm (key x fix a0))

theorem Measures.finite (h : Measures o) (e : periods v = QuaternionForms.Cone.Spot.periods s) (f : Mat ι κ) (x : Kbar X) :
    Tendsto (tailOf f X v) atTop (𝓝 (Nat.card κ - rk (X.map f))) := by
  obtain ⟨u, (m : Kbar u.1.graph), lies⟩ := h.hasScale one_lt_two
  have general {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} (x : Kbar X) : ∀ᵐ v, ∀ (o : Over s v) z, (powers o).General f (act z X) :=
    (ae_orbit x (P := fun v Y => ∀ o : Over s v, (powers o).General f Y) fun _ => (numbers s).ae_general f _).mono fun _ h o z =>
      closure_minimal (s := {Y | ∀ o : Over s _, (powers o).General f Y}) (t := {Y | (powers o).General f Y}) (fun _ k => k o) ((powers o).isClosed_general f) (h z)
  obtain ⟨v', o', a, b, e'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ((isOpen_over s).measure_ne_zero volume ⟨v, o⟩)
    (ae_restrict_of_ae ((general f x).and ((general .snd m).and ae_periods)))
  obtain ⟨z, agree⟩ := exists_agree (e.trans_ne (periods_ne s)) ((e'.1 s o').trans e.symm)
  obtain ⟨small, large⟩ := b o' z
  rw [agree.same.rk_map _ m, show val v u.1.graph = _ from (powers o).hasValue_zero lies.1 one_pos, ← relImage_top, ← Lin.Map.image, Lin.Map.image_zero, rk_bot] at small
  rw [← PHom.map_map _ _ m, ← relImage_top, ← Lin.Map.image, show u.1.image ⊤ = ⊤ from u.1.surjective_iff.1 (Lin.Map.isUnit_iff.1 u.isUnit).2] at large
  rw [← PHom.graph_onMap _ m] at small large
  obtain ⟨t, pos, mul⟩ := h.hasScale.exists_multiplies (ϖ' := powers o') agree.same m lies one_pos
    ((eventually_mem_nhdsWithin.and (small.eventually_lt_const one_pos)).exists.imp fun _ k => ⟨k.1, k.2.trans_eq' ((powers o').rOn_graph _ k.1)⟩)
    (((eventually_gt_atTop 0).and (large.eventually_const_lt (u := 0) (by simp))).exists.imp fun _ k => k.2.trans_eq ((powers o').rOn_graph _ k.1))
  have lim := (mul.rOn constants_le agree.same f x).tendsto pos (.inr rfl) (a o' z).large
  rw [← PHom.map_map _ _ x, (act z).rk_eq (Class.map _ x)] at lim
  have : ScalesPos (ord (spot s) v)⁻¹ (rkAt v · f X) ((powers o).rOn · X (.ofMat f)) := fun a b p l => by
    simpa [o.ne'] using! ((numbers s).scalesPos o f X (mul_pos (inv_pos.2 o) p) (mul_lt_mul_of_pos_left l (inv_pos.2 o))).symm
  simpa [rkAt] using (this.tendsto (inv_pos.2 o) (.inr rfl) lim).const_sub (Nat.card κ : ℝ)

end Arakelov.Places
