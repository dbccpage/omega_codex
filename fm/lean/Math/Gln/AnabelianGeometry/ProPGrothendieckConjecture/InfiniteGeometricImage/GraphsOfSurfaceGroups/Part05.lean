import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem tw_of (ce : GraphCentralizerStatement) : GraphTwists := by
  intro p hp F _ _ _ _ _ _ k n g G x p2 pr hG hR τ s q u N N0 ⟨cτ, cs, rel⟩ inf kp H
  obtain ⟨c1, c2⟩ := ce p F k n g G x p2 pr hG hR
  obtain ⟨f, f1, f2⟩ := keeps_flags_vertex_conjugators hG.1 kp
  choose a ha using H
  have uq : ∀ v (b b' : F), (∀ d ∈ G.D v, b * d * b⁻¹ = b' * d * b'⁻¹) → b = b' := fun v b b' h => by
    have : ∀ d ∈ G.D v, (b⁻¹ * b')⁻¹ * d * (b⁻¹ * b') = d := fun d m => (show _ = b'⁻¹ * (b * d * b⁻¹) * b' by group).trans (by rw [h d m]; group)
    exact inv_mul_eq_one.1 (c1 v _ (hR.1 v v _ fun d m => (this d m).symm ▸ m).2 fun d m => (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans (this d m))).symm)
  obtain ⟨e, w1⟩ : ∃ e, (a (G.vt e))⁻¹ * (τ (ofAdd N) (G.t e) * a (G.vo e) * (G.t e)⁻¹) ≠ 1 := by_contra fun h => inf N N0 ⟨a 0, MulEquiv.ext fun y => by_contra fun o => by
    obtain ⟨W, w, i, j⟩ := exists_isClopen_of_totally_separated (i := a 0) (j := τ (ofAdd N) y * a 0 * y⁻¹) fun z => o (mul_inv_eq_of_eq_mul (mul_eq_of_eq_mul_inv z))
    have := hG.2.2.1 (fun v y => LocallyConstant.charFn (ZMod p) w (τ (ofAdd N) y * a v * y⁻¹)) (fun v => (LocallyConstant.isLocallyConstant _).comp_continuous (((cτ.comp (.prodMk_right _)).mul continuous_const).mul continuous_inv))
      (fun v y d m => by simp [ha v d m, mul_assoc]) (fun e y => by rw [inv_mul_eq_one.1 (not_not.1 (not_exists.1 h e))]; simp [mul_assoc]) 0 0 y 1
    exact j ((LocallyConstant.charFn_eq_one ..).1 (this.trans ((LocallyConstant.charFn_eq_one ..).2 (by simpa using i))))⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (a (G.vt e))⁻¹ * (τ (ofAdd N) (G.t e) * a (G.vo e) * (G.t e)⁻¹) := ⟨_, rfl⟩
  rw [← hw] at w1
  have yc : G.c e = G.t e * (G.y (.inl (e, false)))⁻¹ * (G.t e)⁻¹ := (eq_inv_of_mul_eq_one_right (hG.1.2.1 e)).trans (by group)
  have y0 : G.y (.inl (e, false)) ∈ G.D (G.vo e) := G.hy _
  have l1 : Cyc (G.c e) ≤ G.D (G.vt e) := fun z m => (exists_subtype_mem_cyc pr (hG.1.1 _).1 (y := ⟨_, G.hy _⟩) m).1
  have l0 : ∀ z ∈ Cyc (G.c e), (G.t e)⁻¹ * z * G.t e ∈ G.D (G.vo e) := fun z m => (exists_subtype_mem_cyc pr (hG.1.1 _).1 (y := ⟨_, inv_mem y0⟩) (M.mem_cyc_conj_iff₅.1 (yc ▸ m))).1
  have cc := (hG.2.1.1 e).1.1
  have wc : w ∈ Cyc (G.c e) := (c2 e _ (M.b0_self _) cc).2 w (by
    have := ha _ _ (l1 (M.b0_self _))
    rw [yc, map_mul, map_mul, ha _ _ (inv_mem y0), map_inv] at this
    rw [hw, yc]
    exact (show _ = (a (G.vt e))⁻¹ * (τ (ofAdd N) (G.t e) * (a (G.vo e) * (G.y (.inl (e, false)))⁻¹ * (a (G.vo e))⁻¹) * (τ (ofAdd N) (G.t e))⁻¹) * (τ (ofAdd N) (G.t e) * a (G.vo e) * (G.t e)⁻¹) by group).trans (by rw [this]; group))
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower pr w 1
  have εc : ∀ z, ε (ofAdd z) ∈ Cyc (G.c e) := fun z => M.b0_min wc (power_mem_aux ⟨ε, cε, e1, rfl⟩)
  have w0 : ∀ d ∈ G.D (G.vo e), τ (ofAdd N) (G.t e * d * (G.t e)⁻¹) = a (G.vt e) * w * G.t e * d * (a (G.vt e) * w * G.t e)⁻¹ := fun d m => by simp [hw, ha _ d m, mul_assoc]
  obtain ⟨b, b1, b0⟩ := as_all (P := fun z : ℤ_[p] => ∃ b, (∀ d ∈ G.D (G.vt e), τ (ofAdd (z * N)) d = b * d * b⁻¹) ∧ ∀ d ∈ G.D (G.vo e), τ (ofAdd (z * N)) (G.t e * d * (G.t e)⁻¹) = b * ε (ofAdd z) * G.t e * d * (b * ε (ofAdd z) * G.t e)⁻¹) (by
    have c : ∀ y, Continuous fun z : ℤ_[p] × F => τ (ofAdd (z.1 * N)) y := fun y => cτ.comp ((show Continuous fun z : ℤ_[p] × F => z.1 * N by fun_prop).prodMk continuous_const)
    have c' : Continuous fun z : ℤ_[p] × F => ε (ofAdd z.1) := cε.comp continuous_fst
    convert isClosedMap_fst_of_compactSpace _ ((isClosed_biInter fun d (_ : d ∈ (G.D (G.vt e) : Set F)) => isClosed_eq (c d) (g := fun z => z.2 * d * z.2⁻¹) (by fun_prop)).inter
      (isClosed_biInter fun d (_ : d ∈ (G.D (G.vo e) : Set F)) => isClosed_eq (c (G.t e * d * (G.t e)⁻¹)) (g := fun z => z.2 * ε (ofAdd z.1) * G.t e * d * (z.2 * ε (ofAdd z.1) * G.t e)⁻¹) (by fun_prop))) using 1
    ext; simp [-map_mul, -mul_inv_rev]) ⟨1, by simp, by simp⟩ (fun z ⟨b, i, j⟩ => ⟨τ (ofAdd (z * N)) (a (G.vt e)) * b, fun d m => by
      rw [add_one_mul, ofAdd_add, map_mul, mul_apply, ha _ d m]; simp [i d m, mul_assoc], fun d m => by
      rw [add_one_mul, ofAdd_add, map_mul τ, mul_apply, w0 d m, show _ * d * _ = a (G.vt e) * w * (G.t e * d * (G.t e)⁻¹) * (a (G.vt e) * w)⁻¹ by group, map_mul, map_mul, j d m, map_inv, map_mul, i w (l1 wc), add_comm, ofAdd_add, map_mul ε, e1]; group⟩) q
  obtain ⟨d1, m1, p1⟩ := f2 (.inl (e, true))
  obtain ⟨d0, m0, p0⟩ := f2 (.inl (e, false))
  obtain ⟨g1, h1⟩ : ∃ g1, g1 = f (G.vt e) * d1 := ⟨_, rfl⟩
  obtain ⟨g0, h0⟩ : ∃ g0, g0 = f (G.vo e) * d0 := ⟨_, rfl⟩
  replace p1 : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.c e) u (g1⁻¹ * s (G.c e) * g1) := h1 ▸ p1
  have hc : g1⁻¹ * s (G.t e) * g0 * (G.t e)⁻¹ ∈ Cyc (G.c e) := (c2 e _ (power_mem_aux p1) (by simpa [mul_assoc, inv_mul_eq_one] using cc)).2 _ (by
    have := padicPower_unique p1 (yc ▸ padicPower_conj (G.t e) (padicPower_inv_inv (show AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p _ u (g0⁻¹ * s (G.y (.inl (e, false))) * g0) from h0 ▸ p0)))
    show _ = _
    nth_rw 1 [this]
    rw [yc]; simp [mul_assoc])
  obtain ⟨r, hr⟩ := rel N
  replace hr : ∀ y, s (τ (ofAdd N) y) = r * τ (ofAdd (q * N)) (s y) * r⁻¹ := fun y => by simpa using (DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.1 hr) (s y)).symm
  have k1 : s (a (G.vt e)) * g1 = r * τ (ofAdd (q * N)) g1 * b := uq _ _ _ fun d m => by
    have := hr (s⁻¹ (g1 * d * g1⁻¹))
    rw [ha _ _ ((f1 (G.vt e) _).2 (by simpa [h1, mul_assoc] using (G.D (G.vt e)).mul_mem (mul_mem m1 m) (inv_mem m1)))] at this
    simpa [b1 d m, mul_assoc] using this
  have k0 : s (a (G.vt e) * w) * g1 * G.t e = r * τ (ofAdd (q * N)) g1 * b * ε (ofAdd q) * G.t e := uq _ _ _ fun d m => by
    have := hr (G.t e * ((G.t e)⁻¹ * s⁻¹ (g1 * (G.t e * d * (G.t e)⁻¹) * g1⁻¹) * G.t e) * (G.t e)⁻¹)
    rw [w0 _ ((f1 ..).2 (by simpa [h0, mul_assoc] using (G.D (G.vo e)).mul_mem (mul_mem m0 (mul_mem (mul_mem (inv_mem (l0 _ hc)) m) (l0 _ hc))) (inv_mem m0))), show G.t e * (_ * _ * G.t e) * _ = s⁻¹ (g1 * (G.t e * d * (G.t e)⁻¹) * g1⁻¹) by group,
      apply_inv_self, map_mul (τ _), map_mul (τ _), b0 d m] at this
    simpa [mul_assoc] using this
  have := padicPower_unique (as_ex pr (conj g1⁻¹ * s).toMonoidHom (show Continuous fun y => g1⁻¹ * s y * g1⁻¹⁻¹ by fun_prop) (u := u) (by simpa using p1) wc) ⟨ε, cε, e1, rfl⟩
  replace : ε (ofAdd (q - u)) = 1 := by
    rw [ofAdd_sub, map_div, div_eq_one, ← this]
    rw [← k1, mul_left_inj] at k0
    simpa [mul_assoc] using (inv_mul_eq_iff_eq_mul.2 k0).symm
  refine Units.ext (sub_eq_zero.1 (by_contra fun o => (c2 e w wc w1).1 (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ (q - u : ℤ_[p]).valuation, pow_pos hp.out.pos _, padicPower_unique ⟨ε, cε, e1, ?_⟩
    (padicPower_trans ⟨ε, cε, e1, this⟩ (u' := (PadicInt.unitCoeff o)⁻¹.1) ⟨1, continuous_const, rfl, rfl⟩)⟩)))
  rw [← e1, ← map_pow, ← ofAdd_nsmul, mul_comm, Units.inv_mul_eq_iff_eq_mul _ |>.2 (PadicInt.unitCoeff_spec o)]; simp
end ProPGrothendieck.SO.SurfaceGraphMultiplier
