import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.Twists
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InnerAction

noncomputable section
namespace ProPGrothendieck.SO.N
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier ProPGrothendieck.SO.W
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem gl_a (ce : GraphCentralizerStatement) : SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => (∀ s : MulAut F, Continuous s → (∀ v, s ∈ innerOnSubgroup (G.D v)) → (∀ e, IsTwistAlongEdge G e s 1) → s ∈ (conj : F →* _).range) ∧ ∀ e, ∃ ε : Multiplicative ℤ_[p] →* F, Continuous ε ∧ ε (ofAdd 1) = G.c e ∧
    (∀ s, (∀ v, s ∈ innerOnSubgroup (G.D v)) → ∃ z, IsTwistAlongEdge G e s (ε z)) ∧ ∀ s z, IsTwistAlongEdge G e s (ε z) → (∀ z', IsTwistAlongEdge G e s (ε z') → z = z') ∧ (∀ s' z', IsTwistAlongEdge G e s' (ε z') → IsTwistAlongEdge G e (s * s') (ε (z' * z))) ∧
      ∀ (t : MulAut F) (u : ℤ_[p]ˣ), Continuous t → KeepsFlagsWithExponent t u G → IsTwistAlongEdge G e (t * s * t⁻¹) (ε (ofAdd (u * z.toAdd))) := by
  intro p hp F _ _ _ _ _ _ k n g G x p2 pr hG hR
  obtain ⟨c1, c2⟩ := ce p F k n g G x p2 pr hG hR
  have uq : ∀ v (b b' : F), (∀ d ∈ G.D v, b * d * b⁻¹ = b' * d * b'⁻¹) → b = b' := fun v b b' h => by
    have : ∀ d ∈ G.D v, (b⁻¹ * b')⁻¹ * d * (b⁻¹ * b') = d := fun d m => (show _ = b'⁻¹ * (b * d * b⁻¹) * b' by group).trans (by rw [h d m]; group)
    exact inv_mul_eq_one.1 (c1 v _ (hR.1 v v _ fun d m => (this d m).symm ▸ m).2 fun d m => (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans (this d m))).symm)
  refine ⟨fun s cs H h => ?_, fun e => ?_⟩
  · choose a ha using H
    refine ⟨a 0, MulEquiv.ext fun y => by_contra fun o => ?_⟩
    obtain ⟨W, w, i, j⟩ := exists_isClopen_of_totally_separated (i := a 0) (j := s y * a 0 * y⁻¹) fun z => o (mul_inv_eq_of_eq_mul (mul_eq_of_eq_mul_inv z))
    have := hG.2.2.1 (fun v y => LocallyConstant.charFn (ZMod p) w (s y * a v * y⁻¹)) (fun v => (LocallyConstant.isLocallyConstant _).comp_continuous ((cs.mul continuous_const).mul continuous_inv))
      (fun v y d m => by simp [ha v d m, mul_assoc]) (fun e y => by
        obtain ⟨b, u, v⟩ := h e
        rw [uq _ (a (G.vt e)) b fun d m => (ha _ d m).symm.trans (u d m), eq_mul_inv_of_mul_eq (uq _ (b * G.t e) (s (G.t e) * a (G.vo e)) fun d m => by simpa [ha (G.vo e) d m, mul_assoc] using (v d m).symm)]; simp [mul_assoc]) 0 0 y 1
    exact j ((LocallyConstant.charFn_eq_one ..).1 (this.trans ((LocallyConstant.charFn_eq_one ..).2 (by simpa using i))))
  have yc : G.c e = G.t e * (G.y (.inl (e, false)))⁻¹ * (G.t e)⁻¹ := (eq_inv_of_mul_eq_one_right (hG.1.2.1 e)).trans (by group)
  have y0 : G.y (.inl (e, false)) ∈ G.D (G.vo e) := G.hy _
  have l1 : Cyc (G.c e) ≤ G.D (G.vt e) := fun z m => (exists_subtype_mem_cyc pr (hG.1.1 _).1 (y := ⟨_, G.hy _⟩) m).1
  have l0 : ∀ z ∈ Cyc (G.c e), (G.t e)⁻¹ * z * G.t e ∈ G.D (G.vo e) := fun z m => (exists_subtype_mem_cyc pr (hG.1.1 _).1 (y := ⟨_, inv_mem y0⟩) (M.mem_cyc_conj_iff₅.1 (yc ▸ m))).1
  have cc := (hG.2.1.1 e).1.1
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower pr (G.c e) 1
  have εc : ∀ z, ε z ∈ Cyc (G.c e) := fun z => power_mem_aux ⟨ε, cε, e1, rfl⟩
  refine ⟨ε, cε, e1, fun s H => ?_, fun s z ⟨a, a1, a0⟩ => ⟨fun z' ⟨b, b1, b0⟩ => ?_, fun s' z' ⟨b, b1, b0⟩ => ⟨s b * a, fun d m => by simp [b1 d m, a1 d m, mul_assoc], fun d m => by
      rw [mul_apply, b0 d m, show _ * d * _ = b * ε z' * (G.t e * d * (G.t e)⁻¹) * (b * ε z')⁻¹ by group, map_mul, map_mul, a0 d m, map_inv, map_mul, a1 _ (l1 (εc z')), map_mul ε]; group⟩, fun t u ct kp => ?_⟩⟩
  · obtain ⟨a, a1⟩ := H (G.vt e)
    obtain ⟨b, b1⟩ := H (G.vo e)
    obtain ⟨w, w0⟩ : ∃ w, ∀ d ∈ G.D (G.vo e), s (G.t e * d * (G.t e)⁻¹) = a * w * G.t e * d * (a * w * G.t e)⁻¹ := ⟨a⁻¹ * (s (G.t e) * b * (G.t e)⁻¹), fun d m => by simp [b1 d m, mul_assoc]⟩
    obtain ⟨z, q⟩ := exists_padicPower_of_mem_cyc pr ((c2 e _ (M.b0_self _) cc).2 w (by
      have := w0 _ (inv_mem y0)
      rw [← yc, a1 _ (l1 (M.b0_self _)), show _ * _⁻¹ * _ = a * (w * G.c e * w⁻¹) * a⁻¹ by rw [yc]; group, mul_left_inj, mul_right_inj] at this
      exact (mul_eq_of_eq_mul_inv this).symm))
    exact ⟨ofAdd z, a, a1, padicPower_unique q ⟨ε, cε, e1, rfl⟩ ▸ w0⟩
  · obtain rfl := uq _ a b fun d m => (a1 d m).symm.trans (b1 d m)
    have := uq _ _ _ fun d m => (a0 d m).symm.trans (b0 d m)
    rw [mul_left_inj, mul_right_inj, ← div_eq_one, ← map_div] at this
    refine div_eq_one.1 (by_contra fun o => (c2 e _ (M.b0_self _) cc).1 (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ (z / z').toAdd.valuation, pow_pos hp.out.pos _, padicPower_unique ⟨ε, cε, e1, ?_⟩
      (padicPower_trans (u := (z / z').toAdd) ⟨ε, cε, e1, this⟩ (u' := (PadicInt.unitCoeff (x := (z / z').toAdd) o)⁻¹.1) ⟨1, continuous_const, rfl, rfl⟩)⟩))
    rw [← e1, ← map_pow, ← ofAdd_nsmul, mul_comm, Units.inv_mul_eq_iff_eq_mul _ |>.2 (PadicInt.unitCoeff_spec (x := (z / z').toAdd) o)]; simp
  obtain ⟨f, f1, f2⟩ := keeps_flags_vertex_conjugators hG.1 kp
  obtain ⟨d1, m1, p1⟩ := f2 (.inl (e, true))
  obtain ⟨d0, m0, p0⟩ := f2 (.inl (e, false))
  obtain ⟨g1, h1⟩ : ∃ g1, g1 = f (G.vt e) * d1 := ⟨_, rfl⟩
  obtain ⟨g0, h0⟩ : ∃ g0, g0 = f (G.vo e) * d0 := ⟨_, rfl⟩
  replace p1 : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.c e) u (g1⁻¹ * t (G.c e) * g1) := h1 ▸ p1
  have hc : g1⁻¹ * t (G.t e) * g0 * (G.t e)⁻¹ ∈ Cyc (G.c e) := (c2 e _ (power_mem_aux p1) (by simpa [mul_assoc, inv_mul_eq_one] using cc)).2 _ (by
    have := padicPower_unique p1 (yc ▸ padicPower_conj (G.t e) (padicPower_inv_inv (show AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p _ u (g0⁻¹ * t (G.y (.inl (e, false))) * g0) from h0 ▸ p0)))
    show _ = _
    nth_rw 1 [this]
    rw [yc]; simp [mul_assoc])
  have fx : g1⁻¹ * t (ε z) * g1 = ε (ofAdd (u * z.toAdd)) := padicPower_unique (padicPower_trans p1 (by simpa using padicPower_conj g1⁻¹ (padicPower_map t.toMonoidHom ct (u := z.toAdd) ⟨ε, cε, e1, rfl⟩))) ⟨ε, cε, e1, rfl⟩
  have q : ∀ d b, s (t⁻¹ (g1 * d * g1⁻¹)) = b * t⁻¹ (g1 * d * g1⁻¹) * b⁻¹ → (t * s * t⁻¹) d = ((t * s * t⁻¹) g1)⁻¹ * t b * g1 * d * (((t * s * t⁻¹) g1)⁻¹ * t b * g1)⁻¹ := fun d b h => by
    have : (t * s * t⁻¹) (g1 * d * g1⁻¹) = t b * (g1 * d * g1⁻¹) * (t b)⁻¹ := (congrArg t h).trans (by rw [map_mul, map_mul, apply_inv_self, map_inv])
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at this
    rw [this]; group
  refine ⟨_, fun d m => q d a (a1 _ ((f1 (G.vt e) _).2 (by simpa [h1, mul_assoc] using (G.D (G.vt e)).mul_mem (mul_mem m1 m) (inv_mem m1)))), fun d m => (q _ (a * ε z) ?_).trans (by rw [map_mul, inv_mul_eq_iff_eq_mul.1 (eq_mul_inv_of_mul_eq fx)]; group)⟩
  have := a0 ((G.t e)⁻¹ * t⁻¹ (g1 * (G.t e * d * (G.t e)⁻¹) * g1⁻¹) * G.t e) ((f1 ..).2 (by simpa [h0, mul_assoc] using (G.D (G.vo e)).mul_mem (mul_mem m0 (mul_mem (mul_mem (inv_mem (l0 _ hc)) m) (l0 _ hc))) (inv_mem m0)))
  generalize t⁻¹ (g1 * (G.t e * d * (G.t e)⁻¹) * g1⁻¹) = y at this ⊢
  simpa [mul_assoc, -map_mul] using this
theorem gl_of (ce : GraphCentralizerStatement) : ActionsDifferByEdgeTwists := by
  intro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR E _ _ _ κ κ' u c c' h
  obtain ⟨t0, t⟩ := gl_a ce p F k n g G x p2 pr hG hR
  choose ε cε e1 a b using t
  choose φ hφ using fun e i => a i _ (h e).2
  have cc : Continuous fun z : E × F => (κ' z.1 * (κ z.1)⁻¹) z.2 := (c'.comp (continuous_fst.prodMk (c.comp (continuous_inv.prodMap continuous_id)))).congr fun z => by simp
  refine ⟨fun e i => (φ e i).toAdd, continuous_pi fun i => continuous_iff_isClosed.2 fun C o => ?_, fun e => ⟨fun e' => funext fun i => ((b i _ _ (hφ _ i)).1 (ofAdd (u e * (φ e' i).toAdd) * φ e i) (by
    convert (b i _ _ (hφ e i)).2.1 _ _ ((b i _ _ (hφ e' i)).2.2 _ _ (c.comp (.prodMk_right e)) (h e).1) using 1; simp [mul_assoc])).trans (mul_comm ..), ⟨fun z => t0 _ (cc.comp (.prodMk_right e)) (h e).2 fun i => by
      simpa [show φ e i = 1 from congrFun z i] using hφ e i, fun ⟨q, w⟩ => funext fun i => (b i _ _ (hφ e i)).1 1 (w ▸ ⟨q, fun _ _ => rfl, by simp [mul_assoc]⟩)⟩, fun i => ⟨_, ⟨ε i, cε i, e1 i, rfl⟩, hφ e i⟩⟩⟩
  have v : ∀ y, Continuous fun z : E × ℤ_[p] × F => (κ' z.1 * (κ z.1)⁻¹) y := fun y => cc.comp (continuous_fst.prodMk continuous_const)
  have v' : Continuous fun z : E × ℤ_[p] × F => ε i (ofAdd z.2.1) := (cε i).comp continuous_snd.fst
  convert isClosedMap_fst_of_compactSpace _ ((o.preimage continuous_snd.fst).inter ((isClosed_biInter fun d (_ : d ∈ (G.D (G.vt i) : Set F)) => isClosed_eq (v d) (g := fun z => z.2.2 * d * z.2.2⁻¹) (by fun_prop)).inter
    (isClosed_biInter fun d (_ : d ∈ (G.D (G.vo i) : Set F)) => isClosed_eq (v (G.t i * d * (G.t i)⁻¹)) (g := fun z => z.2.2 * ε i (ofAdd z.2.1) * G.t i * d * (z.2.2 * ε i (ofAdd z.2.1) * G.t i)⁻¹) (by fun_prop)))) using 1
  exact Set.ext fun y => ⟨fun o => (hφ y i).elim fun a w => ⟨(y, _, a), ⟨o, Set.mem_iInter₂.2 w.1, Set.mem_iInter₂.2 w.2⟩, rfl⟩, by
    rintro ⟨y, ⟨o, j, l⟩, rfl⟩; exact Set.mem_of_eq_of_mem (s := C) (y := y.2.1) (x := (φ y.1 i).toAdd) ((b i _ _ (hφ _ i)).1 (ofAdd y.2.1) ⟨_, Set.mem_iInter₂.1 j, Set.mem_iInter₂.1 l⟩) o⟩
end ProPGrothendieck.SO.N
