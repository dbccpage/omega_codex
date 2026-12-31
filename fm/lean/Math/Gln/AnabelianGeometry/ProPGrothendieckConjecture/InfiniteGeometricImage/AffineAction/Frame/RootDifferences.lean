import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.OpenSubgroup

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ}
theorem tendsto_padic_log_difference_quotient (nq : ‖(q : ℤ_[p]) - 1‖ < 1) : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (zC p q ^ p ^ i - 1)) atTop (𝓝 (lm p (zC p q))) := by
  obtain ⟨c, a, e, -⟩ := fr_q nq
  rw [e]
  exact (((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl
variable (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1) (o : IsOpen (U : Set Y.Q))
include tp hs ht nq o
theorem mem_saturated_image_iff_log_kernel_forms_vanish {y} : y ∈ SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) U ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg (τ (ofAdd 1)) l = 0 → l y = 0 := by
  refine ⟨fun m => ?_, fun a => Subgroup.subset_closure ⟨a.1, fun l h w => a.2 l h (w _ (Subgroup.mem_zpowers _))⟩⟩
  induction m using Subgroup.closure_induction with
  | mem y a => exact ⟨a.1, fun l h w => a.2 l h (by
      rintro _ ⟨n, rfl⟩
      have := (fr_op tp hs ht nq o).2.2 n l h
      rw [w, smul_zero] at this
      rw [← this]; congr 1
      simp [← map_zpow, ← ofAdd_zsmul])⟩
  | one => exact ⟨one_mem _, fun l h _ => form_apply_one_eq_zero h⟩
  | mul a b _ _ i j => exact ⟨mul_mem i.1 j.1, fun l h w => by rw [h.2.2 _ i.1 _ j.1, i.2 l h w, j.2 l h w, add_zero]⟩
  | inv a _ i => exact ⟨inv_mem i.1, fun l h w => by rw [form_apply_inv h i.1, i.2 l h w, neg_zero]⟩
theorem fr_st : IsSaturatedLatticePreimage U (SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) U) := fun y => ⟨fun a => ⟨((mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq o).1 a).1, fun _ _ z => z y a⟩,
  fun a => (mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq o).2 ⟨a.1, fun l h w => a.2 l h fun _ m => ((mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq o).1 m).2 l h w⟩⟩
theorem fr_w2 (ke : IsOpenInvariant s U) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (w : lg (τ (ofAdd 1)) l = 0) : IsZeroExtendedHom U (l ∘ s) ∧ lg (τ (ofAdd 1)) (l ∘ s) = 0 := ⟨isForm_comp_of_isOpenInvariant h hs.1 ke, by rw [(fr_op tp hs ht nq o).2.1 ke l h, w]; ext; simp⟩
theorem fr_w3 {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (w : lg (τ (ofAdd 1)) l = 0) : IsZeroExtendedHom U (lg s l) ∧ lg (τ (ofAdd 1)) (lg s l) = 0 := ⟨log_form_isForm hs o h, by simpa [w, log_zero_form] using (fr_op tp hs ht nq o).1 l h⟩
theorem log_root_difference_eq_log_multiplier_mul (ke : IsOpenInvariant s U) {z : ℤ_[p]} {d} (dU : d ∈ U) (e : s * τ (ofAdd z) * s⁻¹ = conj d * τ (ofAdd ((q : ℤ_[p]) * z))) (kb : Kb U (τ (ofAdd z)) (SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) U)) {r} {c : Fin r → U}
    (rt : SO.U.HasRootsOnCharacters U (τ (ofAdd z)) (SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) U) c) (i j) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (w : lg (τ (ofAdd 1)) l = 0) : lg s l ((c i : Y.Q) * (c j : Y.Q)⁻¹) = lm p (zC p q) * l ((c i : Y.Q) * (c j : Y.Q)⁻¹) := by
  have mB := fun {y} => mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq o (y := y)
  have W2 := fun {l} => fr_w2 tp hs ht nq o ke (l := l)
  have W3 := fun {l} => fr_w3 tp hs ht nq o (l := l)
  have ta := tendsto_padic_log_difference_quotient nq
  generalize hB : SaturatedLogarithmImage (.zpowers (τ (ofAdd 1))) U = B at *
  generalize hk : τ (ofAdd z) = k at *
  generalize lm p (zC p q) = L at *
  by_cases y0 : (c i : Y.Q) * (c j : Y.Q)⁻¹ ∈ B
  · rw [(mB.1 y0).2 l h w, (mB.1 y0).2 _ (W3 h w).1 (W3 h w).2, mul_zero]
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨a', a1, a2⟩ := mem_closure_iff_seq_limit.1 (PadicInt.denseRange_natCast (q : ℤ_[p]))
  choose a a1 using a1
  obtain rfl : (fun ν => ((a ν : ℕ) : ℤ_[p])) = a' := funext a1
  have al : Tendsto (fun ν => (a ν : ℂ_[p])) (hyperfilter ℕ) (𝓝 (zC p q)) := (((SurfaceActionWeightCriterion.continuous_zC.tendsto _).comp a2).congr fun ν => map_natCast _ _).mono_left Nat.hyperfilter_le_atTop
  have tn : ∀ y, Tendsto (fun ν => (conj d * k ^ a ν) y) atTop (𝓝 ((s * k * s⁻¹) y)) := fun y => by
    rw [e]
    have := (tp.1.tendsto (ofAdd ((q : ℤ_[p]) * z), y)).comp (((continuous_ofAdd.tendsto _).comp (a2.mul_const z)).prodMk_nhds (tendsto_const_nhds (x := y)))
    refine ((this.const_mul d).mul_const d⁻¹).congr fun ν => ?_
    rw [← hk, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]; rfl
  have lm' : ∀ f : ℕ → U, ∃ u, Tendsto f (hyperfilter ℕ) (𝓝 u) := fun f => (isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (by simp)).imp fun _ a => a.2
  choose u hu using fun i => lm' fun ν => ⟨d, dU⟩ * c i ^ a ν
  let s' : U →* U := (s.toMonoidHom.comp U.subtype).codRestrict U fun y => (ke.2 y).2 y.2
  have cs : Continuous s' := (hs.1.comp continuous_subtype_val).subtype_mk _
  have ss : Function.Surjective s' := fun y => ⟨⟨s⁻¹ y, (ke.inv.2 y).2 y.2⟩, Subtype.ext (apply_inv_self _ s _)⟩
  let κ : U → U := fun y => ⟨k y, (kb.2 y).1.2 y.2⟩
  obtain ⟨ψ, c1, c2, c3⟩ := exists_continuous_character_separating_finset₂ o (hB ▸ fr_st tp hs ht nq o) (insert (c i * (c j)⁻¹) (Finset.univ.image₂ (fun i j => u i * (s' (c j))⁻¹) Finset.univ))
  have c4 : ψ (c i * (c j)⁻¹) ≠ 1 := fun e => y0 (c3 _ (by simp) e)
  have ψ1 : ψ ≠ 1 := fun e => c4 (by rw [e]; rfl)
  have ψκ : ∀ y, ψ (κ y) = ψ y := fun y => by rw [← inv_mul_cancel_right (κ y) y, map_mul, show ψ (κ y * y⁻¹) = 1 from c2 ((kb.2 y).2 y.2), one_mul]
  have key : ∀ i, ∃ j, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg (τ (ofAdd 1)) l = 0 → l (s (c j)) = l d + zC p q * l (c i) := fun i => by
    obtain ⟨f, f1, f2, b, f3⟩ := (tfE_iff_exists_eq_apply o kb rt (k' := κ) (fun _ => rfl) c1 ψ1 c2 _).2 ⟨i, rfl⟩
    obtain ⟨g1, g2⟩ := mem_Zc_iff_continuous_cocycle.1 f1
    have bc : ∀ {b : ℂ_[p]}, (fun y => b * (ψ y - 1)) ∈ TwistedCoboundaries ψ := Submodule.mem_span_singleton.2 ⟨_, rfl⟩
    have pw : ∀ m : ℕ, ∃ b, ∀ y, f (κ^[m] y) = ψ (c i) ^ m * f y + b * (ψ y - 1) ∧ ψ (κ^[m] y) = ψ y ∧ (κ^[m] y : Y.Q) = (k ^ m) y := fun m => by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ob => exact ob.elim fun b' ob => ⟨ψ (c i) * b' + b, fun y => by
          rw [Function.iterate_succ_apply', f3, ψκ, (ob y).1, (ob y).2.1, pow_succ' k, MulAut.mul_apply, ← (ob y).2.2]; exact ⟨by ring, rfl, rfl⟩⟩
    have : FiniteDimensional ℂ_[p] (TwistedCoboundaries ψ) := FiniteDimensional.span_singleton ℂ_[p] fun y => ψ y - 1
    obtain ⟨b, e1⟩ := Submodule.mem_span_singleton.1 ((TwistedCoboundaries ψ).closed_of_finiteDimensional.mem_of_tendsto (b := hyperfilter ℕ) (f := fun ν (y : U) => lex f ((conj d * k ^ a ν) y) - ψ (⟨d, dU⟩ * c i ^ a ν) * f y) (x := fun y : U => lex f ((s * k * s⁻¹) y) - ψ (u i) * f y)
      (tendsto_pi_nhds.2 fun y => ((((continuous_extension_by_zero o g1).tendsto _).comp (tn y)).mono_left Nat.hyperfilter_le_atTop).sub (((c1.tendsto _).comp (hu i)).mul_const _)) (.of_forall fun ν => by
        obtain ⟨b, ob⟩ := pw (a ν)
        refine Set.mem_of_eq_of_mem (funext fun y => ?_) (bc (b := ψ ⟨_, dU⟩ * b - f ⟨_, dU⟩))
        have e := g2 (⟨_, dU⟩ * κ^[a ν] y * ⟨_, dU⟩⁻¹) ⟨_, dU⟩
        rw [inv_mul_cancel_right, g2, map_mul, map_mul, mul_right_comm (ψ ⟨_, dU⟩), ← map_mul, mul_inv_cancel, map_one, one_mul, (ob y).1, (ob y).2.1] at e
        rw [MulAut.mul_apply, ← (ob y).2.2, show lex f (conj d _) = _ from lex_in f (⟨_, dU⟩ * κ^[a ν] y * ⟨_, dU⟩⁻¹), map_mul, map_pow]
        linear_combination -e))
    obtain ⟨j, e2⟩ := (tfE_iff_exists_eq_apply o kb rt (k' := κ) (fun _ => rfl) (ψ := ψ.comp s') (c1.comp cs) (fun ob => c4 ((ss (c _ * (c _)⁻¹)).elim fun y e => e ▸ DFunLike.congr_fun ob y))
      (fun y m => c2 (show (s' y).1 ∈ B from mB.2 ⟨(s' y).2, fun l h w => (mB.1 m).2 _ (W2 h w).1 (W2 h w).2⟩)) (ψ (u i))).1 ⟨f ∘ s', mem_Zc_iff_continuous_cocycle.2 ⟨g1.comp cs, fun x y => by simp [g2]⟩, fun ob => f2 (by
        obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 ob
        exact Submodule.mem_span_singleton.2 ⟨b, funext (ss.forall.2 (congrFun e))⟩), b, fun y => by
        have := congrFun e1 (s' y)
        rw [show (s * k * s⁻¹) (s' y).1 = (s' (κ y)).1 by simp [s', κ], lex_in] at this
        exact eq_add_of_sub_eq' this.symm⟩
    refine ⟨j, fun l h w => ?_⟩
    have := (mB.1 (c3 _ (Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem (Finset.mem_univ i) (Finset.mem_univ j))) (by rw [map_mul, e2, MonoidHom.comp_apply, ← map_mul, mul_inv_cancel, map_one]))).2 l h w
    rw [Subgroup.coe_mul, h.2.2 _ (u i).2 _ (s' (c j))⁻¹.2, Subgroup.coe_inv, form_apply_inv h (s' (c j)).2, add_neg_eq_zero] at this
    have cl := h.1.comp (continuous_subtype_val (p := (· ∈ U)))
    exact this.symm.trans (tendsto_nhds_unique ((cl.tendsto _).comp (hu i)) (((al.mul_const _).const_add (l d)).congr fun ν => by
      simp only [Function.comp_apply, Subgroup.coe_mul, h.2.2 _ dU _ (pow_mem (c i).2 _), Subgroup.coe_pow, SO.U.u_n h (c i).2, nsmul_eq_mul]))
  choose π hπ using key
  have it : ∀ (m : ℕ) (l : Y.Q → ℂ_[p]) i j, IsZeroExtendedHom U l → lg (τ (ofAdd 1)) l = 0 → l ((s ^ m) (c (π^[m] i))) - l ((s ^ m) (c (π^[m] j))) = zC p q ^ m * (l (c i) - l (c j)) := fun m => by
    induction m with
    | zero => simp
    | succ m ob => intro l i j h w; rw [pow_succ' s]; exact (ob _ (π i) (π j) (W2 h w).1 (W2 h w).2).trans (by rw [Function.comp_apply, Function.comp_apply, hπ i l h w, hπ j l h w]; ring)
  obtain ⟨⟨i', j'⟩, e1⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ) (P := fun (z : Fin r × Fin r) ν => π^[p ^ ν] i = z.1 ∧ π^[p ^ ν] j = z.2)).1 (.of_forall fun ν => ⟨(_, _), rfl, rfl⟩)
  have t1 := fun y => (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf hs y).mono_left Nat.hyperfilter_le_atTop
  have e2 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg (τ (ofAdd 1)) l = 0 → l (c i') - l (c j') = l (c i) - l (c j) := fun l h w => tendsto_nhds_unique_of_eventuallyEq (((h.1.tendsto _).comp (t1 _)).sub ((h.1.tendsto _).comp (t1 _)))
    (by simpa using ((tendsto_sub_nhds_zero_iff.1 (le_lim (p := p) (f := fun i => zC p q ^ p ^ i - 1) ta)).mono_left Nat.hyperfilter_le_atTop).mul_const (l (c i) - l (c j))) (e1.mono fun ν ob => by simpa [ob.1, ob.2] using it (p ^ ν) l i j h w)
  have e3 : lg s l (c i') - lg s l (c j') = L * (l (c i') - l (c j')) := tendsto_nhds_unique_of_eventuallyEq ((((continuous_log_and_tendsto_difference_quotient hs o h).2 _).sub ((continuous_log_and_tendsto_difference_quotient hs o h).2 _)).mono_left Nat.hyperfilter_le_atTop)
    ((ta.mono_left Nat.hyperfilter_le_atTop).mul_const _) (e1.mono fun ν ob => by
      have := it (p ^ ν) l i j h w
      rw [ob.1, ob.2, ← e2 l h w] at this
      beta_reduce
      linear_combination ((p : ℂ_[p]) ^ ν)⁻¹ * this)
  rw [h.2.2 _ (c i).2 _ (inv_mem (c j).2), form_apply_inv h (c j).2, (W3 h w).1.2.2 _ (c i).2 _ (inv_mem (c j).2), form_apply_inv (W3 h w).1 (c j).2]
  linear_combination e3 - e2 _ (W3 h w).1 (W3 h w).2 + L * e2 l h w
end ProPGrothendieck.SO.A
