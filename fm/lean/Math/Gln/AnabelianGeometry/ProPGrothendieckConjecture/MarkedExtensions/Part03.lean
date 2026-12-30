import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MapToFibre

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem noFinitelyGeneratedStableModule_holds : NoFinitelyGeneratedStableModule := by
  intro p hp F L _ _ _ _ _ _ c j μ ci ⟨Y, hY⟩ mz mul lc st
  classical
  choose la hl using fun (f : LocallyConstant (Fin (j + 1) → F) ℤ_[p]) x => l2_lift _ (mz x) f f.continuous
  have am : ∀ f x y, la f (x * y) = la f x + la f y := fun f x y => PadicInt.ext_of_toZModPow.1 fun k => by rw [map_add, hl, hl, hl, mul]; rfl
  have ac : ∀ f, Continuous (la f) := fun f => continuous_of_isLocallyConstant_toZModPow₂ _ fun k => by simpa only [hl] using lc k _
  let W := Submodule.span ℤ_[p] (Set.range la)
  have hW : ∀ w ∈ W, Continuous w ∧ ∀ x y, w (x * y) = w x + w y := fun w h => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨f, rfl⟩ := h; exact ⟨ac f, am f⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add a b _ _ u v => exact ⟨u.1.add v.1, fun x y => by simp only [Pi.add_apply, u.2, v.2]; ring⟩
    | smul r a _ u => exact ⟨u.1.const_smul r, fun x y => by simp [u.2, mul_add]⟩
  have dn : Dense (Subgroup.closure (Y : Set L) : Set L) := fun x => hY.le (Subgroup.mem_top x)
  have : Module.Finite ℤ_[p] W := Module.Finite.of_injective ((LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val : Y → L)).comp W.subtype) ((injective_iff_map_eq_zero _).2 fun w h =>
    Subtype.ext (funext (DFunLike.congr_fun (continuous_hom_ext_of_topological_generators dn (MonoidHom.mk' (fun x => ofAdd (w.1 x)) (hW _ w.2).2) 1 (hW _ w.2).1 continuous_const fun y a => congrFun h ⟨y, a⟩))))
  obtain ⟨T, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 this)
  choose f hf using fun w : T => t1 w.2
  have sep : ∀ x y, (∀ w, la (f w) y = la (f w) x) → μ y = μ x := fun x y h => funext fun k => funext fun φ => by
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have e : φ = l2f _ (φ.map fun r => (r.val : ℤ_[p])).continuous k := LocallyConstant.ext fun t => by simp [residueOfContinuousFunction_apply]
    rw [e, ← hl, ← hl]
    exact congrArg _ (LinearMap.eqOn_span (f := (LinearMap.proj y : (L → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p])) (g := LinearMap.proj x) (fun w a => by simpa [hf ⟨w, a⟩] using h ⟨w, a⟩) (t2.le (Submodule.subset_span ⟨_, rfl⟩)))
  have ev : ∀ᶠ s : ℤ_[p] in nhds 0, ∀ w t, f w (c (ofAdd s) • t) = f w t := Filter.eventually_all.2 fun w => by
    filter_upwards [(gr_lc (fun z : (Fin (j + 1) → F) × ℤ_[p] => f w (c (ofAdd z.2) • z.1)) ((f w).2.comp_continuous (by fun_prop))).eventually_eq 0] with s h t
    simpa using congrFun h t
  obtain ⟨a, ha⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simp [inv_lt_one_iff₀, hp.out.one_lt])).eventually ev).exists
  have it : ∀ (m : ℕ) x, ∃ y, ∀ k φ ψ, IsScaledPullback 1 (c (ofAdd (m : ℤ_[p])) • ·) φ ψ → μ y k φ = μ x k ψ := fun m => by
    induction m with
    | zero => exact fun x => ⟨x, fun k φ ψ h => congrArg _ (LocallyConstant.ext fun t => by simpa using (h t).symm)⟩
    | succ m ih =>
      intro x
      obtain ⟨y, hy⟩ := st x
      obtain ⟨z, hz⟩ := ih y
      refine ⟨z, fun k φ ψ h => ?_⟩
      obtain ⟨ξ, e⟩ := exists_Tv_of_continuous 1 (c (ofAdd (m : ℤ_[p])) • · : (Fin (j + 1) → F) → _) (by fun_prop) φ
      exact (hz k φ ξ e).trans (hy k ξ ψ fun t => by simp [h t, e _, mul_smul])
  intro x
  obtain ⟨y, hy⟩ := it (p ^ a) x
  rw [Nat.cast_pow] at hy
  have e := sep x y fun w => PadicInt.ext_of_toZModPow.1 fun k => by rw [hl, hl]; exact hy k _ _ fun t => by simp [residueOfContinuousFunction_apply, ha]
  refine funext fun k => funext (counting_TL_holds p F (c.comp ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ a)), continuous_const_mul ((p : ℤ_[p]) ^ a)⟩) j _
    (fun u v h => mul_right_injective₀ (pow_ne_zero a (Nat.cast_ne_zero (R := ℤ_[p]).2 hp.out.ne_zero)) (ci h)) (mz x) (fun k φ ψ h => (congrFun (congrFun e k) φ).symm.trans (hy k φ ψ (by rw [← mul_one (_ ^ a)]; exact h))) k)
theorem clopenClassStep_of (ly : LayersStatement) (x1 : X1) : ClopenClassStep := by
  intro p _ g n X D Q _ _ _ la ac Γ j G fr go ⟨g1, g2, g3, g4⟩
  obtain ⟨N, _, _, _, a, μ, ν, l, ns, -, n1, n2⟩ := ly p X.F Q la ac Γ j go
  have : Pf (X.E × Q) := {}
  have := profinite_of_isClosed_subgroup _ g1
  have := profinite_of_isClosed_subgroup _ (go.2.2.1 (j + 1))
  have := Γ.no (j + 2)
  have kn : ∀ b, ν b = 1 ↔ b.1 ∈ Γ.H (j + 2) := fun b => by
    have z : Γ.pr (j + 1) 1 = 0 := funext fun k => funext ((Γ.ker _ _ (one_mem _)).1 (one_mem _) k)
    rw [← l.1.eq_iff, ← map_one ν, n1, n1, Γ.ker _ _ b.2]; erw [z]; simp [funext_iff]
  obtain ⟨K, _, _, _, u, us, uk⟩ := exists_profinite_quotient_ker_eq (((⊥ : Subgroup X.E).prod (Γ.H (j + 2))).subgroupOf G) inferInstance
    ((isClosed_singleton.prod (go.2.2.1 _)).preimage continuous_subtype_val)
  have uk : ∀ x, u x = 1 ↔ x.1.1 = 1 ∧ x.1.2 ∈ Γ.H (j + 2) := SetLike.ext_iff.1 uk
  let i : Γ.H (j + 1) →* G := ((MonoidHom.inr _ _).comp (Subgroup.subtype _)).codRestrict G fun b => (g4 b).2 b.2
  obtain ⟨ι, ic, ie⟩ := exists_continuous_monoidHom_lift_of_surjective ν.toMonoidHom ν.continuous ns (u.toMonoidHom.comp i) (u.continuous.comp (((Continuous.prodMk_right _).comp continuous_subtype_val).subtype_mk _))
    fun b h => (uk _).2 ⟨rfl, (kn b).1 h⟩
  obtain ⟨t, tc, te⟩ := exists_continuous_monoidHom_lift_of_surjective u.toMonoidHom u.continuous us ((MonoidHom.fst _ _).comp G.subtype) (continuous_fst.comp continuous_subtype_val) fun x h => ((uk x).1 h).1
  have ie : ∀ b, ι (ν b) = u (i b) := ie
  have te : ∀ x, t (u x) = x.1.1 := te
  let a' := u.toMonoidHom.liftOfSurjective us ⟨a.comp ((MonoidHom.snd _ _).comp G.subtype), fun x h => MulEquiv.ext (ns.forall.2 fun b => by
    have m := ((uk x).1 h).2
    refine (n2 x.1.2 b (⟨_, Γ.anti _ m⟩ * b * ⟨_, Γ.anti _ m⟩⁻¹) rfl).symm.trans ?_
    simp only [map_mul, map_inv, mul_inv_cancel_comm]; rfl)⟩
  have ae : ∀ x, a' (u x) = a x.1.2 := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  obtain ⟨s, hs⟩ := x1 p g n X D K N a' ⟨ι, ic⟩ ⟨t, tc⟩ j μ fr ((injective_iff_map_eq_one ι).2 (ns.forall.2 fun b h => (kn b).2 ((uk _).1 ((ie b).symm.trans h)).2))
    (us.forall.2 fun x => ns.forall.2 fun b => by
      change ι (a' _ _) = _ * ι _ * _
      rw [ae, ← n2 x.1.2 b ⟨_, (Γ.no _).conj_mem _ b.2 _⟩ rfl, ie, ie, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg u (Subtype.ext (Prod.ext (show 1 = x.1.1 * 1 * x.1.1⁻¹ by simp) rfl)))
    (fun e => (g3 e).elim fun b h => ⟨u ⟨_, h⟩, te _⟩) (us.forall.2 fun ⟨⟨e, b⟩, h⟩ => ⟨fun c => by
      obtain rfl : e = 1 := (te _).symm.trans c
      exact ⟨ν ⟨b, (g4 b).1 h⟩, ie _⟩, fun c => by
      obtain ⟨y, c⟩ := ns.exists.1 c
      exact (congrArg t (c.symm.trans (ie y))).trans (te _)⟩)
    ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, us.forall.2 fun x y k φ ψ h => by
      rw [ae]; refine l.2.2.2.2 _ y k φ ψ ?_
      rw [(g2 _ x.2).1, (g2 _ x.2).2, ← te]; exact h⟩ fun d hd h => by
      obtain ⟨b, hb⟩ := g3 d
      have cm : ∀ q, d * X.M.j q * d⁻¹ = X.M.j q := fun q => by rw [← j_kernelConj, h]; rfl
      have := mem_filtration_of_commutator_mem X.M.S X.hy Γ b (mem_filtration_one_iff.2 ⟨(g2 _ hb).1.trans (fr.2.1.2.2.2 d hd), (g2 _ hb).2.trans h⟩) (j + 1) fun q => (g3 (X.M.j q)).imp fun c hc =>
        ⟨(g2 _ hc).1.trans ((congrArg X.χ (Mx_proj_comp_j _ q)).trans (map_one _)), (g2 _ hc).2.trans (kernelConj_j_eq_conj _ q), (g4 _).1 (by
          simpa [cm] using mul_mem (mul_mem (mul_mem hb hc) (inv_mem hb)) (inv_mem hc))⟩
      refine ⟨u ⟨(d, 1), by simpa using mul_mem hb (inv_mem ((g4 b).2 this))⟩, te _, us.forall.2 fun y c => Commute.map (Subtype.ext (Prod.ext ?_ (by simp))) u⟩
      obtain ⟨q, e⟩ := (X.M.ex y.1.1).1 (te y ▸ c :)
      change d * y.1.1 = y.1.1 * d
      rw [← e, ← mul_inv_eq_iff_eq_mul, cm]
  have hs : ∀ e, t (s e) = e := hs
  refine ⟨(s.toMonoidHom.range.comap u.toMonoidHom).map G.subtype, Subgroup.map_subtype_le _, g1.isClosedMap_subtype_val _ ((isCompact_range s.continuous).isClosed.preimage u.continuous),
    fun x h => g2 x (Subgroup.map_subtype_le _ h), fun e => ?_, fun b => ⟨?_, fun h => ⟨i ⟨b, Γ.anti _ h⟩, ⟨1, (map_one _).trans ((uk _).2 ⟨rfl, h⟩).symm⟩, rfl⟩⟩⟩
  · obtain ⟨x, hx⟩ := us (s e)
    exact ⟨x.1.2, x, ⟨e, hx.symm⟩, Prod.ext ((te x).symm.trans (hx ▸ hs e)) rfl⟩
  · rintro ⟨x, ⟨e, h⟩, c⟩
    obtain rfl : e = 1 := (hs e).symm.trans ((congrArg t h).trans ((te x).trans (congrArg Prod.fst c)))
    exact (show x.1.2 = b from congrArg Prod.snd c) ▸ ((uk x).1 (h.symm.trans (map_one _))).2
end ProPGrothendieck.MarkedExtensions₂
