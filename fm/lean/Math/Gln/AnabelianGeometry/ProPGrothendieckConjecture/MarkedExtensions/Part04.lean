import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MapToFibre

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem x1_of (sn : LayersAreSpread) (spl : SectionWithFixedClass) (ha : FixedClassesBoundOnCusps) (hr : HR) (ho : FixedClassCoboundaryStatement) : X1 := by
  intro p _ g n X D G N _ _ _ _ _ _ a ι t j μ ⟨⟨y, hy⟩, gm, ⟨Y, y1, y2⟩, fc⟩ ii ia ts tk ly ce
  classical
  obtain ⟨ψ, rfl⟩ := X.M.surj.comp ts y
  have := gm.1
  have cD : IsClosed (D.comap t.toMonoidHom : Set G) := gm.2.1.preimage t.continuous
  obtain ⟨pp, sd⟩ := sn p g n X.F X.M.S G N _ _ a j μ (D.comap t.toMonoidHom) ψ X.hy (continuous_kernelConj_apply X.M (t.continuous.comp continuous_fst) continuous_snd) (fun x => X.M.mark _ _ (j_kernelConj _ _)) ly
  obtain ⟨τ, t1, t2⟩ := exists_continuousMonoidHom_ker_to_fibre X t
  have ti : ∀ x, t (ι x) = 1 := fun x => (tk _).2 ⟨x, rfl⟩
  choose l hl using ts
  obtain ⟨s, s1, s2⟩ := spl p g n X.F X.M.S G N a ι _ (D.comap t.toMonoidHom) τ (Y.image l) ψ ii ia pp inferInstance inferInstance (isClosed_singleton.preimage (X.M.π.comp t).continuous)
    (fun x h => show t x ∈ D from t1 ⟨x, h⟩ ▸ gm.2.2.1 _) (fun x => (congrArg X.M.π (ti x)).trans (map_one _)) (t2 fun e => ⟨_, hl e⟩)
    (fun y => by rw [← tk, ← t1, map_eq_one_iff _ X.M.inj]) (fun z h => by
      obtain ⟨y, b, rfl⟩ := Finset.mem_image.1 h
      exact show t _ ∈ D from (hl y).symm ▸ y1 b) (fun x hx => by
      generalize hT : Subgroup.closure ((Y.image l : Finset G) : Set G) ⊔ (X.M.π.comp t).toMonoidHom.ker ⊔ D.comap t.toMonoidHom ⊓ Subgroup.centralizer (X.M.π.comp t).toMonoidHom.ker = T
      obtain ⟨d, b, c⟩ : t x ∈ T.topologicalClosure.map t.toMonoidHom := Subgroup.topologicalClosure_minimal _ (sup_le ((Subgroup.closure_le (T.topologicalClosure.map t.toMonoidHom)).2 fun y hy =>
        ⟨l y, subset_closure (hT.le (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.subset_closure (Finset.mem_image_of_mem _ hy))))), hl y⟩) fun y hy => by
          obtain ⟨e, rfl, e2⟩ := ce y hy.1 (MulEquiv.ext fun q => X.M.inj (by rw [j_kernelConj, ← hy.2 _ ⟨q, rfl⟩]; simp))
          exact ⟨e, subset_closure (hT.le (Subgroup.mem_sup_right ⟨hy.1, fun z h => (e2 z h).symm⟩)), rfl⟩)
        ((Subgroup.isClosed_topologicalClosure _).isCompact.image t.continuous).isClosed (y2 hx)
      have c : t d = t x := c
      have := mul_mem b (subset_closure (hT.le (Subgroup.mem_sup_left (Subgroup.mem_sup_right (show X.M.π (t (d⁻¹ * x)) = 1 by simp [c])))) : d⁻¹ * x ∈ T.topologicalClosure)
      rwa [mul_inv_cancel_left] at this) (sd inferInstance cD (fun x h => gm.2.2.2 _ h) hy)
  obtain ⟨S, sc, hS, s2⟩ : ∃ S : X.F →* G, Continuous S ∧ (∀ f, t (S f) = X.M.j f) ∧ ∀ d ∈ D, ∃ w, t w = d ∧ ∀ f, w * S f * w⁻¹ = S (KernelConj X.M (t w) f) := by
    have h : ∀ f, t (s f) = X.M.j f := fun f => by rw [← t1, s1]
    refine ⟨(Subgroup.subtype _).comp s.toMonoidHom, continuous_subtype_val.comp s.continuous, h, fun d b => ?_⟩
    obtain ⟨x, hx⟩ := s2 (l d) (show t _ ∈ D from (hl d).symm ▸ b)
    refine ⟨ι x * l d, by simp [ti, hl], fun f => (hx f).elim fun q e => e.trans (congrArg (fun z => (s z).1) (X.M.inj ?_))⟩
    rw [j_kernelConj, ← h, ← h, ← e, map_mul, map_mul t _ (s f).1, map_inv]
  obtain ⟨mi, mm, mn, ml, me⟩ := ly
  have m0 : ∀ x, M0 (μ x) := fun x => ((mn _).2 ⟨x, rfl⟩).1
  have m1 : μ 1 = 0 := by simpa using mm 1 1
  have mv : ∀ x, μ x⁻¹ = -μ x := fun x => eq_neg_of_add_eq_zero_left (by rw [← mm, inv_mul_cancel, m1])
  have md : ∀ w, t w ∈ D → ∀ x k φ ψ, IsScaledPullback 1 (KernelConj X.M (t w) ∘ ·) φ ψ → μ (a w x) k φ = μ x k ψ := fun w h x k φ ψ e => me w x k φ ψ (by
    erw [gm.2.2.2 _ h, one_pow]; exact e)
  have ms : ∀ f x k φ ψ, IsScaledPullback 1 (MulAut.conj f ∘ ·) φ ψ → μ (a (S f) x) k φ = μ x k ψ := fun f x k φ ψ e => md _ (hS f ▸ gm.2.2.1 f) x k φ ψ (by rwa [hS, kernelConj_j_eq_conj])
  let H : Subgroup G := ⟨⟨⟨{w | ∀ f, w * S f * w⁻¹ = S (KernelConj X.M (t w) f)}, fun {v w} b c f => by
    rw [map_mul, map_mul, MulAut.mul_apply, ← b, ← c]; group⟩, fun f => by simp⟩, fun {w} b f => by
    have := b (KernelConj X.M (t w⁻¹) f)
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, MulAut.one_apply] at this
    rw [← this]; group⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {w | ∀ f, _}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_eq (by fun_prop) (sc.comp (continuous_kernelConj_apply X.M t.continuous continuous_const))))
  obtain ⟨θ, hθ⟩ := exists_continuousMulEquiv_of_bijective_compact (t.toMonoidHom.comp H.subtype) (t.continuous.comp continuous_subtype_val) ⟨(injective_iff_map_eq_one _).2 fun w h => by
      obtain ⟨x, e⟩ := (tk w).1 h
      have fx : ∀ f, a (S f) x = x := fun f => ii (by
        have := w.2 f
        rw [show t w = 1 from h, map_one, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
        rw [ia, e, ← this, mul_inv_cancel_right])
      obtain rfl : x = 1 := mi (m1 ▸ funext fun k => funext fun φ => functional_eq_zero_of_sub_const (m0 x) φ (CI_holds p g n X.F X.M.S _ k (AddMonoidHom.mk' (μ x k) ((m0 x).1.1 k)) X.hy
        (fun f φ ψ e => (congrArg (μ · k φ) (fx f)).symm.trans (ms f x k φ ψ fun t => by simp [e])) _ (sub_self (φ 1))))
      exact Subtype.ext (e.symm.trans (map_one ι)), fun e => by
      let c : X.F →* G := (MulAut.conj (l e)).toMonoidHom.comp (S.comp (KernelConj X.M e⁻¹).toMonoidHom)
      have hc : ∀ f, c f = l e * S (KernelConj X.M e⁻¹ f) * (l e)⁻¹ := fun _ => rfl
      choose ν hν using fun f => (tk (c f * (S f)⁻¹)).1 (by simp only [hc, map_mul t, map_inv t, hS, hl, j_kernelConj]; group)
      have nc : Continuous ν := (ι.continuous.isClosedEmbedding ii).isInducing.continuous_iff.2 (Continuous.congr
        (((continuous_const.mul (sc.comp (continuous_kernelConj_apply X.M continuous_const continuous_id))).mul continuous_const).mul sc.inv) fun f => (hν f).symm)
      have z : Zce fun f => μ (ν f) := ⟨⟨fun f => (m0 _).1, fun k φ => (ml k φ).comp_continuous nc, fun f f' k φ ψ h => by
        beta_reduce
        rw [show ν (f * f') = ν f * a (S f) (ν f') from ii (by simp only [map_mul, ia, hν]; group), mm, ← ms f _ k φ ψ h]; rfl⟩, fun f => m0 _⟩
      have fx : ∀ d ∈ D, ∃ o', IsScaledTransportOf (KernelConj X.M d) 1 (fun f => μ (ν f)) o' ∧ IsMeasureCoboundary₂ ((fun f => μ (ν f)) - o') := fun d b => by
        obtain ⟨w, rfl, w2⟩ := s2 d b
        obtain ⟨v, v1, v2⟩ := s2 _ (gm.1.conj_mem _ b e⁻¹)
        obtain ⟨y, hy⟩ := (tk (l e * v * (l e)⁻¹ * w⁻¹)).1 (by simp [v1, hl, mul_assoc])
        refine ⟨fun f => μ (a w (ν ((KernelConj X.M (t w)).symm f))), fun f k φ ψ h => by
          beta_reduce; rw [MulEquiv.symm_apply_apply]; exact md w b _ k φ ψ (by simpa using h), μ y⁻¹, m0 _, (KernelConj X.M (t w)).surjective.forall.2 fun f k φ ψ h => ?_⟩
        have : ν (KernelConj X.M (t w) f) = y * a w (ν f) * a (S (KernelConj X.M (t w) f)) y⁻¹ := ii (by
          have := v2 (KernelConj X.M e⁻¹ f)
          rw [v1, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply] at this
          simp only [map_mul ι, ia, map_inv ι, hν, hy, hc, ← this, ← w2]; group)
        simp only [Pi.sub_apply, MulEquiv.symm_apply_apply, this, mm, Pi.add_apply, ms _ _ k φ ψ h, mv, Pi.neg_apply]; ring
      obtain ⟨m, b1, b2⟩ := ho p g n X D j _ gm fc z fx (hr p g n _ X.M.S _ _ X.hy z (ha p g n X D j _ gm fc z fx))
      obtain ⟨x, rfl⟩ := (mn m).1 (movingCuspExistence_RL_holds p g n _ X.M.S _ m X.hy b1 fun f => ⟨_, (mn _).2 ⟨_, rfl⟩, b2 f⟩)
      have te : t (ι x * l e) = e := by simp [ti, hl]
      refine ⟨⟨ι x * l e, fun f => ?_⟩, te⟩
      have : x * ν (KernelConj X.M e f) = a (S (KernelConj X.M e f)) x := mi (funext fun k => funext fun φ => by
        obtain ⟨ψ, h⟩ := exists_tv_one_conj (KernelConj X.M e f) φ
        rw [mm, ms _ _ k φ ψ h]; exact add_eq_of_eq_sub' (b2 _ k φ ψ h))
      have := congrArg ι this
      rw [map_mul, hν, ia, hc, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, ← mul_assoc, mul_left_inj] at this
      rw [te, ← mul_inv_eq_iff_eq_mul.2 this]; group⟩
  exact ⟨⟨H.subtype.comp θ.symm.toMulEquiv.toMonoidHom, continuous_subtype_val.comp θ.symm.continuous_toFun⟩, fun e => (hθ _).symm.trans (θ.apply_symm_apply e)⟩
end ProPGrothendieck.MarkedExtensions₂
