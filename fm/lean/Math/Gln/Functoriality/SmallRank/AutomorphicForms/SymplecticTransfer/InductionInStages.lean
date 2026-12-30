import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
open NumberField Matrix PiTensorProduct Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Lt
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer Lc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem key {I : Type} [Fintype I] [DecidableEq I] {G X : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] (ρ : ∀ i, Rp (G i)) (ha : ∀ i, Admis (ρ i).π)
    (T : ∀ i, (ρ i).Y →ₗ[ℂ] (G i → X i)) (hi : ∀ i, Injective (T i)) (he : ∀ i g y, T i ((ρ i).π g y) = rt g (T i y))
    (J : ∀ i, Subgroup (G i)) (hJ : ∀ i, IsOpen (J i : Set (G i))) (Φ : (∀ i, G i) → ⨂[ℂ] i, X i)
    (h1 : ∀ l i, ∀ j ∈ J i, Φ (l * Pi.mulSingle i j) = Φ l)
    (h2 : ∀ l i (c : (⨂[ℂ] i, X i) →ₗ[ℂ] X i), (∀ (f : ∀ j, Module.End ℂ (X j)), (∀ j ≠ i, ∀ y, f j y = y) →
      ∀ t, c (map f t) = f i (c t)) → ∃ y, T i y = fun h => c (Φ (update l i h))) :
    ∃ y, ∀ l, Φ l = map (fun i => LinearMap.proj (l i) ∘ₗ T i) y := by
  choose W hW fx using fun i => (ha i).2 (J i) (hJ i)
  let U : ∀ i, (ρ i).Y →ₗ[ℂ] (G i × Module.Dual ℂ (X i) → ℂ) := fun i =>
    LinearMap.pi fun b => b.2 ∘ₗ LinearMap.proj b.1 ∘ₗ T i
  have := span_prod (fun i => (W i).map (U i)) (fun x => pd (fun i => (x i).2) (Φ fun i => (x i).1)) fun x i => by
    obtain ⟨c, c1, c2⟩ := contr1 i fun i => (x i).2
    obtain ⟨y, hy⟩ := h2 (fun i => (x i).1) i c c2
    refine ⟨y, fx i y fun j hj => hi i ?_, funext fun b => ?_⟩
    · rw [he, hy]; funext h
      show c _ = c _
      rw [← h1 (update _ i h) i j hj]
      congr 2; funext k
      by_cases e : k = i
      · subst e; simp
      · simp [e]
    · show b.2 (T i y b.1) = _
      rw [hy, c1]
      congr 2 <;> funext k <;> by_cases e : k = i <;> first | (subst e; simp) | simp [e]
  have : ∃ y, ∀ x : ∀ i, G i × Module.Dual ℂ (X i), pd (fun i => (x i).2) (Φ fun i => (x i).1) =
      pd (fun i => (x i).2) (map (fun i => LinearMap.proj (x i).1 ∘ₗ T i) y) := by
    refine Submodule.span_induction (p := fun Ψ _ => ∃ y, ∀ x, Ψ x =
      pd (fun i => (x i).2) (map (fun i => LinearMap.proj (x i).1 ∘ₗ T i) y)) ?_ ⟨0, by simp⟩ ?_ ?_ this
    · rintro _ ⟨f, hf, rfl⟩
      choose y _ hy using hf
      exact ⟨tprod ℂ y, fun x => by simp [pd_tprod_eq_prod, ← hy, U]⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, fun x => by simp [ha, hb]⟩
    · rintro c _ _ ⟨a, ha⟩; exact ⟨c • a, fun x => by simp [ha]⟩
  obtain ⟨y, hy⟩ := this
  exact ⟨y, fun l => sub_eq_zero.1 (eq_zero_of_forall_pd_eq_zero fun μ => by rw [map_sub, sub_eq_zero]; exact hy fun i => (l i, μ i))⟩
set_option maxHeartbeats 1000000 in
theorem stageQ {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good) {m : Fin β.r → ℕ}
    (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) (σ : ∀ i j, Rp (GLv ((β' i).B j) v))
    (h : ∀ i, Sp.IsIsoToFunctionSpace (SetLike.coe (ParabolicInducedSpace (β' i) (σ i) 0)) (reidx (e i).toEquiv (π i))) :
    ∃ (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r) (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2),
      (∀ k k', k < k' → (o k).1 ≤ (o k').1) ∧
      ∀ ρ, Quo (ParabolicInducedSpace β π 0) ρ → Quo (ParabolicInducedSpace γ (fun k => reidx (f k) (σ _ _)) 0) ρ := by
  obtain ⟨γ, o, h1, h2⟩ := refine β e β'
  choose f hf using ex_f h1
  choose T T0 T1 T2 using h
  obtain ⟨N, hN⟩ := nest (fun i j => (σ i j).Y) o
  let R : (∀ i, GLv (Fin (m i)) v) →* ∀ i, GLv (β.B i) v :=
    MonoidHom.pi fun i => (rx (e i).toEquiv).comp (Pi.evalMonoidHom _ i)
  have Rs : ∀ M, R (fun i => rx (e i).toEquiv.symm (M i)) = M := fun M => funext fun i => rx_rx_symm _ _
  let q : ∀ i, (π i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y := fun i => LinearMap.proj 1 ∘ₗ T i
  have Tq : ∀ i y h, T i y h = q i ((π i).π (rx (e i).toEquiv h) y) := fun i y h => by
    have := congrFun (T2 i h y) 1
    simp only [rt, one_mul] at this; exact this.symm
  have TP : ∀ i y, T i y ∈ ParabolicInducedSpace (β' i) (σ i) 0 := fun i y => (T1 i).le ⟨y, rfl⟩
  let cc : (∀ i, GLv (Fin (m i)) v) → ℂ := fun M => ∏ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i
  have c0 : ∀ M, cc M ≠ 0 := fun M => Finset.prod_ne_zero_iff.2 fun i _ e =>
    norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have cm : ∀ M M', cc (M * M') = cc M * cc M' := fun M M' => by
    simp only [cc, ← Finset.prod_mul_distrib, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  have aR : ∀ M y, act β π 0 (R M) y = cc M • map (fun i => (π i).π (rx (e i).toEquiv (M i))) y := fun M y => by
    simp [act, R, cc, det_reindexGL₂]
  let τ := fun k => reidx (f k) (σ (o k).1 (o k).2)
  have ev : ∀ {p M}, β.HasLeviComponent (R M) p → ∀ i a b, (M i).val a b = p.val (e i a).1 (e i b).1 := fun hM i a b => by
    rw [hM.2]; simp [R, reindexGL_val₅]
  have A : ∀ p M (L : ∀ i j, GLv ((β' i).B j) v) l, β.HasLeviComponent (R M) p → (∀ i, (β' i).HasLeviComponent (L i) (M i)) → γ.HasLeviComponent l p →
      ∀ t, act γ τ 0 l (N t) = N (cc M • map (fun i => act (β' i) (σ i) 0 (L i)) t) := fun p M L l hM hL hp t => by
    have lk : ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := fun k => Units.ext (Matrix.ext fun a b => by
      rw [reindexGL_val₅, ← hp.2, ← hf, ← hf, ← (hL _).2, ev hM]; simp)
    have e1 : ∀ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i • act (β' i) (σ i) 0 (L i) =
        map (fun j => (‖(L i j).val.det‖ : ℂ) ^ (β.rho i + (β' i).rho j) • (σ i j).π (L i j)) := fun i => by
      rw [Lc.map_smul', act, smul_smul, (hL i).det, norm_prod, cpow_prod _ _ fun _ => norm_nonneg _,
        ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
    rw [← LinearMap.smul_apply, ← Lc.map_smul']
    simp only [e1]
    rw [hN, act, ← Lc.map_smul']
    congr 2; funext k
    rw [← lk, det_reindexGL₂, ← rho_split h1 h2]; simp [τ, reidx_pi]
  have B : ∀ p M (L : ∀ i j, GLv ((β' i).B j) v), β.HasLeviComponent (R M) p → (∀ i, (β' i).HasLeviComponent (L i) (M i)) →
      ∃ l, γ.HasLeviComponent l p := fun p M L hM hL => γ.exists_hasLeviComponent fun a b h => by
    obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
    rw [h2, h1, h1] at h
    rcases h with h | ⟨rfl, h⟩
    · exact hM.1 _ _ (by rwa [(e i a).2, (e j b).2])
    · rw [← ev hM]; exact (hL _).1 _ _ h
  let Q := N.toLinearMap ∘ₗ map q
  have Q0 : Q ≠ 0 := fun z => by
    choose y hy using fun i => @exists_ne _ (hπ i).2.1 0
    have : ∀ i, ∃ h, T i (y i) h ≠ 0 := fun i => by
      by_contra! H; exact hy i (T0 i ((funext H).trans (map_zero _).symm))
    choose g hg using this
    simp only [Tq] at hg
    exact tprod_ne hg (by rw [← map_tprod]; simpa [Q] using LinearMap.congr_fun z (tprod ℂ _))
  have uq : ∀ y, (∀ M, Q (act β π 0 (R M) y) = 0) → y = 0 := fun y h => by
    refine tensor_eq_zero_of_forall_map_eq_zero (fun i => (π i).π) (fun i => (hπ i).2) (fun i T hT => ?_) Q Q0 fun l => ?_
    · obtain ⟨c, hc⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur (hπ i).1 (hπ i).2 T fun g => LinearMap.ext (hT g)
      exact ⟨c, fun x => by simp [hc]⟩
    · have := h fun i => rx (e i).toEquiv.symm (l i)
      rw [aR, map_smul] at this
      simpa only [rx_rx_symm] using (smul_eq_zero.1 this).resolve_left (c0 _)
  have up : ∀ φ ∈ ParabolicInducedSpace β π 0, Q.compLeft _ φ ∈ ParabolicInducedSpace γ τ 0 := fun φ hφ =>
    mem_I.2 ⟨(mem_I.1 hφ).1.comp Q, fun l p g hp => by
      obtain ⟨M, hM⟩ := β.exists_hasLeviComponent (p := p) fun a b h => hp.1 a b (by
        obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
        rw [h2, h1, h1]; left; rwa [(e i a).2, (e j b).2] at h)
      obtain ⟨M, rfl⟩ : ∃ M', R M' = M := ⟨_, Rs M⟩
      choose L hL using fun i => (β' i).exists_hasLeviComponent (p := M i) fun a b h =>
        (ev hM i a b).trans (hp.1 _ _ (by rw [h2, h1, h1]; exact .inr ⟨rfl, h⟩))
      show N (map q (φ (p * g))) = act γ τ 0 l (N (map q (φ g)))
      rw [A p M L l hM hL hp, (mem_I.1 hφ).2 _ p g hM, aR, map_smul, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply (map _), ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
      congr 4; funext i; ext y
      have := (mem_I.1 (TP i y)).2 _ _ 1 (hL i)
      rwa [mul_one, Tq] at this⟩
  refine ⟨γ, o, f, fun k k' h => ((h2 k k').1 h).elim le_of_lt fun h => h.1.le, fun ρ hq => ?_⟩
  have := quo_map (Q.compLeft _) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (fun φ hφ h0 => funext fun g => uq _ fun M => by
    rw [← (mem_I.1 hφ).2 _ _ g (Blocks.hasLeviComponent_levi _)]; exact congrFun h0 _) (fun _ _ => rfl) hq
  suffices ParabolicInducedSpace γ τ 0 = (ParabolicInducedSpace β π 0).map (Q.compLeft _) from this ▸ ‹Quo (Submodule.map _ _) ρ›
  refine le_antisymm (fun ψ hψ => ?_) (by rintro _ ⟨φ, hφ, rfl⟩; exact up φ hφ)
  have eq : ∀ p M (L : ∀ i j, GLv ((β' i).B j) v), β.HasLeviComponent (R M) p → (∀ i, (β' i).HasLeviComponent (L i) (M i)) → ∀ g,
      N.symm (ψ (p * g)) = cc M • map (fun i => act (β' i) (σ i) 0 (L i)) (N.symm (ψ g)) := fun p M L hM hL g => by
    obtain ⟨l, hl⟩ := B p M L hM hL
    rw [(mem_I.1 hψ).2 l p g hl, N.symm_apply_eq, ← A p M L l hM hL hl, N.apply_symm_apply]
  obtain ⟨J, hJ, fJ⟩ := smooth_iff_exists_open_subgroup.1 (mem_I.1 hψ).1
  have ex : ∀ g, ∃ y, ∀ M, Q (act β π 0 (R M) y) = ψ (β.levi (R M) * g) := fun g => by
    let j : ∀ i, GLv (Fin (m i)) v →* GLv (Fin n) v := fun i => (MulAut.conj g⁻¹).toMonoidHom.comp
      (β.levi.comp (R.comp (MonoidHom.mulSingle (fun i => GLv (Fin (m i)) v) i)))
    have jc : ∀ i, Continuous (j i) := fun i => by
      have : Continuous fun x => β.levi (R (Pi.mulSingle i x)) := SymplecticTransfer.IteratedFiniteDifferences.levi_cont.comp (continuous_pi fun k =>
        (continuous_reindexGL₇ (e k).toEquiv).comp (f := fun x => Pi.mulSingle (M := fun i => GLv (Fin (m i)) v) i x k)
          ((continuous_apply k).comp (continuous_mulSingle (A := fun i => GLv (Fin (m i)) v) i)))
      exact (continuous_const.mul this).mul continuous_const
    have h1 : ∀ l i, ∀ x ∈ J.comap (j i) ⊓ IntegralGLSubgroup v _, (cc (l * Pi.mulSingle i x))⁻¹ •
        N.symm (ψ (β.levi (R (l * Pi.mulSingle i x)) * g)) = (cc l)⁻¹ • N.symm (ψ (β.levi (R l) * g)) :=
        fun l i x hx => by
      have : cc (Pi.mulSingle i x) = 1 := Finset.prod_eq_one fun k _ => by
        by_cases e : k = i
        · subst e; simp [norm_det_integralGLSubgroup hx.2]
        · simp [e]
      rw [cm, this, mul_one, ← congrFun (fJ _ hx.1) (β.levi (R l) * g)]
      simp [rt, j, mul_assoc]
    have op : ∀ i, IsOpen ((J.comap (j i) ⊓ IntegralGLSubgroup v _ : Subgroup _) : Set (GLv (Fin (m i)) v)) := fun i =>
      (hJ.preimage (jc i)).inter integralGLSubgroup_open
    obtain ⟨y, hy⟩ := key (fun i => reidx (e i).toEquiv (π i)) (fun i => (LocalHarmonicAnalysis.Jac.glD v _).irr_adm
      (good_reidx _ (hπ i)).1 (good_reidx _ (hπ i)).2) T T0 T2 _ op
      (fun M => (cc M)⁻¹ • N.symm (ψ (β.levi (R M) * g))) h1 fun l i c hc => (T1 i).ge (mem_I.2
        ⟨smooth_iff_exists_open_subgroup.2 ⟨_, op i, fun x hx => funext fun y => by
          have : update l i (y * x) = update l i y * Pi.mulSingle i x := funext fun k => by
            by_cases e : k = i
            · subst e; simp
            · simp [e]
          show c (_ • N.symm (ψ (β.levi (R (update l i (y * x))) * g))) = _
          rw [this, h1 _ i x hx]⟩, fun L p y hp => by
          have : update l i (p * y) = Pi.mulSingle i p * update l i y := funext fun k => by
            by_cases e : k = i
            · subst e; simp
            · simp [e]
          show c (_ • N.symm (ψ (β.levi (R (update l i (p * y))) * g))) = _
          rw [this, map_mul, map_mul, mul_assoc, eq _ _ (update 1 i L) (Blocks.hasLeviComponent_levi _) fun k => ?_, cm, smul_smul,
            mul_inv, mul_comm (_⁻¹), inv_mul_cancel_right₀ (c0 _), map_smul, hc _ fun k e y => ?_, map_smul, map_smul,
            update_self]
          · rw [update_of_ne e]; exact act_one ..
          · by_cases e : k = i
            · subst e; simpa using hp
            · rw [update_of_ne e, Pi.mulSingle_eq_of_ne e]; exact Blocks.HasLeviComponent.one⟩)
    refine ⟨y, fun M => ?_⟩
    rw [← N.apply_symm_apply (ψ _), (inv_smul_eq_iff₀ (c0 M)).1 (hy M), aR]
    show N (map q _) = _
    rw [map_smul, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    congr 4; funext i; ext z; exact (Tq i z _).symm
  choose φ hφ using ex
  have u2 : ∀ g y, (∀ M, Q (act β π 0 (R M) y) = ψ (β.levi (R M) * g)) → φ g = y := fun g y h =>
    sub_eq_zero.1 (uq _ fun M => by rw [map_sub, map_sub, h, hφ, sub_self])
  refine ⟨φ, mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun x hx => funext fun g => u2 _ _ fun M => ?_⟩,
    fun M' p g hp => u2 _ _ fun M => ?_⟩, funext fun g => ?_⟩
  · rw [hφ, ← mul_assoc]; exact (congrFun (fJ x hx) _).symm
  · obtain ⟨M', rfl⟩ : ∃ M'', R M'' = M' := ⟨_, Rs M'⟩
    have := eq _ 1 1 (by simpa using ((Blocks.hasLeviComponent_levi (R M)).mul hp).mul (Blocks.hasLeviComponent_levi (R (M * M'))).inv)
      (fun _ => Blocks.HasLeviComponent.one) (β.levi (R (M * M')) * g)
    rw [← act_mul, ← map_mul, hφ, ← N.symm.injective.eq_iff]
    rw [show β.levi (R M) * (p * g) = β.levi (R M) * (p * ((β.levi (R M'))⁻¹ * (β.levi (R M))⁻¹)) *
      (β.levi (R (M * M')) * g) by simp [mul_assoc], ← mul_assoc (β.levi (R M)) p, this, show (fun i => act (β' i) (σ i) 0 ((1 : ∀ i j, GLv ((β' i).B j) v) i)) = fun _ => 1 from
      funext fun i => LinearMap.ext (act_one _ _ _), PiTensorProduct.map_one]
    simp [cc]
  · have := hφ g 1
    rwa [map_one, act_one, map_one, one_mul] at this
theorem iso_of_emb {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} {ρ : Rp H}
    [Nontrivial ρ.Y] (h : IrrFn P) : Emb P ρ → Sp.IsIsoToFunctionSpace (SetLike.coe P) ρ := fun ⟨T, a, b, c⟩ => ⟨T, a, by
  have := (h.2 (LinearMap.range T) (by rintro _ ⟨x, rfl⟩; exact b x)
    (by rintro g _ ⟨x, rfl⟩; exact ⟨_, c g x⟩)).resolve_left fun e => by
      obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
      exact hy (a ((e.le ⟨y, rfl⟩).trans (map_zero _).symm))
  rw [← this]; rfl, c⟩
theorem quo_of_iso {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} {ρ : Rp H} :
    Sp.IsIsoToFunctionSpace (SetLike.coe P) ρ → Quo P ρ := fun ⟨T, a, b, c⟩ => by
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 a)
  have hr : ∀ x, r (T x) = x := LinearMap.congr_fun hr
  refine ⟨r, eq_top_iff.2 fun y _ => ⟨_, b.le ⟨y, rfl⟩, hr y⟩, fun g f hf => ?_⟩
  obtain ⟨x, rfl⟩ := b.ge hf
  rw [← c, hr, hr]
open SymmetricPowerDeduction.Loc WeilDeligneTheory in
theorem langlands_rec_quotient_induced_of_not_precedes (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) {x : Pt} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (h : ∀ i, (π i).Good)
    (u : ∀ i j, i ≤ j → ∀ a ∈ rec' x _ (π i), ∀ b ∈ rec' x _ (π j), ¬ ZelevinskySegmentPrecedes (l := locOf x) a b)
    {ρ : Rp (GLv (Fin n) x.v)} (gρ : ρ.Good) (q : Quo (ParabolicInducedSpace β π 0) ρ) : rec' x _ ρ = ∑ i, rec' x _ (π i) := by
  let e := fun i => monoEquivOfFin (β.B i) rfl
  choose β' a σ e1 g m using fun i => std W P ((isRec P.ht x).dim _ _ (h i))
  obtain ⟨γ, o, f, ord, L⟩ := stageQ h e β' σ fun i => by
    obtain ⟨⟨ρ, gρ, q⟩, ir⟩ := (P.z1 x _ (β' i) (σ i)).2 (a i) (g i) (m i)
    have := gρ.2.1
    have : Nontrivial (reidx (e i).toEquiv (π i)).Y := (h i).2.1
    have ir := ir.2 (by rw [← e1]; exact u i i le_rfl)
    refine iso_of_emb ir (emb_iso (quo_emb (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) ir q)
      ((isRec P.ht x).inj _ _ _ gρ (good_reidx _ (h i)) ?_))
    rw [rec_reidx P _ (h i), (isRec P.ht x).lang _ _ _ _ ρ (g i) (m i) gρ q, e1]
  have mem : ∀ i j, a i j ∈ rec' x _ (π i) := fun i j => e1 i ▸ AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩
  rw [(isRec P.ht x).lang _ _ _ (fun k => a (o k).1 (o k).2) ρ (fun k =>
    ⟨good_reidx _ (g _ _).1, (rec_reidx P _ (g _ _).1).trans (g _ _).2⟩)
    (fun i j e => u _ _ (ord i j e) _ (mem _ _) _ (mem _ _)) gρ (L ρ q)]
  simp only [e1]
  rw [Equiv.sum_comp o fun k => ({a k.1 k.2} : Par x), Fintype.sum_sigma]
end AutomorphicRepresentationsGL.Lt
