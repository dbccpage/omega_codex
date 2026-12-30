import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TraceFormula

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology FreeAbelianGroup Module LinearMap ProPGrothendieck.IR ProPGrothendieck.IR.J2 ProPGrothendieck.SO.C
section
variable {K X V Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
theorem trace_add_trace_eq_of_five_term [Module.Finite K X] [Module.Finite K V] [Module.Finite K Y] (d : X →ₗ[K] V) (e : V →ₗ[K] Y) (ε : Y →ₗ[K] K) {u : X} (u0 : u ≠ 0) (hu : K ∙ u = ker d) (de : ∀ x, e (d x) = 0) (he : ker ε = range e) (hε : ⊤ = range ε)
    (n : finrank K X + finrank K Y = finrank K V + 2) {a : End K X} {b : End K V} {c : End K Y} (au : a u = u) (h : ∀ x, d (a x) = b (d x)) (h' : ∀ x, e (b x) = c (e x)) {τ : K} (h'' : ∀ x, ε (c x) = τ * ε x) :
    trace K X a + trace K Y c = trace K V b + 1 + τ := by
  obtain ⟨y0, hy⟩ : (1 : K) ∈ range ε := hε ▸ Submodule.mem_top
  have z x : ε (e x) = 0 := (he ▸ LinearMap.mem_range_self e x : e x ∈ ker ε)
  have := alternating_sum_trace_eq d e ε u0 hu de he hε n au h (c := c + (1 - τ) • ε.smulRight y0) (fun x => by simp [h', z]) (fun x => by simp [h'', hy]; ring)
  rw [map_add, map_smul, LinearMap.trace_smulRight, hy] at this
  linear_combination this
end
variable {p : ℕ} [Fact p.Prime] {Γ κ : Type} [Group Γ]
theorem invariant_functional_rmS {O : Subgroup Γ} [O.Normal] {μ τ} (hε : rmS p (1 : Γ → ℂ_[p]) μ = τ) {ε : (Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ε1 : ∀ s f, ε (rmR p O s f) = ε f) (f) : ε (rmS p (rmR p O) μ f) = τ * ε f := by
  rw [show ε (rmS p (rmR p O) μ f) = _ from map_rmS (ε ∘ₗ applyₗ f) (rmR p O) μ, show (ε ∘ₗ applyₗ f) ∘ rmR p O = toSpanSingleton ℂ_[p] ℂ_[p] (ε f) ∘ (1 : Γ → ℂ_[p]) from _root_.funext fun s => (ε1 s f).trans (one_smul ℂ_[p] (ε f)).symm, ← map_rmS, hε]
  rfl
open TrivSqZeroExt in
theorem relator_limit_eq_multiplier [TopologicalSpace Γ] {h : ℕ} {π : FreeGroup (Fin h ⊕ Fin h) →* Γ} {D} (hD : tmF D) {r} (hr : r = rel (.of ∘ .inl) (.of ∘ .inr)) (P : π r = 1) {U : Filter κ} [U.NeBot] {w : κ → _ → FreeGroup (Fin h ⊕ Fin h)} {m : κ → _} {y : _ → Γ}
    (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (y i))) (h2 : ∀ f : Γ → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    {l l' : Γ → ℂ_[p]} (c : Continuous l) (c' : Continuous l') (a : ∀ s t, l (s * t) = l s + l t) (a' : ∀ s t, l' (s * t) = l' s + l' t) {ω} (ω0 : ω ≠ 0)
    (e : ∑ i, (l (π (.of (.inl i))) * l' (π (.of (.inr i))) - l (π (.of (.inr i))) * l' (π (.of (.inl i)))) = ω) {τ} (e' : ∑ i, (l (y (.inl i)) * l' (y (.inr i)) - l (y (.inr i)) * l' (y (.inl i))) = τ * ω)
    {t} (ht : Tendsto (fun z => lift ((1 : Γ → ℂ_[p]) ∘ π) (m z)) U (𝓝 t)) : t = τ := by
  let φ : FreeGroup (Fin h ⊕ Fin h) →* DualNumber ℂ_[p] := ⟨⟨fun s => 1 + inr (l (π s)), TrivSqZeroExt.ext (by simp) (by simpa using a 1 1)⟩, fun s t => TrivSqZeroExt.ext (by simp) (by simp [DualNumber.snd_mul, a, add_comm])⟩
  have f1 b : (lift φ b).fst = lift (1 : FreeGroup (Fin h ⊕ Fin h) →* ℂ_[p]) b := (map_freeAbelianGroup_lift (fstHom ℂ_[p] ℂ_[p] ℂ_[p]) φ b).trans (congrArg (lift · b) (_root_.funext fun s => by simp [φ]))
  have f2 b : (lift φ b).snd = lift (l ∘ π) b := (map_freeAbelianGroup_lift (sndHom ℂ_[p] ℂ_[p]) φ b).trans (congrArg (lift · b) (_root_.funext fun s => by simp [φ]))
  obtain ⟨k, -⟩ := isTwistedCocycle_sum_foxDerivative hD φ fun j => (inl (l' (π (.of j))) : DualNumber ℂ_[p])
  set C := fun s => ∑ j, lift φ (D s j) • (inl (l' (π (.of j))) : DualNumber ℂ_[p]) with hC
  have c1 s : (C s).fst = l' (π s) := by
    rw [show l' (π s) = _ from twistedCocycle_eq_fox_sum hD (φ := (1 : _ →* ℂ_[p])) (c := l' ∘ π) (fun s t => by simp [a']) s]
    simp [hC, fst_sum, f1]
  have c2 (x : _ → FreeGroup (Fin h ⊕ Fin h)) : (C (FreeGroup.lift x r)).snd = ∑ i, (l (π (x (.inl i))) * l' (π (x (.inr i))) - l (π (x (.inr i))) * l' (π (x (.inl i)))) := by
    rw [hr, ProSigmaSurfaceGroups.map_surfaceRel, twistedCocycle_rel k, snd_sum]
    simp [DualNumber.snd_mul, c1, φ]
  have c3 : (C r).snd = ω := by simpa only [e, FreeGroup.lift_of_apply] using c2 .of
  have := (tendsto_finsetSum Finset.univ fun j _ => (h2 l c j).mul_const (l' (π (.of j)))).add (ht.mul_const ω)
  refine mul_right_cancel₀ ω0 (Eq.trans (by simp) ((tendsto_nhds_unique (this.congr fun z => ?_) (tendsto_finsetSum Finset.univ fun i _ => ((((c.tendsto _).comp (h1 (.inl i))).mul ((c'.tendsto _).comp (h1 (.inr i)))).sub
    (((c.tendsto _).comp (h1 (.inr i))).mul ((c'.tendsto _).comp (h1 (.inl i))))))).trans e'))
  refine Eq.trans ?_ (c2 (w z))
  have : C (FreeGroup.lift (w z) r) = ∑ j, lift φ (D (FreeGroup.lift (w z) r) j - m z * D r j) * inl (l' (π (.of j))) + lift φ (m z) * C r := by
    simp only [hC, ← liftMonoid_coe, map_sub, map_mul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, sub_add_cancel]
  rw [this, snd_add, snd_sum, DualNumber.snd_mul, c1, c3, P, show l' 1 = 0 by simpa using a' 1 1, f1]
  simp only [DualNumber.snd_mul, f2, snd_inl, fst_inl, mul_zero, zero_add, add_zero]
  rfl
section
variable {O : Subgroup Γ} [O.Normal] {h : ℕ} {π : FreeGroup (Fin h ⊕ Fin h) →* Γ} {U : Filter κ} {v : Γ →* Γ} [TopologicalSpace Γ] [IsTopologicalGroup Γ] (cv : Continuous v) (vO : ∀ y, v y ∈ O ↔ y ∈ O) (x₀ : Γ) (o : IsOpen (O : Set Γ)) {D} (hD : tmF (I := Fin h ⊕ Fin h) D) {r : FreeGroup (Fin h ⊕ Fin h)}
include o hD
set_option maxHeartbeats 800000 in
include cv vO in
theorem fixedCoset_count_eq_lefschetz [CompactSpace Γ] (hr : r = rel (.of ∘ .inl) (.of ∘ .inr)) (P1 : DenseRange π) (P : π r = 1) [U.NeBot] {w : κ → _ → FreeGroup (Fin h ⊕ Fin h)} {m : κ → _}
    (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (v (π (.of i))))) (h2 : ∀ f : Γ → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    {J : _ → _ → Γ →₀ ℤ_[p]} {μ} (hJ : ∀ i j (f : Γ → ℂ_[p]), (∀ y, ∀ n ∈ O, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (D (w z i) j)) U (𝓝 (rmS p f (J i j))))
    (hμ : ∀ f : Γ → ℂ_[p], (∀ y, ∀ n ∈ O, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (m z)) U (𝓝 (rmS p f μ))) {τ} (hε : rmS p (1 : Γ → ℂ_[p]) μ = τ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → Γ → ℂ_[p]} {x : ι → Γ} (l1 : ∀ a, Continuous (l a) ∧ (∀ y ∈ O, ∀ z ∈ O, l a (y * z) = l a y + l a z) ∧ x a ∈ O ∧ ∀ b, l a (x b) = if a = b then 1 else 0)
    (l2 : ∀ f : Γ → ℂ_[p], Continuous f → (∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + f z) → ∀ y ∈ O, f y = ∑ a, l a y * f (x a)) (n : Fintype.card ι + 2 * O.index = (h + h) * O.index + 2) :
    1 + τ - ∑ a, l a (x₀ * v (x a) * x₀⁻¹) = rmS p (fun s => (Nat.card {y : Γ ⧸ O // y.out⁻¹ * x₀ * v y.out * s ∈ O} : ℂ_[p])) (.single 1 1 - ∑ i, J i i + μ) := by
  classical
  have := O.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Γ ⧸ O)
  obtain ⟨fB, nB, t1⟩ := trace_rmA_eq_trace_add_sum cv vO x₀ o l1 l2
  obtain ⟨d, hd⟩ : ∃ d : rmB p O →ₗ[ℂ_[p]] Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p], ∀ β j, d β j = rmC β (π (.of j)) := ⟨pi fun j => pi fun y => rmE (y.out * π (.of j)) - rmE y.out, fun _ _ => _root_.funext fun _ => rfl⟩
  have cc (β : rmB p O) s : rmC β (π s) = ∑ j, lift ((rmR p O).comp π) (D s j) (d β j) := by
    simp only [hd]
    exact twistedCocycle_eq_fox_sum hD (φ := (rmR p O).comp π) (c := fun s => rmC β (π s)) (fun s t => (congrArg (rmC β) (map_mul π s t)).trans (tmC_rmC β (π s) (π t))) s
  obtain ⟨d2, dd⟩ : ∃ d2 : (_ → Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] Γ ⧸ O → ℂ_[p], ∀ ξ, d2 ξ = ∑ j, lift ((rmR p O).comp π) (D r j) (ξ j) := ⟨∑ j, lift ((rmR p O).comp π) (D r j) ∘ₗ proj j, fun _ => LinearMap.sum_apply ..⟩
  obtain ⟨ε, ee⟩ : ∃ ε : (Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ f, ε f = ∑ y, f y := ⟨∑ y, proj y, fun _ => LinearMap.sum_apply ..⟩
  have ε1 s f : ε (rmR p O s f) = ε f := by rw [ee, ee]; exact (Group.mulRight_bijective (s : Γ ⧸ O)).sum_comp f
  have oJ i j := tmW_lift_translation (hJ i j)
  have rl j := sum_lift_relator_mul_eq o hD h1 h2 j (J := fun i => rmS p (rmR p O) (J i j)) (oJ · j) (tmW_lift_translation hμ)
  have k3 β : d (rmA p cv vO x₀ β) = (pi fun i => ∑ j, (funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * rmS p (rmR p O) (J i j)) ∘ₗ proj j : (Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]) (d β) := _root_.funext fun i => by
    rw [hd, pi_apply]; exact rmA_differential_eq_sum cv vO x₀ β (h1 i) (cc β) (oJ i)
  have k4 := differential_comm_pi dd (fun j => lift_mul_funLeft_comm vO x₀ (D r j)) rl
  have k1 : finrank ℂ_[p] (rmB p O) + finrank ℂ_[p] (Γ ⧸ O → ℂ_[p]) = finrank ℂ_[p] (Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]) + 2 := by
    rw [← nB, finrank_pi_fintype ℂ_[p] (M := fun _ : Fin h ⊕ Fin h => Γ ⧸ O → ℂ_[p]), finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card (α := Γ ⧸ O)]
    simpa [two_mul, add_assoc, Subgroup.index] using n
  obtain ⟨u, u0, u1, u2⟩ := exists_fixed_generator_ker cv vO x₀ P1 hd cc
  have k2 f : ε ((funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * rmS p (rmR p O) μ) f) = τ * ε f := by
    rw [End.mul_apply, ee, ← invariant_functional_rmS hε ε1 f, ee]; exact (rmT_bijective vO x₀).sum_comp (rmS p (rmR p O) μ f)
  have t2 := trace_add_trace_eq_of_five_term d d2 ε u0 u1 (fun β => by rw [dd, ← cc, P, isTwistedCocycle_apply_one (tmC_rmC β)]) (ker_sum_eq_range o hD hr P1 dd ee ε1) (range_eq_top.2 fun c => ⟨Pi.single 1 c, (ee _).trans (Fintype.sum_pi_single' _ _)⟩).symm k1 u2 k3 k4 k2
  have t0 := trace_funLeft_mul_eq_card (p := p) vO x₀ (.single 1 1)
  rw [rmS_single (rmR p O), map_one, map_one, one_smul, mul_one] at t0
  rw [trace_pi_eq_sum_diag, t1, t0, trace_funLeft_mul_eq_card, Finset.sum_congr rfl fun i _ => trace_funLeft_mul_eq_card vO x₀ (J i i)] at t2
  rw [map_add, map_sub, map_sum]
  linear_combination -t2
end
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom) in
theorem lefschetz_number_eq_index_mul {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {q} (hk : HasMultiplier₂ k q) {O : Subgroup Y.Q} [O.Normal] (f : IsOpenInvariant k O) (t : ∀ y, y⁻¹ * k y ∈ O) : ∃ c : ℤ_[p], 1 + zC p q - tr p k O = O.index * zC p c := by
  classical
  have : MeasureValuedCocycles.Pf Y.Q := {}
  let x : Fin Y.g ⊕ Fin Y.g → Y.Q := Sum.elim Y.a Y.b
  have P : isOneRelatorPresentation p (FreeGroup.lift x) (rel (.of ∘ .inl) (.of ∘ .inr)) := ⟨fun y => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (FreeGroup.lift x).range.topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ ⟨.of i, by simp [x]⟩) y, (ProSigmaSurfaceGroups.map_surfaceRel _ _ _).trans (by simpa [Function.comp_def, x] using Y.sf.2.1), Y.pro, fun D _ _ d μ z => by
      obtain ⟨t, ⟨a, u, v⟩, -⟩ := Y.sf.2.2 D d _ _ ((ProSigmaSurfaceGroups.map_surfaceRel μ _ _).symm.trans z)
      exact ⟨t, a, FreeGroup.ext_hom _ _ (by
        rintro (i | i)
        exacts [by simpa [x] using congrFun u i, by simpa [x] using congrFun v i])⟩⟩
  let v : Y.Q →* Y.Q := k.toMonoidHom
  obtain ⟨D, hD⟩ := exists_fox_derivative (I := Fin Y.g ⊕ Fin Y.g)
  obtain ⟨κ, F, w, m, h1, h2⟩ := foxDerivativeLimit_key P hD v
  have := O.quotient_finite_of_isOpen f.1
  choose J hJ using fun i j => exists_tendsto_lift_rmS (p := p) O (FreeGroup.lift x) F fun z => D (w z i) j
  obtain ⟨μ, hμ⟩ := exists_tendsto_lift_rmS (p := p) O (FreeGroup.lift x) F m
  have hε : rmS p (1 : Y.Q → ℂ_[p]) μ = zC p q := by
    let i0 : Fin Y.g := ⟨0, by have := Y.sf.1; omega⟩
    obtain ⟨l, cl, l1, l2⟩ := FinitelyGeneratedFields.et_ex Y.sf (fun k => if k = i0 then 1 else 0) fun _ => 0
    obtain ⟨l', cl', l1', l2'⟩ := FinitelyGeneratedFields.et_ex Y.sf (fun _ => 0) fun k => if k = i0 then 1 else 0
    have e := hk.2 l l' cl cl'
    have e0 : om p Y.a Y.b l l' = 1 := by simp [om, l1, l2, l1', l2']
    rw [e0, mul_one] at e
    refine relator_limit_eq_multiplier hD rfl P.2.1 h1 h2 (l := fun s => zC p (l s).toAdd) (l' := fun s => zC p (l' s).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp cl) (SurfaceActionWeightCriterion.continuous_zC.comp cl') (fun s t => by simp) (fun s t => by simp) (ω := 1) one_ne_zero ?_ ?_ (hμ 1 fun _ _ _ => rfl)
    · simpa [om, x] using congrArg (zC p) e0
    · simpa [om, x, v] using congrArg (zC p) e
  obtain ⟨h', x', l', sf', b'⟩ := exists_surface_generators_dual_basis Y f.1
  have key := fixedCoset_count_eq_lefschetz (O := O) (v := v) hk.1 f.2 1 f.1 hD rfl P.1 P.2.1 h1 h2 hJ hμ hε (l := fun a s => zC p (l' a s)) (x := fun a => (x' a).1)
    (fun a => ⟨SurfaceActionWeightCriterion.continuous_zC.comp (b'.1 a).1.1, fun s u t v => (congrArg (zC p) ((b'.1 a).1.2.2 _ u _ v)).trans (map_add _ _ _), (x' a).2, fun c => (congrArg (zC p) ((b'.1 a).2.2 c)).trans (by simp [apply_ite])⟩)
    (fun g cg a s u => by
      have := b'.2 ((O : Set Y.Q).indicator g) ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen f.1, f.1⟩ cg, fun y m => Set.indicator_of_notMem m _, fun y s z t => by
        rw [Set.indicator_of_mem s, Set.indicator_of_mem t, Set.indicator_of_mem (O.mul_mem s t), a y s z t]⟩ s
      rw [Set.indicator_of_mem u] at this
      exact this.trans (Finset.sum_congr rfl fun a _ => congrArg _ (Set.indicator_of_mem (x' a).2 _))) (by
      have r2 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h' _ ⟨f.1, x', fun _ => rfl, sf'⟩).1
      obtain ⟨g', hg⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans Y.sf.1)
      rw [Fintype.card_sum, Fintype.card_fin, r2, hg, Nat.add_sub_cancel]
      ring)
  have cd s : (Nat.card {y : Y.Q ⧸ O // y.out⁻¹ * 1 * v y.out * s ∈ O} : ℂ_[p]) = O.index * zC p (if s ∈ O then 1 else 0) := by
    have a (y : Y.Q ⧸ O) : y.out⁻¹ * 1 * v y.out ∈ O := by rw [mul_one]; exact t y.out
    by_cases n : s ∈ O
    · rw [if_pos n, map_one, mul_one, Nat.card_congr (Equiv.subtypeUnivEquiv fun y => O.mul_mem (a y) n)]; rfl
    · have : IsEmpty {y : Y.Q ⧸ O // y.out⁻¹ * 1 * v y.out * s ∈ O} := ⟨fun y => n ((O.mul_mem_cancel_left (a y.1)).1 y.2)⟩
      rw [if_neg n, map_zero, mul_zero, Nat.card_of_isEmpty, Nat.cast_zero]
  refine ⟨(.single 1 1 - ∑ i, J i i + μ : Y.Q →₀ ℤ_[p]).sum fun s c => c * if s ∈ O then 1 else 0, ?_⟩
  rw [b'.tr hk.1 f, Matrix.trace, map_sum]
  refine Eq.trans ?_ (key.trans ?_)
  · simp [mx, v]
  · rw [weighted_sum_eq_finsupp_sum, Finsupp.sum, Finsupp.sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [cd, map_mul, smul_eq_mul]; ring
end ProPGrothendieck.SO.A
