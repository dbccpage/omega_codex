import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TranslationOfFunctions

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology FreeAbelianGroup Module LinearMap ProPGrothendieck.IR ProPGrothendieck.IR.J2
theorem differential_comm_pi {K M I : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype I] {a b : I → End K M} {d : (I → M) →ₗ[K] M} (dd : ∀ ξ, d ξ = ∑ j, a j (ξ j)) {Φ μ : End K M} (cm : ∀ j, a j * Φ = Φ * b j) {J : I → I → End K M}
    (rl : ∀ j, ∑ i, b i * J i j = μ * a j) (ξ) : d ((pi fun i => ∑ j, (Φ * J i j) ∘ₗ proj j : (I → M) →ₗ[K] I → M) ξ) = (Φ * μ) (d ξ) := by
  simp only [dd, pi_apply, LinearMap.sum_apply, comp_apply, proj_apply, map_sum, ← End.mul_apply, ← mul_assoc, cm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← rl, Finset.mul_sum, LinearMap.sum_apply]
  simp only [mul_assoc]
variable {p : ℕ} [Fact p.Prime] {Γ κ : Type} [Group Γ] {O : Subgroup Γ} [O.Normal] {h : ℕ} {π : FreeGroup (Fin h ⊕ Fin h) →* Γ} {U : Filter κ} {v : Γ →* Γ}
theorem invariant_functional_rmS₂ {μ} (hε : rmS p (1 : Γ → ℂ_[p]) μ = 1) {ε : (Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ε1 : ∀ s f, ε (rmR p O s f) = ε f) (f) : ε (rmS p (rmR p O) μ f) = ε f := by
  rw [show ε (rmS p (rmR p O) μ f) = _ from map_rmS (ε ∘ₗ applyₗ f) (rmR p O) μ, show (ε ∘ₗ applyₗ f) ∘ rmR p O = toSpanSingleton ℂ_[p] ℂ_[p] (ε f) ∘ (1 : Γ → ℂ_[p]) from _root_.funext fun s => (ε1 s f).trans (one_smul ℂ_[p] (ε f)).symm, ← map_rmS, hε]
  exact one_smul _ _
section
variable (vO : ∀ y, v y ∈ O ↔ y ∈ O) (x₀ : Γ)
theorem rmT_bijective [Finite (Γ ⧸ O)] : Function.Bijective (rmT vO x₀) := (Group.mulLeft_bijective _).comp (Finite.injective_iff_bijective.1 ((injective_iff_map_eq_one _).2 (QuotientGroup.mk_surjective.forall.2 fun y e => (QuotientGroup.eq_one_iff y).2 ((vO y).1 ((QuotientGroup.eq_one_iff _).1 e)))))
theorem lift_mul_funLeft_comm (b) : lift ((rmR p O).comp π) b * funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) = funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * lift (((rmR p O).comp v).comp π) b := by
  generalize e : funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) = Φ
  rw [show lift ((rmR p O).comp π) b * Φ = _ from map_freeAbelianGroup_lift (mulRight ℂ_[p] Φ) ((rmR p O).comp π) b, show Φ * lift (((rmR p O).comp v).comp π) b = _ from map_freeAbelianGroup_lift (mulLeft ℂ_[p] Φ) (((rmR p O).comp v).comp π) b]
  subst e
  exact congrArg (lift · b) (_root_.funext fun s => LinearMap.ext fun f => _root_.funext fun y => show f (rmT vO x₀ (y * π s)) = f (rmT vO x₀ y * v (π s)) by simp only [rmT, map_mul, mul_assoc]; rfl)
theorem trace_funLeft_mul_eq_card [Fintype (Γ ⧸ O)] (t) : trace ℂ_[p] _ (funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * rmS p (rmR p O) t) = rmS p (fun s => (Nat.card {y : Γ ⧸ O // y.out⁻¹ * x₀ * v y.out * s ∈ O} : ℂ_[p])) t := by
  refine (map_rmS (trace ℂ_[p] _ ∘ₗ mulLeft ℂ_[p] (funLeft ℂ_[p] ℂ_[p] (rmT vO x₀))) (rmR p O) t).trans (congrArg (rmS p · t) (_root_.funext fun s => (trace_funLeft_eq_card_fixed (K := ℂ_[p]) fun y => rmT vO x₀ y * s).trans (congrArg _ (Nat.card_congr (.subtypeEquivRight fun y => ?_)))))
  conv_lhs => rw [← y.out_eq', eq_comm]
  exact (QuotientGroup.eq (a := y.out) (b := x₀ * v y.out * s)).trans (by simp only [mul_assoc])
end
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] (cv : Continuous v) (vO : ∀ y, v y ∈ O ↔ y ∈ O) (x₀ : Γ) (o : IsOpen (O : Set Γ)) {D} (hD : tmF (I := Fin h ⊕ Fin h) D) {r : FreeGroup (Fin h ⊕ Fin h)}
theorem exists_fixed_generator_ker (P1 : DenseRange π) {d : rmB p O →ₗ[ℂ_[p]] Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]} (hd : ∀ β j, d β j = rmC β (π (.of j))) (cc : ∀ β s, rmC β (π s) = ∑ j, lift ((rmR p O).comp π) (D s j) (d β j)) :
    ∃ u ≠ 0, ℂ_[p] ∙ u = ker d ∧ rmA p cv vO x₀ u = u := by
  refine ⟨⟨1, continuous_const, by simp⟩, fun e => one_ne_zero (congrFun (congrArg Subtype.val e) 1), le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 (_root_.funext fun j => (hd _ j).trans (_root_.funext fun _ => sub_self _))) fun β k =>
      Submodule.mem_span_singleton.2 ⟨β.1 1, Subtype.ext (P1.equalizer (continuous_const (y := β.1 1 * 1)) β.2.1 (_root_.funext fun s => ?_))⟩, Subtype.ext rfl⟩
  have := congrFun (cc β s) (1 : Γ)
  rw [rmC_eq_translate_sub, one_mul, show d β = 0 from k] at this
  exact (mul_one _).trans (sub_eq_zero.1 (this.trans (by simp))).symm
include o hD
set_option maxHeartbeats 800000 in
include cv vO in
theorem trace_identity_fixed_point_count [CompactSpace Γ] (hr : r = rel (.of ∘ .inl) (.of ∘ .inr)) (P1 : DenseRange π) (P : π r = 1) [U.NeBot] {w : κ → _ → FreeGroup (Fin h ⊕ Fin h)} {m : κ → _}
    (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (v (π (.of i))))) (h2 : ∀ f : Γ → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    {J : _ → _ → Γ →₀ ℤ_[p]} {μ} (hJ : ∀ i j (f : Γ → ℂ_[p]), (∀ y, ∀ n ∈ O, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (D (w z i) j)) U (𝓝 (rmS p f (J i j))))
    (hμ : ∀ f : Γ → ℂ_[p], (∀ y, ∀ n ∈ O, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (m z)) U (𝓝 (rmS p f μ))) (hε : rmS p (1 : Γ → ℂ_[p]) μ = 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → Γ → ℂ_[p]} {x : ι → Γ} (l1 : ∀ a, Continuous (l a) ∧ (∀ y ∈ O, ∀ z ∈ O, l a (y * z) = l a y + l a z) ∧ x a ∈ O ∧ ∀ b, l a (x b) = if a = b then 1 else 0)
    (l2 : ∀ f : Γ → ℂ_[p], Continuous f → (∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + f z) → ∀ y ∈ O, f y = ∑ a, l a y * f (x a)) (n : Fintype.card ι + 2 * O.index = (h + h) * O.index + 2) :
    2 - ∑ a, l a (x₀ * v (x a) * x₀⁻¹) = rmS p (fun s => (Nat.card {y : Γ ⧸ O // y.out⁻¹ * x₀ * v y.out * s ∈ O} : ℂ_[p])) (.single 1 1 - ∑ i, J i i + μ) := by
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
  have k2 f : ε ((funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * rmS p (rmR p O) μ) f) = ε f := by
    rw [End.mul_apply, ee, ← invariant_functional_rmS₂ hε ε1 f, ee]; exact (rmT_bijective vO x₀).sum_comp (rmS p (rmR p O) μ f)
  have t2 := alternating_sum_trace_eq d d2 ε u0 u1 (fun β => by rw [dd, ← cc, P, isTwistedCocycle_apply_one (tmC_rmC β)]) (ker_sum_eq_range o hD hr P1 dd ee ε1) (range_eq_top.2 fun c => ⟨Pi.single 1 c, (ee _).trans (Fintype.sum_pi_single' _ _)⟩).symm k1 u2 k3 k4 k2
  have t0 := trace_funLeft_mul_eq_card (p := p) vO x₀ (.single 1 1)
  rw [rmS_single (rmR p O), map_one, map_one, one_smul, mul_one] at t0
  rw [trace_pi_eq_sum_diag, t1, t0, trace_funLeft_mul_eq_card, Finset.sum_congr rfl fun i _ => trace_funLeft_mul_eq_card vO x₀ (J i i)] at t2
  rw [map_add, map_sub, map_sum]
  linear_combination -t2
end ProPGrothendieck.SO.C
