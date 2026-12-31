import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.StabiliserAutomorphisms

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
theorem vanishesOnStepBlock_of_conj {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ : Pt p V} {σ : MulAut V} {S' S : Submodule ℂ_[p] (V → ℂ_[p])} (h : isCharacterStabiliserMonoid N ψ) (g : σ ∈ stabiliserAutSubgroup N ψ) {l l' : V → ℂ_[p]} {θ θ' : V →* DualNumber ℂ_[p]}
    (a : ∀ y, θ y = ⟨ψ y, ψ y * l y⟩) (a' : ∀ y, θ' y = ⟨ψ y, ψ y * l' y⟩) (hl : ∀ k ∈ N, l ∘ k = l) (e : ∀ y, l y = l' (σ y)) {T T' : (V → V) → ℂ_[p]} (t : ∀ k ∈ N, ∀ A, IsActionOnCohomology θ k A → (LinearMap.trace _ _ A).snd = T k)
    (t' : ∀ k ∈ N, ∀ A, IsActionOnCohomology θ' k A → (LinearMap.trace _ _ A).snd = T' k) (w : vanishesOnStepBlock N ψ S' S fun k => T' (σ ∘ k ∘ σ.symm)) : vanishesOnStepBlock N ψ S' S T := fun b b' s o => by
  have : ∀ k ∈ N, T k = T' (σ ∘ k ∘ σ.symm) := fun k m => by
    obtain ⟨A, u⟩ := exists_cohomology_action_of_direction_invariant h a hl m
    obtain ⟨F, f⟩ := exists_cohomology_equiv_conj_transport (ψ' := θ') σ g.1 g.2.1 (fun y => by rw [a, a', e, MulEquiv.apply_symm_apply, show ψ (σ.symm y) = ψ y from (inv_mem g).2.2.1 y]) u
    rw [← t k m A u, ← t' _ ((g.2.2.2 _).2 m) _ f, LinearMap.trace_conj']
  exact .trans (Finsupp.sum_congr fun k m => Finsupp.sum_congr fun k' m' => by rw [this _ ((h.2.2 k' (s (.inr m'))).1 k (s (.inl m)))]) (w b b' s o)
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem holdsOffThinSet_ne_one (u : IsUniversalSurfaceCharacter x χ) : HoldsOffThinSet fun ψ : Pt p O => ψ ≠ 1 := by
  obtain ⟨e, c, v, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => p) fun _ => (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2
  exact ⟨_, sub_mem (character_apply_mem_boundedFunctions (x (.inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩))) (character_apply_mem_boundedFunctions 1), ⟨e.toMonoidHom.comp χ, trivial, c.comp u.2.2.1, by simpa [u.2.2.2, v] using (Fact.out : p.Prime).ne_zero⟩,
    fun ψ _ _ n o => n (by simp [o])⟩
theorem exists_pr_of_dual_lift [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {e : SurfacePowerSeriesRing p h →+* ℂ_[p]} (ce : Continuous e) {ψ : Pt p O} (n : ψ ≠ 1)
    (eψ : ψ = e.toMonoidHom.comp χ) {m : O → ℂ_[p]} {θ : O →* DualNumber ℂ_[p]} (hθ : ∀ y, θ y = ⟨ψ y, ψ y * m y⟩) {v : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p]} (v1 : Continuous v) (v2 : θ = v.toMonoidHom.comp χ)
    (v3 : ∀ f, (v f).fst = e f) (c) (q : c ∈ ContinuousTwistedCocycles ψ) : ∃ b, IsCupProductPrimitive₂ 1 ψ m c b := by
  subst eψ
  rw [(cocycles_eq_g3Z_and_finrank p2 hQ u ce n).1] at q
  obtain ⟨d, w, rfl⟩ := SetLike.le_def.1 (span_le (p := (dualCocyclePairs θ).map (LinearMap.fst _ _ _)) |>.2 (by
    rintro _ ⟨d, q, rfl⟩
    exact ⟨(e ∘ d, TrivSqZeroExt.snd ∘ v ∘ d), show pairToDualNumber _ ∈ ContinuousTwistedCocycles θ from (funext fun y => TrivSqZeroExt.ext (v3 _) rfl : v ∘ d = pairToDualNumber (e ∘ d, TrivSqZeroExt.snd ∘ v ∘ d)) ▸
      mem_Zc_iff_continuous_cocycle.2 ⟨v1.comp (mem_Zc_iff_continuous_cocycle.1 q).1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 q).2, v2]⟩, rfl⟩)) q
  exact ⟨_, ((mem_dualCocyclePairs_iff hθ _ _).1 w).2⟩
end
set_option maxHeartbeats 400000 in
theorem tracesOfConstantDeformations_of_nodalCurveReduction (_ : BoundedFunctionRingProperties) (_ : SpansStabiliseUniformly) (hg : LogarithmsOnPolynomialFunctions) : TracesOfConstantDeformations := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ i0 c0 O le oO C' C l rC' rC lC _ n2 hl sq cs
  have ke := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ i0 c0 O le oO).2
  have lw := hg p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7
  have ad := ad_k hg p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7
  have lq := leafAction_condition_of_nodalCurveReduction hg p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7
  have sm : ∀ k ∈ κ.range, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k := by rintro _ ⟨e, rfl⟩; exact h7 e
  have cr := exists_characteristic_le_of_isProPSurfaceGroup hQ h3
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O oO
  have w := ub_of_uv hQ u
  have := w.1
  obtain ⟨_, -⟩ := (boundedRingNoetherianFactorial_holds p O (fv_holds₂ w)).2.1
  generalize κ.range = G at *
  have fd := (ad.2 O oO).2.2
  have kl : ∀ k ∈ G, ∀ K ≤ ktH p O, ∀ r ≠ 0, (∀ φ ∈ K, φ ∘ ⇑(k ^ r) ∈ K) → ∀ m ∈ K, lg k m ∈ K := fun k o K s r r0 q m n => by
    obtain ⟨W, ρ, L, w1, _, w2, w3, -⟩ := lw {m} (by simpa using le_ho oO cr (s n))
    have mW := w1 m (by simp)
    exact log_mem_of_pow_preserves (fun φ v => (w2 φ v).1) (fun i φ v => (w3 ⟨_, pow_mem o i⟩ ⟨φ, v⟩).1 ▸ (ρ _ _).2) mW ((w3 ⟨k, o⟩ ⟨m, mW⟩).2.1 ▸ (L _ _).2) (w3 ⟨k, o⟩ ⟨m, mW⟩).2.2 (fun i => tendsto_aut_pow_apply hQ h3 (sm _ (pow_mem o i))) r0 q n
  obtain ⟨O₁, d, c1, H⟩ := ev_and₂ (ev_and₂ rC'.2 rC.2) (ev_and₂ (ev_and₂ n2 sq) (cs.elim (ev_mono₃ · fun _ o => holdsOffThinSubset_mono o fun _ _ _ => Or.inl) fun o => ev_mono₃ sq fun _ _ => Th_of_forall_continuous fun _ _ => .inr o))
  obtain ⟨O₂, l2, c2⟩ := cr O oO
  refine ⟨O₁ ⊓ O₂, d + 1, cr_inf₂ c1 c2, fun O' l' d' m c' => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
  obtain ⟨⟨s', s⟩, ⟨n2, sq⟩, cs⟩ := H O' (l'.trans inf_le_left) d' (by omega) c'
  obtain ⟨k1, k2, k3⟩ := ke O' ((l'.trans inf_le_right).trans l2) c'
  have k4 := (dr_le_self d').trans k1
  obtain ⟨r, r1, r2⟩ := k3 _ k4
  obtain ⟨k2, k5⟩ := k2 d'
  rw [k5]
  generalize dr (HomologyTrivialStabilizer p G O') d' = K at *
  have rN : ∀ k, ⇑(r k) ∈ rs K O := fun k => r1 ▸ ⟨k, rfl⟩
  have hN : ∀ ψ : Pt p O, Continuous ψ → isCharacterStabiliserMonoid (rs K O) ψ := fun ψ c => ⟨c, ⟨1, one_mem _, fun _ => rfl⟩, fun k o => ⟨fun k' ⟨j, v, e⟩ => o.elim fun i z => ⟨i * j, mul_mem z.1 v, fun y => (z.2 _).trans (congrArg i (e y))⟩, by
    obtain ⟨k, rfl⟩ := r1 ▸ o
    exact ⟨(r k).toMonoidHom, rfl, (r2 k).1, fun y => ((r2 k).2.2 ψ c y).symm⟩⟩⟩
  have hm : ∀ m : Q → ℂ_[p], IsZeroExtendedHom O m → ∀ k ∈ rs K O, (m ∘ (↑)) ∘ k = m ∘ (↑) := fun m o k ⟨j, v, e⟩ => funext fun y => (congrArg m (e y)).trans (congrFun ((mem_nn_iff.1 (k4 v)).2.2 m o) y)
  choose t ht using fun k : K => exists_trace_eq_eval p2 hQ u (r k).toMonoidHom (r2 k).1 (r2 k).2.2
  have un : ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], e.toMonoidHom.comp χ ≠ 1 → ∃ i, IsUnit (e (.X i)) := fun e n => by
    by_contra! o
    exact n (MonoidHom.ext (kl_one (exists_foxVector p2 hQ u) e fun i => by simpa using o i))
  let j : (O → O) → K := Function.invFun fun k => r k
  have hj : ∀ k ∈ rs K O, r (j k) = k := fun k o => Function.invFun_eq (f := fun k => ⇑(r k)) (r1 ▸ o :)
  rintro k ⟨k₀, m0, e0⟩
  have kK : ⁅K, K⁆ ≤ K := Subgroup.commutator_le.2 fun a u b v => mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v)
  have mk : k ∈ rs K O := ⟨k₀, kK m0, e0⟩
  obtain ⟨ev, hev⟩ := exists_evaluation_universalCharacter w
  have ee := fun ψ c => (MonoidHom.ext (hev ψ c).2 : (ev ψ).toMonoidHom.comp χ = ψ)
  suffices ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → ∑ i, l (x i) * e (onePlusXMulPderiv i (t (j k))) = 0 from fun ψ z A B c c' n n' o a b => by
    rw [ht _ _ _ ψ (hev ψ c).1 (ee ψ c).symm (un _ (by rwa [ee ψ c])) A (by rwa [← hj k mk] at a),
      ht _ _ _ _ (hev _ (c.mul c')).1 (ee (ψ * z) (c.mul c')).symm (un _ (by rwa [ee (ψ * z) (c.mul c')])) B (by rwa [← hj k mk] at b)]
    refine (eval_eq_of_direction_kills_series (l := fun y : O => l y) ⟨hl.1.comp continuous_subtype_val, fun a b => hl.2.2 _ a.2 _ b.2⟩ c' o w (fun ω q => ?_) (hev ψ c).1 (hev _ (c.mul c')).1 fun y => by rw [(hev ψ c).2, (hev _ (c.mul c')).2]; rfl).symm
    obtain ⟨θ, hθ⟩ := exists_dualNumber_deformation ω hl
    obtain ⟨v, v1, v2, v3⟩ := exists_dualNumber_eval hQ u (hev ω q).1 hl.1 (θ := θ) (by simpa only [(hev ω q).2] using hθ)
    exact ⟨(TrivSqZeroExt.sndHom ℂ_[p] ℂ_[p]).toAddMonoidHom.comp v.toAddMonoidHom, TrivSqZeroExt.continuous_snd.comp v1, fun y => congrArg TrivSqZeroExt.snd ((DFunLike.congr_fun v2 y).symm.trans (hθ y)),
      (v3 _).2.trans (this _ (hev ω q).1)⟩
  have t1 := holdsOffThinSet_ne_one u
  refine sum_eval_eq_zero_of_general_torsion_points hQ u _ _ (holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain n2 sq) (Th_and_of_isDomain cs t1)) ?_)
  rintro ψ - c ⟨⟨n2, sq⟩, cs, n⟩ z e ce eψ
  let T : (Q → ℂ_[p]) → (O → O) → ℂ_[p] := fun m k => ∑ i, m (x i) * e (onePlusXMulPderiv i (t (j k)))
  have hT : ∀ m, IsZeroExtendedHom O m → ∃ θ : O →* DualNumber ℂ_[p], (∀ y, θ y = ⟨ψ y, ψ y * m y⟩) ∧ (∀ k ∈ rs K O, ∀ A, IsActionOnCohomology θ k A → (LinearMap.trace _ _ A).snd = T m k) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ b, IsCupProductPrimitive₂ 1 ψ (m ∘ (↑)) c b := fun m o => by
    obtain ⟨θ, hθ⟩ := exists_dualNumber_deformation ψ o
    obtain ⟨v, v1, v2, v3⟩ := exists_dualNumber_eval hQ u ce o.1 (θ := θ) fun y => (hθ y).trans (by rw [eψ]; rfl)
    refine ⟨θ, hθ, fun k q A a => by
      rw [ht _ _ v θ v1 v2 ((un e fun z => n (eψ.trans z)).imp fun i s => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [(v3 _).1])) A (by rwa [← hj k q] at a), (v3 _).2], fun c q => ?_⟩
    exact exists_pr_of_dual_lift p2 hQ u ce n eψ hθ v1 v2 (fun f => (v3 f).1) c q
  have := fd ψ
  have hn := hN ψ c
  obtain ⟨θ, θ1, θ2, θ3⟩ := hT l hl
  obtain ⟨τ, τ1, τ2, τ3⟩ := exists_form_vanishing_of_constant_deformation hn θ1 (hm l hl) θ3 (s' ψ c) (s ψ c) (lC ψ) sq
  have τ4 : ∀ k ∈ rs K O, T l k = τ (LinearMap.funLeft _ _ k) := fun k q => let ⟨A, a⟩ := exists_cohomology_action_of_direction_invariant hn θ1 (hm l hl) q; (θ2 k q A a).symm.trans (τ1 k q A a)
  obtain cs | cs := cs
  · have q : ∀ k, LinearMap.funLeft _ _ (r k) - 1 ∈ stepAnnihilator (pullbackAlgebra hn) (C ψ) (ContinuousTwistedCocycles ψ) := fun k => mem_stepAnnihilator.2 ⟨sub_mem (funLeft_mem_pullbackAlgebra hn (rN k)) (one_mem _), fun c o => cs (mem_sup_right (subset_span ⟨_, rN k, c, o, rfl⟩))⟩
    let f : K →* Multiplicative ℂ_[p] := .mk' (fun k => .ofAdd (τ (LinearMap.funLeft _ _ (r k)))) fun a b => by
      have := τ3 _ (q b) _ (q a)
      simp only [sub_mul, mul_sub, map_sub, τ2, one_mul, mul_one] at this
      rw [← ofAdd_add, map_mul]
      exact congrArg _ (.trans (b := τ (_ * _)) rfl (by linear_combination this))
    obtain ⟨k, v, rfl⟩ := (K.map_subtype_commutator).ge m0
    refine (τ4 _ mk).trans (.trans (congrArg (τ <| LinearMap.funLeft _ _ ·) (funext fun y => Subtype.ext ((e0 y).trans ((r2 k).2.1 y).symm))) (Abelianization.commutator_subset_ker f v))
  refine eq_zero_of_vanishesOnStepBlock hn (s ψ c) τ4 τ3 (fun S' S v cn => ?_) mk
  let K' : Submodule ℂ_[p] (Q → ℂ_[p]) := ktH p O ⊓
    { carrier := {m | vanishesOnStepBlock (rs K O) ψ S' S (T m)}
      add_mem' := fun u v b b' m o => by simpa [T, add_mul, mul_add, Finset.sum_add_distrib, -Fintype.sum_sum_type] using congrArg₂ (· + ·) (u b b' m o) (v b b' m o)
      zero_mem' := fun _ _ _ _ => by simp [T]
      smul_mem' := fun a _ u b b' m o => by simpa only [T, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ a, ← Finsupp.mul_sum, mul_zero] using congrArg (a * ·) (u b b' m o) }
  refine (span_le (p := K').2 ?_ cs).2
  rintro _ ⟨g, g1, g', g2, m, o, rfl⟩
  refine bracket_mem_of_preserves (K := K') inf_le_left (fun m o m' o' => ?_) (fun i : G => lg i.1) (fun g m o => ?_) ⟨g, g1⟩ ⟨g', g2⟩ o
  · by_contra! q
    refine n2 S' S v cn ⟨m, m', o, o', fun a b w => ?_⟩
    have o'' := add_mem (smul_mem _ a o) (smul_mem _ b o')
    obtain ⟨θ, θ1, θ2, -⟩ := hT _ o''
    exact q a b ⟨o'', vanishesOnStepBlock_of_kw hn θ1 (hm _ o'') θ2 w⟩
  obtain ⟨M, cM, hM⟩ := le_ker oO cr z
  have cg := fun n : ℕ => (sm _ (pow_mem g.2 n)).1
  obtain ⟨i, i0, hi⟩ := exists_pow_trivial_mod_characteristic₂ cg (lq g g.2) cM
  have gO : ∀ y, (g.1 ^ i) y ∈ O ↔ y ∈ O := fun y => by rw [← O.mul_mem_cancel_left (y := y) (hM _ (hi y)).1, inv_mul_cancel_right]
  refine ⟨kl g g.2 _ le_rfl i i0 (fun φ q => ho_comp_mulAut q (cg i) gO) m o, ?_, fun m' o' a => by
    rw [(ad_lin ad g.2 (le_ho oO cr o) (le_ho oO cr (smul_mem _ a o')) a).2.1, (ad_lin ad g.2 (le_ho oO cr o') (le_ho oO cr o') a).2.2]⟩
  have gG := pow_mem g.2 i
  let σ : MulAut O := ⟨(g.1 ^ i).toEquiv.subtypeEquiv fun y => (gO y).symm, fun y z => Subtype.ext (map_mul (g.1 ^ i) _ _)⟩
  have gσ : σ ∈ stabiliserAutSubgroup (rs K O) ψ := ⟨((cg i).comp continuous_subtype_val).subtype_mk _, ((sm _ (inv_mem gG)).1.comp continuous_subtype_val).subtype_mk _, fun y => by
      have := congrArg (· * ψ y) (hM _ (hi y)).2
      simp only [one_mul, ← map_mul] at this
      exact (congrArg ψ (Subtype.ext (inv_mul_cancel_right _ _).symm)).trans this,
    fun k => ⟨fun ⟨a, b, e⟩ => ⟨_, (Subgroup.mem_set_normalizer_iff.1 (k2 (inv_mem gG)) a).1 b, fun y => by
      have := e (σ y)
      rw [Function.comp, Function.comp, σ.symm_apply_apply] at this
      exact ((g.1 ^ i).symm_apply_apply _).symm.trans (congrArg (g.1 ^ i).symm this)⟩, fun ⟨a, b, e⟩ => ⟨_, (Subgroup.mem_set_normalizer_iff.1 (k2 gG) a).1 b, fun y => congrArg (g.1 ^ i) (e _)⟩⟩⟩
  obtain ⟨i', j0, hw⟩ := exists_pow_vanishesOnStepBlock_conj gσ hn cn
  have pw : ∀ n : ℕ, (∀ y, (g.1 ^ (i * n)) y ∈ O ↔ y ∈ O) ∧ ∀ y : O, (g.1 ^ (i * n)) y = (σ ^ n) y := fun n => by
    induction n with
    | zero => simp
    | succ n q => rw [mul_add, mul_one, pow_add, pow_succ]; exact ⟨fun y => (q.1 _).trans (gO y), fun y => q.2 (σ y)⟩
  clear_value σ
  refine kl g g.2 _ inf_le_left _ (mul_ne_zero i0 j0) (fun φ q => ?_) m
  have o' := ho_comp_mulAut q.1 (cg _) (pw i').1
  obtain ⟨θ, θ1, θ2, -⟩ := hT _ o'
  obtain ⟨θ', θ3, θ4, -⟩ := hT _ q.1
  exact ⟨o', vanishesOnStepBlock_of_conj hn (pow_mem gσ i') θ1 θ3 (hm _ o') (fun y => congrArg φ ((pw i').2 y)) θ2 θ4 (hw _ q.2)⟩
end ProPGrothendieck.VirtuallySolubleAction
