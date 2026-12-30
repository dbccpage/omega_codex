import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.MapOnFunctions
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {A : Cu X Q}
theorem exists_class_of_unit (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) {u : X.Ω} (h : A.IsUnitFunction ⊤ u) : ∃ (l : Q → ℂ_[p]) (r : ℕ → X.Ω) (κ : X.Au → ℤ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ (∀ m, r m ^ p ^ m = u) ∧
    ∀ s ∈ A.J, l (A.π s) = zC p (κ s) ∧ ∀ m, s (r m) = X.c (rootOfUnityPadicPow X m (κ s)) * r m := by
  obtain ⟨tr, fx, un⟩ := h
  obtain ⟨r, κ, rt, km, co, k0, te⟩ := exists_kummer_cocycle (u := u) fun e => tr (e ▸ isAlgebraic_zero)
  have geo : ∀ g ∈ A.J, ∀ a, g (X.c a) = X.c a := fun g m a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 m) _ ⟨a, rfl⟩
  have x1 : ∀ g ∈ A.J, X.χ g = 1 := fun g m => (congrArg padicCyclotomicChar (res_eq_one_iff_fixes_Cs.2 (A.mp.rc.2.2.1 m))).trans (map_one _)
  have c1 : ∀ g ∈ A.LayerAutomorphismSet ⊤, ∀ t : X.Au, t u = u → κ (g * t) = κ g + κ t := fun g m t h => by simpa [x1 g m.1] using co g t (fx g m) h
  obtain ⟨l, z, hl⟩ := exists_zc_descend_of_kills_inertia A tg ⊤ (T := fun s => zC p (κ s)) (fun a x b y => by rw [c1 a x b (fx b y), map_add]) te fun V v n s m e => by
    rw [k0 s fun j => inertia_fixes_root_of_unit₃ ev_holds₂ hp v (geo s m.1) e (prime_pow_ne_zero₂ j) (by rw [rt]; exact (un V v).resolve_left n) (by rw [rt]; exact fx s m), map_zero]
  exact ⟨l, r, κ, z, rt, fun s m => ⟨hl s ⟨m, trivial⟩, km s (fx s ⟨m, trivial⟩)⟩⟩
variable {M M' : IntermediateField (Qb p) X.Ω} {C C'} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q} (hp : p ≠ 2) (G : IsProPCurveGroup p C k) (G' : IsProPCurveGroup p C' k') (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k')
  {f f' : M' →ₐ[Qb p] M} {θ θ' : X.Ω ≃ₐ[Qb p] X.Ω} {ψ ψ' : P →* Q} (e : ∀ z : M', θ z = f z) (e' : ∀ z : M', θ' z = f' z)
  (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v') (r' : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ' x) = θ' (v'.1 x)) → ψ' (k v) = k' v')
  (H : ∀ l : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ x, l (ψ x) = l (ψ' x))
include hp G G' J i e e' r r' H
theorem exists_const_mul_eq_of_unit {u : X.Ω} (h : A.IsUnitFunction ⊤ u) : ∃ c, θ u = X.c c * θ' u := by
  have := G.1.2.2.2.1
  obtain ⟨l, ρ, κ, z, rt, hl⟩ := exists_class_of_unit hp ⟨M', C', k', G', J, i⟩ h
  have u0 : θ' u ≠ 0 := (_root_.map_ne_zero θ').2 fun e => h.1 (e ▸ isAlgebraic_zero)
  have key : ∀ {f : M' →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω} {ψ : P →* Q}, (∀ z : M', θ z = f z) → (∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v') →
      ∀ v : ProPGrothendieck.Ge M, ∃ a, l (ψ (k v)) = zC p a ∧ ∀ m, v.1 (θ (ρ m)) = X.c (rootOfUnityPadicPow X m a) * θ (ρ m) := fun {f θ ψ} e r v => by
    obtain ⟨Γ, -, g⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (M' := M') (θ.restrictScalars ℚ_[p]) fun x m => (show θ x = _ from e ⟨x, m⟩) ▸ (f _).2
    obtain ⟨a, b⟩ := mem_J_and_proj_eq J i (Γ v)
    refine ⟨_, by rw [r v _ (g v), ← b, (hl _ a).1], fun m => (g v _).trans ((congrArg θ ((hl _ a).2 m)).trans ?_)⟩
    rw [map_mul, c_eq_algebraMap₂, θ.commutes]
  have my : ∀ m, θ (ρ m) / θ' (ρ m) ∈ M := fun m => th_fix fun v => by
    obtain ⟨a, a1, a2⟩ := key e r v
    obtain ⟨b, b1, b2⟩ := key e' r' v
    obtain rfl : a = b := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective (a1.symm.trans ((H l z _).trans b1))
    rw [map_div₀, a2, b2, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (rootOfUnityPadicPow_ne m a))]
  have r0 : ρ 0 = u := by simpa using rt 0
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_curve G.1
  obtain ⟨c, hc⟩ := const_of_regular (k := Qb p) (f := (⟨_, my 0⟩ : M)) fun V => (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (p ^ (ord V (⟨_, my 0⟩ : M)).natAbs : ℕ)) ⟨ord V (⟨_, my (ord V (⟨_, my 0⟩ : M)).natAbs⟩ : M), by
    generalize (ord V (⟨_, my 0⟩ : M)).natAbs = m
    rw [← ord_pow]
    congr 1
    exact Subtype.ext (by simp [div_pow, ← map_pow, rt, r0])⟩ (by simpa using Nat.lt_pow_self (Fact.out : p.Prime).one_lt)).ge
  exact ⟨c, (div_eq_iff u0).1 (r0 ▸ congrArg Subtype.val hc)⟩
theorem curve_map_unique_of_action_on_homs {t : X.Ω} (ht : Transcendental (Qb p) t) (hM : M' = (Qb p)⟮t⟯) {n : ℕ} (n3 : 3 ≤ n) {V : Fin (n + 1) → X.ValuationRings} (cs : ∀ j, A.IsCuspPlace (V j))
    (ne : ∀ j j', (∃ g ∈ A.J, g • V j = V j') → j = j') : f = f' := by
  have tM : t ∈ M' := hM ▸ mem_adjoin_simple_self _ t
  have fx : ∀ s : X.Au, s t = t → (∀ a, s (X.c a) = X.c a) → s ∈ A.J := fun s a b => J ▸ mem_Fx_iff_forall_apply_eq.2 fun z m => by
    rw [hM] at m
    induction m using adjoin_induction with
    | mem z m => exact m ▸ a
    | algebraMap z => exact b z
    | add _ _ _ _ u v => rw [map_add, u, v]
    | inv _ _ u => rw [map_inv₀, u]
    | mul _ _ _ _ u v => rw [map_mul, u, v]
  have cj : ∀ U W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] U → IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ U → t ∈ W → X.ev U t = X.ev W t → ∃ g ∈ A.J, g • U = W := fun U W a b c d o =>
    let ⟨s, x, y⟩ := exists_smul_eq_of_mem_PP_singleton ht ⟨a, c, o⟩ ⟨b, d, rfl⟩; ⟨s, fx s (mem_Fx_insert_Cs_iff.1 x).1 (mem_Fx_insert_Cs_iff.1 x).2, y⟩
  obtain ⟨j₀, h₀⟩ : ∃ j₀, ∀ j ≠ j₀, t ∈ V j := by
    by_cases! h : ∀ j, t ∈ V j
    · exact ⟨0, fun j _ => h j⟩
    obtain ⟨j₀, h⟩ := h
    refine ⟨j₀, fun j o => by_contra fun h' => o (ne _ _ ?_)⟩
    obtain ⟨s, x, y⟩ := exists_smul_eq_of_mem_PP_singleton (z := 0) (fun a => ht (IsAlgebraic.inv_iff.1 a)) ⟨(cs j).1, inv_mem_and_ev_inv_eq_zero_of_notMem (cs j).1 h'⟩ ⟨(cs j₀).1, inv_mem_and_ev_inv_eq_zero_of_notMem (cs j₀).1 h⟩
    exact ⟨s, fx s (inv_injective (by rw [← map_inv₀, (mem_Fx_insert_Cs_iff.1 x).1])) (mem_Fx_insert_Cs_iff.1 x).2, y⟩
  let j : Fin 3 → Fin (n + 1) := j₀.succAbove ∘ Fin.castLE n3
  have tj : ∀ a, t ∈ V (j a) := fun a => h₀ _ (j₀.succAbove_ne _)
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → Qb p, ∀ a, w a = X.ev (V (j a)) t := ⟨_, fun _ => rfl⟩
  have wi : ∀ a b, a ≠ b → X.c (w a) - X.c (w b) ≠ 0 := fun a b o z => o ((Fin.succAbove_right_injective.comp (Fin.castLE_injective n3))
    (ne _ _ (cj _ _ (cs _).1 (cs _).1 (tj a) (tj b) (by rw [← hw, ← hw]; exact X.c.injective (sub_eq_zero.1 z)))))
  have nz : ∀ {s}, Transcendental (Qb p) s → ∀ a b, X.c a * s = X.c b → a = 0 := fun {s} h a b o => by_contra fun n =>
    h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨b / a, by rw [map_div₀, div_eq_iff ((_root_.map_ne_zero _).2 n), ← o, mul_comm]⟩)
  have n1 : ∀ {s}, Transcendental (Qb p) s → ∀ a, s - X.c a ≠ 0 := fun h a o => one_ne_zero (nz h 1 a (by rw [map_one, one_mul, sub_eq_zero.1 o]))
  have un : ∀ a, a ≠ 2 → A.IsUnitFunction ⊤ ((t - X.c (w a)) / (t - X.c (w 2))) := fun a o => by
    refine ⟨fun h => ?_, fun s m => mem_Fx_iff_forall_apply_eq.1 (J ▸ m.1) _ (div_mem (sub_mem tM (M'.algebraMap_mem _)) (sub_mem tM (M'.algebraMap_mem _))), fun W v => or_iff_not_imp_left.2 fun n => ?_⟩
    · obtain ⟨c, h⟩ := isAlgebraic_Qb_iff_mem_Cs.1 h
      rw [eq_div_iff (n1 ht _)] at h
      obtain rfl := sub_eq_zero.1 (nz ht (c - 1) (c * w 2 - w a) (by rw [map_sub, map_sub, map_mul, map_one]; linear_combination h))
      exact wi a 2 o (by rw [map_one] at h; linear_combination h)
    have q : ∀ b, W.valuation (t - X.c (w b)) = max 1 (W.valuation t) := fun b => by
      by_cases m : t ∈ W
      · rw [max_eq_left ((W.valuation_le_one_iff _).2 m)]
        refine ((W.valuation_le_one_iff _).2 (sub_mem m (c_mem_valuationSubring v _))).eq_of_not_lt fun l => n ?_
        obtain ⟨g, x, rfl⟩ := cj _ W (cs _).1 v (tj b) m ((hw b).symm.trans (ev_eq_of_valuation_sub_c_lt_one v l).symm)
        exact mk_cs (cs _) x
      · have := not_le.1 (mt (W.valuation_le_one_iff _).1 m)
        rw [max_eq_right this.le, W.valuation.map_sub_eq_of_lt_left (((W.valuation_le_one_iff _).2 (c_mem_valuationSubring v _)).trans_lt this)]
    rw [map_div₀, q, q, div_self (lt_max_of_lt_left zero_lt_one).ne']
  obtain ⟨c, a⟩ := exists_const_mul_eq_of_unit hp G G' J i e e' r r' H (un 0 (by simp))
  obtain ⟨d, b⟩ := exists_const_mul_eq_of_unit hp G G' J i e e' r r' H (un 1 (by simp))
  have tr : ∀ σ : X.Ω ≃ₐ[Qb p] X.Ω, Transcendental (Qb p) (σ t) := fun σ o => ht ((isAlgebraic_algHom_iff σ.toAlgHom σ.injective).1 o)
  have cm : ∀ (σ : X.Ω ≃ₐ[Qb p] X.Ω) a, σ (X.c a) = X.c a := fun σ => σ.commutes
  simp only [map_div₀, map_sub, cm] at a b
  have s0 := n1 (tr θ) (w 2)
  have s1 := n1 (tr θ') (w 2)
  rw [← mul_div_assoc, div_eq_div_iff s0 s1] at a b
  have k0 : X.c (c * (w 2 - w 1) - d * (w 2 - w 0) - (w 0 - w 1)) * θ' t = X.c (c * (w 2 - w 1) * w 0 - d * (w 2 - w 0) * w 1 - (w 0 - w 1) * w 2) := mul_right_cancel₀ s0 (by
    simp only [map_sub, map_mul]
    linear_combination (X.c (w 2) - X.c (w 0)) * b - (X.c (w 2) - X.c (w 1)) * a)
  have k1 := congrArg X.c (nz (tr θ') _ _ k0)
  rw [k1, map_zero, zero_mul] at k0
  simp only [map_sub, map_mul, map_zero] at k0 k1
  have c1 : X.c c = 1 := mul_left_cancel₀ (mul_ne_zero (wi 2 1 (by simp)) (wi 0 1 (by simp))) (by linear_combination -k0 - X.c (w 1) * k1)
  have tt : θ t = θ' t := mul_left_cancel₀ (wi 0 2 (by simp)) (by rw [c1] at a; linear_combination a)
  exact algHom_ext_of_eq_adjoin _ hM fun x m => Subtype.ext ((e _).symm.trans (.trans (m ▸ tt) (e' _)))
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem puncturedLineMapsGeometric_of (z3 : ProPGrothendieck.HyperbolicCurves.Z3) (z5 : ProPGrothendieck.HyperbolicCurves.Z5) (z6 : ProPGrothendieck.HyperbolicCurves.Z6) : ProPGrothendieck.HyperbolicCurves.PuncturedLineMapsGeometric := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' C C' h h' φ R hp G G' ⟨t, hM⟩ ⟨l, li, d⟩ mu cφ ij o hR I
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t₀, B₀, π₀, m₀, i₀⟩ := existsUnramifiedContinuousMap_holds p X hp M C P h G
  obtain ⟨_, _, t₁, B₁, π₁, m₁, i⟩ := existsUnramifiedContinuousMap_holds p X hp M' C' Q h' G'
  let A₀ : Cu X P := ⟨t₀, B₀, _, π₀, m₀⟩
  let A : Cu X Q := ⟨t₁, B₁, _, π₁, m₁⟩
  have tg₀ : A₀.IsProPGroupOfCurve₂ := ⟨M, C, h, G, rfl, i₀⟩
  have tg : A.IsProPGroupOfCurve₂ := ⟨M', C', h', G', rfl, i⟩
  have ht : Transcendental (Qb p) t := fun a => by
    have : Algebra.IsAlgebraic (Qb p) M' := by rw [hM]; exact isAlgebraic_adjoin_simple a.isIntegral
    exact zero_ne_one ((trdeg_eq_zero (R := Qb p) (A := M')).symm.trans G'.1.2.1)
  have g0 : IsFunctionFieldOfGenus (Qb p) M' 0 := hM ▸ ((genusBasicProperties_holds _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl
  have v1 : ∀ {n} {e : Fin n → MetabelianPolynomialFunctions (Qb p) Q}, LinearIndependent (Qb p) e → LinearIndependent (Qb p) fun i => (e i).1 := fun li =>
    li.map' (MetabelianPolynomialFunctions (Qb p) Q).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have v2 : ∀ {n} {e : Fin n → MetabelianPolynomialFunctions (Qb p) Q}, (∀ i, Ad' (e i)) → LinearIndependent (Qb p) e → LinearIndependent (Qb p) fun i x => φ x (e i) := fun d li =>
    Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (ij _ (fun x y => by simp [d _ x y, mul_add, Finset.sum_add_distrib]) fun x => by simpa using congrFun e x)
  obtain ⟨g, n, a, b, y, mc⟩ := exists_mc_of_normal_of_cusp (A := A) (O := ⊤) hp G' rfl i isOpen_univ (exists_cusp_of_nu_ne G' rfl i fun e => by
    have q : IsProPCurveGroup p ∅ h' := ⟨⟨G'.1.1, G'.1.2.1, G'.1.2.2.1, G'.1.2.2.2.1, Set.finite_empty⟩, G'.2.1, G'.2.2.1, G'.2.2.2.trans e⟩
    obtain ⟨g, a, b, c, s⟩ := exists_surface_generators_index_prime_pow (X := X) q _ (v1 li) (fun i => Po_continuous _) d
    have : g = 0 := genus_unique₂ g0 (gn_of_gq (X := X) (Y := { Q := Q, g := g, a := a, b := b, odd := hp, pro := c, sf := s }) q)
    have := s.1
    omega)
  obtain rfl : g = 0 := by
    obtain ⟨L, e, q⟩ := mc.2.1
    obtain rfl : L = M' := SetLike.coe_injective (e.trans (Set.ext fun z => ⟨fun m => th_fix (X' := X) fun u => m (restrictScalarsAut₂ u) ⟨(mem_J_and_proj_eq (A := A) rfl i u).1, trivial⟩, fun m s o => mem_Fx_iff_forall_apply_eq.1 o.1 z m⟩))
    exact genus_unique₂ g0 q
  have fr := mc.1.1
  have n6 := card_le_of_linearIndependent_homs fr _ (v1 li) (fun i => Po_continuous _) d
  have bz : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0 := fun l z e => funext fun u => cocycle_ext_on_generators₂ fr z (d1_zero ⊤) (Fin.addCases (fun j => j.elim0) fun j => by
    rw [Fin.append_right]
    exact congrFun (((is_of j_P weightsZeroAndOne_holds p X hp Q A ⊤ 0 n a b y tg inferInstance mc).2 l z).1 e).1 _) u trivial
  obtain ⟨g₀, n₀, a₀, b₀, y₀, ⟨f₀, -⟩, -⟩ := exists_mc_of_normal_of_cusp (A := A₀) (O := ⊤) hp G rfl i₀ isOpen_univ (exists_cusp_of_nu_ne G rfl i₀ fun e => by
    obtain ⟨g, a, b, c, s⟩ := exists_surface_generators_index_prime_pow (X := X) ⟨⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩, G.2.1, G.2.2.1, G.2.2.2.trans e⟩ _ (v2 d li) (fun i => cφ _) fun i x y => additive_apply_isUnipotentPointProduct (mu x y) (d i)
    exact not_closed_surface_group fr (Y := { Q := P, g := g, a := a, b := b, odd := hp, pro := c, sf := s }) mu o)
  have n3 : 3 ≤ n := by omega
  generalize Fin.append (Fin.append a b) (y ∘ Fin.succ) = x at fr
  generalize Fin.append (Fin.append a₀ b₀) (y₀ ∘ Fin.succ) = x₀ at f₀
  generalize 0 + 0 + n = N at x fr n6
  generalize g₀ + g₀ + n₀ = N₀ at x₀ f₀
  obtain ⟨e, e1, e2, e3⟩ := exists_dual_basis_homs fr
  obtain rfl : N₀ = N := by
    obtain ⟨c, c1, c2, -⟩ := exists_dual_basis_homs f₀
    choose w w1 w2 using fun j => o _ (Po_continuous (c j)) (c1 j)
    refine le_antisymm (card_le_of_linearIndependent_homs fr _ (v1 (e := w) (Fintype.linearIndependent_iff.2 fun s q j => ?_)) (fun _ => Po_continuous _) w1)
      (card_le_of_linearIndependent_homs f₀ _ (v2 e1 (Fintype.linearIndependent_iff.2 fun s q j => ?_)) (fun _ => cφ _) fun i x y => additive_apply_isUnipotentPointProduct (mu x y) (e1 i))
    · simpa [w2, c2] using congrArg (φ (x₀ j)) q
    · simpa [e2] using congrArg (·.1 (x j)) q
  obtain ⟨r, rfl⟩ : ∃ r, N₀ = r + 1 := ⟨N₀ - 1, by omega⟩
  have q := uq_inducedFunctionMap fr mu cφ (A₀ := A₀) (A := A) rfl i₀ rfl i I f₀ ij
  have K : ∀ {T}, A0' T → T p X Q A r x := fun H => H p X hp Q A ⊤ r x (by omega) fr rfl tg (by omega) bz
  obtain ⟨ψ, A₁, θ, cm, im, z⟩ := K z5 P A₀ x₀ _ tg₀ f₀ q (K z3 P A₀ x₀ _ tg₀ f₀ q (ub2_inducedFunctionMap fr mu cφ rfl i₀ rfl i I) (K z6))
  obtain ⟨f, c, s⟩ := (th_geo (k' := h') i₀ ψ θ).1 fun σ m => by
    obtain ⟨σ', m', c, d⟩ := im σ (cm.2.2.1.ge m)
    obtain ⟨v, c', d'⟩ := i σ' m'
    exact ⟨v, fun y => (c y).trans (congrArg θ (c' y)), d'.trans (d.trans (congrFun cm.2.2.2 σ))⟩
  have w : ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x) := fun l a y => (algebraMap (Qb p) ℂ_[p]).injective ((congrFun (inducedFunctionMap_coe φ l) y).symm.trans (congrFun (z _ (Zc_of_continuous_additive (Po_continuous l) a)) y))
  obtain ⟨V, _, cs, un⟩ := mc.2.2
  refine (hR _).2 ⟨f, ⟨θ, ψ, c, s, w⟩, fun f' ⟨θ', ψ', c', s', w'⟩ => curve_map_unique_of_action_on_homs (A := A) hp G G' rfl i c' c s' s (fun l z y => ?_) ht hM n3 (fun j => (cs j).1) fun j j' ⟨g, g1, g2⟩ =>
    (un _ (cs j').1).unique ⟨g, ⟨g1, trivial⟩, g2⟩ ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩⟩
  rw [e3 l z, e3 l z (ψ y)]
  simp only [← w _ (e1 _), ← w' _ (e1 _)]
end ProPGrothendieck.HyperbolicCurves
