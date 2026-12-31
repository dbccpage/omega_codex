import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.DeterminedByHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.ConstantDescent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {A : Cu X Q}
variable {M M' : IntermediateField (Qb p) X.Ω} {C C'} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q} (hp : p ≠ 2) (G : Cv M C ∧ True) (G' : IsProPCurveGroup p C' k') (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k')
  {f f' : M' →ₐ[Qb p] M} {θ θ' : X.Ω ≃ₐ[Qb p] X.Ω} {ψ ψ' : P →* Q} (e : ∀ z : M', θ z = f z) (e' : ∀ z : M', θ' z = f' z)
  (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v') (r' : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ' x) = θ' (v'.1 x)) → ψ' (k v) = k' v')
  (H : ∀ l : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ x, l (ψ x) = l (ψ' x))
include hp G G' J i e e' r r' H
theorem exists_const_mul_eq_on_units {u : X.Ω} (h : A.IsUnitFunction ⊤ u) : ∃ c, θ u = X.c c * θ' u := by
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
theorem curve_map_eq_of_action_on_homs {t : X.Ω} (ht : Transcendental (Qb p) t) (hM : M' = (Qb p)⟮t⟯) {n : ℕ} (n3 : 3 ≤ n) {V : Fin (n + 1) → X.ValuationRings} (cs : ∀ j, A.IsCuspPlace (V j))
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
  obtain ⟨c, a⟩ := exists_const_mul_eq_on_units hp G G' J i e e' r r' H (un 0 (by simp))
  obtain ⟨d, b⟩ := exists_const_mul_eq_on_units hp G G' J i e e' r r' H (un 1 (by simp))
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
theorem punctured_line_maps_eq_of_agree_on_homs {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {M M' : IntermediateField (Qb p) X.Ω} {C C'} {h' : ProPGrothendieck.Ge M' →* Q} (hp : p ≠ 2)
    (cv : Cv M C) (G' : IsProPCurveGroup p C' h') {t} (hM : M' = (Qb p)⟮t⟯) {l : Fin 6 → MetabelianPolynomialFunctions (Qb p) Q} (li : LinearIndependent (Qb p) l) (d : ∀ i, Ad' (l i)) {F : ProPGrothendieck.Ge M → MetabelianPolynomialFunctions (Qb p) Q → Qb p} {θ η : X.Ω ≃ₐ[Qb p] X.Ω}
    (aθ : UdG (fun u y => ∀ l, Ad' l → F u l = l.1 y) id h' θ) (a' : UdG (fun u y => ∀ l, Ad' l → F u l = l.1 y) id h' η) : ∀ z ∈ M', η z = θ z := by
  have := cv.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨_, _, t₁, B₁, π₁, m₁, i⟩ := existsUnramifiedContinuousMap_holds p X hp M' C' Q h' G'
  let A : Cu X Q := ⟨t₁, B₁, _, π₁, m₁⟩
  have ht : Transcendental (Qb p) t := fun a => by
    have : Algebra.IsAlgebraic (Qb p) M' := by rw [hM]; exact isAlgebraic_adjoin_simple a.isIntegral
    exact zero_ne_one ((trdeg_eq_zero (R := Qb p) (A := M')).symm.trans G'.1.2.1)
  have g0 : IsFunctionFieldOfGenus (Qb p) M' 0 := hM ▸ ((genusBasicProperties_holds _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl
  have v1 : ∀ {n} {e : Fin n → MetabelianPolynomialFunctions (Qb p) Q}, LinearIndependent (Qb p) e → LinearIndependent (Qb p) fun i => (e i).1 := fun li =>
    li.map' (MetabelianPolynomialFunctions (Qb p) Q).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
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
  obtain ⟨e, e1, -, e3⟩ := exists_dual_basis_homs fr
  obtain ⟨Γ, -, g1⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (M' := M') (θ.restrictScalars ℚ_[p]) aθ.1
  obtain ⟨Δ, -, g2⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (M' := M') (η.restrictScalars ℚ_[p]) a'.1
  have k : ∀ {θ : X.Ω ≃ₐ[Qb p] X.Ω} {Γ : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge M'}, (∀ u x, u.1 (θ x) = θ ((Γ u).1 x)) → ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → h'.comp Γ (MonoidHom.id _ v) = h' v' :=
    fun {θ Γ} g v v' o => congrArg h' (Subtype.ext (AlgEquiv.ext fun x => θ.injective ((g v x).symm.trans (o x))))
  obtain ⟨V, _, cs, un⟩ := mc.2.2
  intro z m
  exact congrArg Subtype.val (DFunLike.congr_fun (curve_map_eq_of_action_on_homs (A := A) hp ⟨cv, trivial⟩ G' rfl i
    (f := (η.toAlgHom.comp (IntermediateField.val _)).codRestrict (IntermediateField.toSubalgebra _) fun y => a'.1 y.1 y.2)
    (f' := (θ.toAlgHom.comp (IntermediateField.val _)).codRestrict (IntermediateField.toSubalgebra _) fun y => aθ.1 y.1 y.2) (fun _ => rfl) (fun _ => rfl) (k g2) (k g1)
    (fun w s x => by
      rw [e3 w s, e3 w s (h'.comp Γ x)]
      exact Finset.sum_congr rfl fun j _ => congrArg (fun c : Qb p => (c : ℂ_[p]) * _) ((a'.2 x _ (g2 x) _ (e1 j)).symm.trans (aθ.2 x _ (g1 x) _ (e1 j)))) ht hM (by omega) (fun j => (cs j).1)
    fun j j' ⟨g, g1, g2⟩ => (un _ (cs j').1).unique ⟨g, ⟨g1, trivial⟩, g2⟩ ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩) ⟨z, m⟩)
end ProPGrothendieck.HyperbolicCurves
