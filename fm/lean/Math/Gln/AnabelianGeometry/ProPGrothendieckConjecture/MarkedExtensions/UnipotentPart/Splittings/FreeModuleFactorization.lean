import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.CoboundaryWedge
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.CharacterToOrigin

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [Field K] {g : ℕ}
def mulFactorsThroughFree (a : R →+* K) (x : Fin g ⊕ Fin g → R) (f : R) : Prop := ∃ c e : Fin (g + g) → _ → K, (∀ s, mu (a ∘ x) (c s) = 0 ∧ ∀ i k, c s i * a (x k) - c s k * a (x i) ∈ a.range ∧
  e s i * a (x k) - e s k * a (x i) ∈ a.range) ∧ ∀ v, mu (a ∘ x) v = 0 → ∃ t : K, ∑ s, mu (e s) v • c s = a f • v + t • (a ∘ x)
omit [TopologicalSpace R] in
theorem mulFactorsThroughFree_map {a : R →+* K} {x : Fin g ⊕ Fin g → R} {f : R} (T : R →+* R) (Γ : K ≃+* K) (h : ∀ r, Γ (a r) = a (T r)) (n : mulFactorsThroughFree a x f) : mulFactorsThroughFree a (T ∘ x) (T f) := by
  obtain ⟨c, e, p, q⟩ := n
  have k : a ∘ T ∘ x = Γ.toRingHom ∘ a ∘ x := funext fun _ => (h _).symm
  have r : ∀ (c : _ → K) i k, c i * a (x k) - c k * a (x i) ∈ a.range → Γ (c i) * a (T (x k)) - Γ (c k) * a (T (x i)) ∈ a.range := fun c i k ⟨r, m⟩ =>
    ⟨T r, by simp only [← h, m, map_sub, map_mul]⟩
  refine ⟨fun s => Γ.toRingHom ∘ c s, fun s => Γ.toRingHom ∘ e s, fun s => ⟨by rw [k, mu_comp_ringHom, (p s).1, map_zero], fun i k => ⟨r _ _ _ ((p s).2 i k).1, r _ _ _ ((p s).2 i k).2⟩⟩, fun v m => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ w, v = Γ.toRingHom ∘ w := ⟨Γ.symm ∘ v, by funext; simp⟩
  rw [k, mu_comp_ringHom] at m
  obtain ⟨t, q⟩ := q v (by simpa using m)
  refine ⟨Γ t, funext fun i => ?_⟩
  simp only [mu_comp_ringHom]
  simpa [h] using congrArg Γ (congrFun q i)
variable {z : Fin g ⊕ Fin g → O} {θ θ' : O →* R} [IsDomain R] [Algebra R K] [IsFractionRing R K]
theorem mulFactorsThroughFree_sub_one_sq_mul {ρ : M → End K (O → K)} (a : R →+* K) (ha : a = algebraMap R K) (S' : CoboundarySpan θ' a ≤ CocycleSpan θ' a) (v : cocyclesDeterminedByValues z θ) (v' : cocyclesDeterminedByValues z θ') {s t : End K (O → K)} {f : R}
    (e : isEquivariantSubquotientMap ρ (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) s) (e' : isEquivariantSubquotientMap ρ (CocycleSpan θ' a) (CoboundarySpan θ' a) (CocycleSpan θ a) (CoboundarySpan θ a) t) (i : isIntegralCocycleMap θ θ' a s) (i' : isIntegralCocycleMap θ' θ a t)
    (h : ∀ b ∈ CocycleSpan θ a, t (s b) - a f • b ∈ CoboundarySpan θ a) (k) : mulFactorsThroughFree a (θ ∘ z - 1) ((θ' (z k) - 1) ^ 2 * f) := by
  obtain ⟨ι, p, q, -⟩ := exists_integral_cocycle_with_values (K := K) v
  obtain ⟨ι', p', -⟩ := exists_integral_cocycle_with_values (K := K) v'
  rw [← ha] at p q p'
  choose b hb bz using fun i => (v'.1 (koszulVector _ i k)).1 (by rw [mu_koszulVector]; ring)
  have bm : ∀ i, a ∘ b i ∈ CocycleSpan θ' a := fun i => subset_span ⟨_, hb i, rfl⟩
  let Wm : (_ → K) →ₗ[K] _ → K := .pi fun l => coboundaryWedge θ' a (z l) (z k) ∘ₗ s ∘ₗ ι
  have me : ∀ i w, mu (fun l => dualBasisCoordinates (Wm (alternatingDualBasis l)) i) w = dualBasisCoordinates (Wm w) i := fun i w => by
    conv_rhs => rw [← sum_dualBasisCoordinates_smul_alternatingDualBasis w, map_sum]
    rw [mu_eq_sum_dualBasisCoordinates]
    generalize dualBasisCoordinates w = r
    cases i <;> simp [dualBasisCoordinates, -Fintype.sum_sum_type]
  refine ⟨fun j => t (a ∘ b (finSumFinEquiv.symm j)) ∘ z, fun j l => dualBasisCoordinates (Wm (alternatingDualBasis l)) (finSumFinEquiv.symm j), fun j => ⟨(p _ (e'.1 _ (bm _)).1).2, fun l m => ⟨?_, ?_⟩⟩, fun w m => ?_⟩
  · simpa [coboundaryWedge] using i' _ (hb _) (z l) (z m)
  · obtain ⟨y, c, d⟩ := (v.1 (koszulVector _ l m)).1 (by rw [mu_koszulVector]; ring)
    have r : ∀ l, Wm ((a ∘ y) ∘ z) l ∈ a.range := fun l => by
      show coboundaryWedge θ' a _ _ (s (ι _)) ∈ _
      rw [(p _ (subset_span ⟨y, c, rfl⟩)).1]; exact i y c _ _
    have := me (finSumFinEquiv.symm j) ((a ∘ y) ∘ z)
    conv_lhs at this => rw [Function.comp_assoc, d, comp_koszulVector, mu_koszulVector]
    refine (congrArg (· ∈ a.range) this).mpr ?_
    cases finSumFinEquiv.symm j
    exacts [r _, neg_mem (r _)]
  · obtain ⟨y, c, rfl⟩ := q w m
    have β := mem_span_singleton_self (R := K) fun x => a (θ' x) - 1
    have c' := sub_mem (smul_mem _ (a (θ' (z k)) - 1) (e.1 _ c).1) (smul_mem _ (s y (z k)) (S' β))
    have d : Wm (y ∘ z) = ((a (θ' (z k)) - 1) • s y - s y (z k) • fun x => a (θ' x) - 1) ∘ z := funext fun l => by simp [Wm, (p _ c).1, coboundaryWedge]; ring
    have := congrArg (t ∘ₗ ι') (sum_dualBasisCoordinates_smul_koszulVector _ _ (p' _ c').2 k)
    simp only [← comp_koszulVector, ← bz, ← Function.comp_assoc, map_sum, map_smul, LinearMap.comp_apply, (p' _ (bm _)).1, (p' _ c').1, map_sub] at this
    obtain ⟨t₁, h₁⟩ := mem_span_singleton.1 (h y c)
    obtain ⟨t₂, h₂⟩ := mem_span_singleton.1 (e'.2 _ β)
    rw [← d, ← h₂, ← sub_add_cancel (t (s y)) (a f • y), ← h₁] at this
    refine ⟨(a (θ' (z k)) - 1) * ((a (θ' (z k)) - 1) * t₁ - s y (z k) * t₂), funext fun l => ?_⟩
    simp only [me]
    rw [finSumFinEquiv.symm.sum_comp fun j => dualBasisCoordinates (Wm (y ∘ z)) j • t (a ∘ b j) ∘ z]
    have := congrFun this (z l)
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply] at this ⊢
    rw [this]; simp; ring
theorem dvd_map_self_of_character_symmetry [UniqueFactorizationMonoid R] {κ : M → O → O} (a : R →+* K) (ha : a = algebraMap R K) (S : actionSpansSubquotientEnd (n3p κ) (CocycleSpan θ a) (CoboundarySpan θ a)) (S' : actionSpansSubquotientEnd (n3p κ) (CocycleSpan θ' a) (CoboundarySpan θ' a))
    (v : cocyclesDeterminedByValues z θ) (v' : cocyclesDeterminedByValues z θ') (n : ∃ x, θ x ≠ 1) (n' : ∃ x, θ' x ≠ 1) (h : ¬ HasNoEquivariantMap θ a θ' κ) : ∃ f ≠ 0, (∀ k, mulFactorsThroughFree a (θ ∘ z - 1) ((θ' (z k) - 1) ^ 2 * f)) ∧
      ∀ (γ : R ≃+* R) (k : O ≃* O), Continuous γ → Continuous γ.symm → Continuous k → Continuous k.symm → (∀ x, γ (θ x) = θ (k x) ∧ γ (θ' x) = θ' (k x)) →
        (∀ u, ∃ v, κ u ∘ k = k ∘ κ v) → f ∣ γ f := by
  simp only [HasNoEquivariantMap, not_forall] at h
  obtain ⟨s, e, e', b, m, q⟩ := h
  obtain ⟨t, et, nt, it, ht⟩ := exists_generator_isIntegralCocycleMap a ha S' S v' v n (exists_isEquivariantSubquotientMap_symm S S' (s := s) ⟨e, e'⟩ ⟨b, m, q⟩)
  obtain ⟨s, es, ns, is, hs⟩ := exists_generator_isIntegralCocycleMap a ha S S' v v' n' ⟨s, ⟨e, e'⟩, b, m, q⟩
  replace q : b ∉ CoboundarySpan θ a := fun k => q (e' b k)
  obtain ⟨φ, h⟩ := exists_sub_smul_mem_of_isEquivariantSubquotientMap S S (s := 1) ⟨fun b m => ⟨m, fun _ => by simp⟩, fun _ => id⟩ ⟨b, m, q⟩ (isEquivariantSubquotientMap_mul es et)
  replace h : ∀ b ∈ CocycleSpan θ a, t (s b) - φ • b ∈ CoboundarySpan θ a := h
  have nφ : φ ≠ 0 := fun k => q (mem_of_map_mem_of_isEquivariantSubquotientMap S S' es ns m (mem_of_map_mem_of_isEquivariantSubquotientMap S' S et nt (es.1 b m).1 (by simpa [k] using h b m)))
  have e : φ * a (IsFractionRing.den R φ) = a (IsFractionRing.num R φ) := by
    conv_lhs => enter [1]; rw [← IsFractionRing.mk'_num_den R φ]
    exact ha ▸ IsLocalization.mk'_spec _ _ _
  refine ⟨IsFractionRing.num R φ, fun k => nφ (IsFractionRing.eq_zero_of_num_eq_zero k), mulFactorsThroughFree_sub_one_sq_mul a ha S'.1 v v' es (isEquivariantSubquotientMap_smul et (a (IsFractionRing.den R φ))) is (fun y c g l => ?_) fun y c => ?_,
    fun γ k c₁ c₂ c₃ c₄ d j => ?_⟩
  · rw [LinearMap.smul_apply, map_smul]; exact mul_mem ⟨_, rfl⟩ (it y c g l)
  · rw [← e, mul_comm, mul_smul, LinearMap.smul_apply, ← smul_sub]; exact smul_mem _ _ (h y c)
  let Γ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv γ
  have u : ∀ r, Γ (a r) = a (γ r) := ha ▸ IsFractionRing.ringEquivOfRingEquiv_algebraMap γ
  have D : ∀ θ : O →* R, (∀ x, γ (θ x) = θ (k x)) → isCharacterSymmetry θ a γ Γ k.symm ∧ isCharacterSymmetry θ a γ.symm Γ.symm k := fun θ d =>
    ⟨⟨c₁, c₄, u, fun x => by simp [d]⟩, c₂, c₃, fun r => Γ.injective (by simp [u]), fun x => by simp [← d]⟩
  have j' : ∀ u, ∃ v, κ u ∘ k = k ∘ κ v ∧ κ v ∘ k.symm = k.symm ∘ κ u := fun u => (j u).imp fun v j => ⟨j, funext fun x => k.injective (by simpa using (congrFun j (k.symm x)).symm)⟩
  have d₁ := D θ fun x => (d x).1
  have d₂ := D θ' fun x => (d x).2
  obtain ⟨s', es', is', fs⟩ := exists_conjugate_isIntegralCocycleMap d₂.1 d₁.2 Γ.apply_symm_apply j' es is
  obtain ⟨t', et', it', ft⟩ := exists_conjugate_isIntegralCocycleMap d₁.1 d₂.2 Γ.apply_symm_apply j' et it
  obtain ⟨x, hx⟩ := hs s' es' is'
  obtain ⟨y, hy⟩ := ht t' et' it'
  have h₁ : t' (s' b) - Γ φ • b ∈ CoboundarySpan θ a := by
    convert comp_mem_coboundarySpan_of_isCharacterSymmetry d₁.1 _ (h _ (comp_mem_cocycleSpan_of_isCharacterSymmetry d₁.2 b m)) using 1
    funext x
    simp [ft, fs, Function.comp_def]
  have h₂ : (Γ φ - a y * a x * φ) • b ∈ CoboundarySpan θ a := by
    convert sub_mem (add_mem (hy _ (es'.1 b m).1) (smul_mem _ (a y) (add_mem (et.2 _ (hx b m)) (smul_mem _ (a x) (h b m))))) h₁ using 1
    simp only [map_sub, map_smul]; module
  have h₃ : Γ φ = a y * a x * φ := by_contra fun k => q ((smul_mem_iff _ (sub_ne_zero.2 k)).1 h₂)
  refine (IsFractionRing.num_den_reduced R φ).dvd_of_dvd_mul_right ⟨y * x * γ (IsFractionRing.den R φ), IsFractionRing.injective R K ?_⟩
  rw [← ha]
  simp only [map_mul, ← u, ← e, h₃]; ring
end
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem n3_of (_r0 : R0) (uf : PowerSeriesUniqueFactorization) (ev : SubstitutionsAndPoints) (zv : CocyclesFromValues) (_bc : UniversalCharacterBaseChange) (sg : SpansForUniversalCharacter) (nd : StableDivisorMissesTorsionPoints) (_bu : BU) (nf : CohomologyNotFreeAtOrigin) : N3 := by
  intro p _ E _ _ _ W hp ax L o Φ N χ χ' ⟨p1, no, fx, sp⟩ h h' ne
  have := uf p o L.d Φ.oi
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin L.d) o)
  have A : ∀ χ : L.O →* o, L.IsFiniteOrderMovingCharacter χ → Continuous (cs χ * Φ.θ) ∧ actionSpansSubquotientEnd (n3p (L.k N)) (CocycleSpan (cs χ * Φ.θ) (ge _ o)) (CoboundarySpan (cs χ * Φ.θ) (ge _ o)) ∧ cocyclesDeterminedByValues L.z (cs χ * Φ.θ) := fun χ h => by
    have c : Continuous (cs χ * Φ.θ) := (continuous_layer_character (χ := cs χ) (h.imp fun _ h x m => by simp [h x m])).mul Φ.ct.1
    obtain ⟨a, ⟨J, b, -⟩, -⟩ := zv p E W hp ax L o _ _ _ Φ.oi c c
    refine ⟨c, actionSpansSubquotientEnd_cocycleSpan (κ := fun u : N => (L.κ u).toMonoidHom) c (fun u => ⟨continuous_layer_action L u, hom_action_eq_of_trivial_on_ker fx _ (fun x k => ?_) u⟩) (sg p E W hp ax L o Φ N χ fx sp h).1, a, J, b⟩
    obtain ⟨m, h⟩ := h
    simp [(Φ.val x).1 k, h x fun i => by simp [k]]
  by_contra q
  obtain ⟨f, nz, a, b⟩ := dvd_map_self_of_character_symmetry _ rfl (A χ h).2.1 (A χ' h').2.1 (A χ h).2.2 (A χ' h').2.2 (exists_twist_theta_ne_one Φ χ) (exists_twist_theta_ne_one Φ χ') q
  obtain ⟨T, -, -, tc, tθ, tp⟩ := exists_translation_character_to_origin ev Φ h
  have cγ : ∀ e, Continuous (Φ.γ e) := fun e => Φ.ct.2.comp (Continuous.prodMk_right e)
  have d : ∀ᶠ e in nhds (1 : E), f ∣ Φ.γ e f := by
    filter_upwards [eventually_character_action_eq h, eventually_character_action_eq h', no.2.2.mem_nhds (one_mem _)] with e m m' n
    have k : ∀ r : o, Φ.γ e (C r) = C r := (Φ.γ e).commutes
    refine b (Φ.γ e).toRingEquiv (L.κ e) (cγ e) (by have := cγ e⁻¹; rwa [map_inv] at this) (continuous_layer_action L e) (by have := continuous_layer_action L e⁻¹; rwa [map_inv] at this)
      (fun x => ⟨by simp [k, m, Φ.eqv], by simp [k, m', Φ.eqv]⟩) fun u => ⟨⟨e⁻¹ * u * e, (Subgroup.mem_normalizer_iff''.1 n u).1 u.2⟩, funext fun x => by simp [ProfiniteLayer.k]⟩
  have nf' := nd p E W hp ax L o Φ f p1 nz (by
    filter_upwards [d, (continuous_inv.tendsto' (1 : E) 1 inv_one).eventually d] with e m n
    exact associated_of_dvd_dvd m (by simpa using map_dvd (Φ.γ e) n)) _ tp
  obtain ⟨J, hJ⟩ := (A χ' h').2.2.2
  have c := (A χ' h').1
  have z : ∀ k, constantCoeff (T ((cs χ' * Φ.θ) (L.z k) - 1)) = 0 := fun k => by
    obtain ⟨c, e, x, y⟩ := mulFactorsThroughFree_map T.toRingHom (IsFractionRing.ringEquivOfRingEquiv T) (IsFractionRing.ringEquivOfRingEquiv_algebraMap T) (a k)
    have := (nf p E W hp ax L o Φ _ (funext fun i => show T (C _ * _ - 1) = _ by rw [map_sub, tθ, map_one]; rfl)).2 _ c e _ x y
    rw [map_mul, map_mul, map_pow, map_pow] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right fun k => nf' (congrArg Subtype.val k))
  refine ne (MonoidHom.ext fun x => ?_)
  have u := congrArg (constantCoeff ∘ T) (hJ (fun x => (cs χ' * Φ.θ) x - 1) ⟨by fun_prop, fun x y => by simp only [map_mul]; ring⟩ x)
  simp only [Function.comp_apply, map_sum, map_mul, z, mul_zero, Finset.sum_const_zero] at u
  have w : constantCoeff.toMonoidHom.comp Φ.θ = 1 := hom_ext_of_ker_of_exists_single ((WithPiTopology.continuous_constantCoeff _).comp Φ.ct.1) continuous_const (fun x k => by simp [(Φ.val x).1 k]) fun i =>
    (L.onto _).imp fun x k => ⟨k, by simp [(Φ.val x).2 i k]⟩
  have w : constantCoeff (Φ.θ x) = 1 := DFunLike.congr_fun w x
  have v := congrArg constantCoeff (tθ x)
  simp [tc, w] at u v
  linear_combination χ' x * v - χ x * u
end ProPGrothendieck.MarkedExtensions₂.B
