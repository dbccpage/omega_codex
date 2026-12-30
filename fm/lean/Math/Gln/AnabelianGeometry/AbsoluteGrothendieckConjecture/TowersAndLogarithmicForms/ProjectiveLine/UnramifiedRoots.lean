import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_valuationSubring_comap_eq₁₇ {K L : Type} [Field K] [Field L] (ι : K →+* L) (O : ValuationSubring K) :
    ∃ O' : ValuationSubring L, O'.comap ι = O := by
  let f : O →+* L := ι.comp O.subtype
  have hf : Function.Injective f := ι.injective.comp Subtype.val_injective
  let e : O ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let I : Ideal f.range := (IsLocalRing.maximalIdeal O).comap e.symm.toRingHom
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨B, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap]
  refine ⟨fun h => ?_, fun h => hAB ⟨⟨z, h⟩, rfl⟩⟩
  by_contra hz
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ O.zero_mem)
  have hi : z⁻¹ ∈ O := (O.mem_or_inv_mem z).resolve_left hz
  have hm : (⟨z⁻¹, hi⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂]
    right
    simpa using hz
  have h1 : e ⟨z⁻¹, hi⟩ ∈ I := by
    show e.symm (e _) ∈ IsLocalRing.maximalIdeal O
    rwa [e.symm_apply_apply]
  have h2 : ι z⁻¹ ∈ B.nonunits := hB ⟨_, h1, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, ← map_inv₀, inv_inv] at h2
  rcases h2 with h2 | h2
  · exact inv_ne_zero hz0 ((map_eq_zero_iff ι ι.injective).1 h2)
  · exact h2 h

theorem exists_embedding_valuationSubring_conj (M K : Type) [Field M] [Field K] [Algebra M K] [IsGalois M K] (ψ : RatFunc (Qb p) ≃+* M) :
    ∃ ι : K →+* RatFuncAlgClosure p, (∀ r, ι (algebraMap M K (ψ r)) = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) r) ∧
      (∀ γ : RatFuncAbsGaloisGroup p, ∃ g : K ≃ₐ[M] K, ∀ z, γ (ι z) = ι (g z)) ∧
      (∀ T0 : K ≃+* K, ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, ∀ z, T (ι z) = ι (T0 z)) ∧
      (∀ ω : RatFuncAlgClosure p, (∀ γ : RatFuncAbsGaloisGroup p, (∀ z, γ (ι z) = ι z) → γ ω = ω) → ∃ z, ι z = ω) ∧
      ∀ O O' : ValuationSubring (RatFuncAlgClosure p), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : RatFuncAbsGaloisGroup p, (∀ z, γ (ι z) = ι z) ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  letI : Algebra M (RatFuncAlgClosure p) := ((algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).comp ψ.symm.toRingHom).toAlgebra
  have hM : ∀ r, algebraMap M (RatFuncAlgClosure p) (ψ r) = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) r := fun r => by
    show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (ψ.symm (ψ r)) = _
    rw [ψ.symm_apply_apply]
  let ι0 : K →ₐ[M] RatFuncAlgClosure p := IsAlgClosed.lift
  letI : Algebra K (RatFuncAlgClosure p) := ι0.toRingHom.toAlgebra
  haveI : IsScalarTower M K (RatFuncAlgClosure p) := IsScalarTower.of_algebraMap_eq fun m => (ι0.commutes m).symm
  haveI : Algebra.IsAlgebraic M (RatFuncAlgClosure p) := by
    refine ⟨fun ω => ?_⟩
    obtain ⟨q, hq, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc (Qb p)) ω
    refine ⟨q.map ψ.toRingHom, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap M (RatFuncAlgClosure p)).comp ψ.toRingHom = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) := RingHom.ext hM
    rw [this]
    exact h0
  haveI : Algebra.IsAlgebraic K (RatFuncAlgClosure p) := Algebra.IsAlgebraic.tower_top (K := M) K
  haveI : IsAlgClosure K (RatFuncAlgClosure p) := ⟨inferInstance, inferInstance⟩
  haveI : CharZero K := (RingHom.charZero_iff ι0.toRingHom.injective).2 inferInstance
  haveI : IsGalois K (RatFuncAlgClosure p) := inferInstance
  have hι : ∀ r, ι0 (algebraMap M K (ψ r)) = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) r := fun r => by
    rw [ι0.commutes, hM]
  let up : (RatFuncAlgClosure p ≃ₐ[K] RatFuncAlgClosure p) → RatFuncAbsGaloisGroup p := fun δ =>
    { δ.toRingEquiv with
      commutes' := fun r => by
        rw [← hι]
        exact δ.commutes _ }
  refine ⟨ι0.toRingHom, hι, fun γ => ?_, fun T0 => ?_, fun ω h => ?_, fun O O' h => ?_⟩
  · let γ' : RatFuncAlgClosure p ≃ₐ[M] RatFuncAlgClosure p :=
      { γ.toRingEquiv with
        commutes' := fun m => by
          rw [← ψ.apply_symm_apply m, hM]
          exact γ.commutes _ }
    exact ⟨γ'.restrictNormal K, fun z => (AlgEquiv.restrictNormal_commutes γ' K z).symm⟩
  · exact ⟨IsAlgClosure.equivOfEquiv (RatFuncAlgClosure p) (RatFuncAlgClosure p) T0, fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ T0 z⟩
  · have : ω ∈ (⊥ : IntermediateField K (RatFuncAlgClosure p)) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      exact fun δ => h (up δ) fun z => δ.commutes z
    exact IntermediateField.mem_bot.1 this
  · obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := K) O O' h
    exact ⟨up δ, fun z => δ.commutes z, hδ⟩

theorem algebraMap_eq_const (c : Qb p) : algebraMap (Qb p) (RatFuncAlgClosure p) c = cst p c := by
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (RatFuncAlgClosure p)]
  rfl

theorem root_fixed_of_stabilizes_place {O : ValuationSubring (RatFuncAlgClosure p)} (hk : ∀ c, cst p c ∈ O) {δ : RatFuncAbsGaloisGroup p} (hδ : Ine p O δ) {r : RatFuncAlgClosure p} {N : ℕ}
    (hN : 0 < N) {c : Qb p} (hc : c ≠ 0) (hr : O.valuation (r ^ N - cst p c) < 1) (hf : δ (r ^ N) = r ^ N) :
    δ r = r := by
  classical
  have hk' : ∀ c : Qb p, algebraMap (Qb p) (RatFuncAlgClosure p) c ∈ O := fun c => algebraMap_eq_const p c ▸ hk c
  have hsp : ∀ (a : Qb p) (z : RatFuncAlgClosure p), z ^ N - cst p a =
      ((Polynomial.nthRoots N a).map fun b => z - algebraMap (Qb p) (RatFuncAlgClosure p) b).prod := by
    intro a z
    have h1 := (IsAlgClosed.splits (Polynomial.X ^ N - Polynomial.C a : Polynomial (Qb p))).eq_prod_roots_of_monic
      (Polynomial.monic_X_pow_sub_C a hN.ne')
    have h2 := congrArg (Polynomial.aeval z) h1
    rw [map_multiset_prod, Multiset.map_map] at h2
    simpa [algebraMap_eq_const, Polynomial.nthRoots] using h2
  have hex : ∀ (s : Multiset (Qb p)) (z : RatFuncAlgClosure p), O.valuation z ≤ 1 →
      O.valuation (s.map fun b => z - algebraMap (Qb p) (RatFuncAlgClosure p) b).prod < 1 → ∃ b ∈ s, congruentToConstant O z b := by
    intro s z hz
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
      by_cases hb : congruentToConstant O z b
      · exact ⟨b, Multiset.mem_cons_self _ _, hb⟩
      · have h1 : O.valuation (z - algebraMap (Qb p) (RatFuncAlgClosure p) b) = 1 :=
          le_antisymm (Valuation.map_sub_le _ hz ((O.valuation_le_one_iff _).2 (hk' b))) (not_lt.1 hb)
        rw [h1, one_mul] at h
        obtain ⟨b', h2, h3⟩ := ih h
        exact ⟨b', Multiset.mem_cons_of_mem h2, h3⟩
  have hv : O.valuation (r ^ N) = 1 := congruentToConstant_valuation_eq_one hk' hc (show congruentToConstant O (r ^ N) c by unfold congruentToConstant; rwa [algebraMap_eq_const])
  have hv1 : O.valuation r ≤ 1 := by
    rw [map_pow] at hv
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 hv.le
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨b, hb, hrb⟩ := hex _ r hv1 (hsp c r ▸ hr)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Polynomial.mem_nthRoots hN, zero_pow hN.ne'] at hb
    exact hc hb.symm
  have h1 : actsByConstant O δ r (1 : Qb p) := acts_unit hk' hδ hb0 hrb
  have h2 : (δ r / r) ^ N - cst p 1 = 0 := by
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hr0), ← algebraMap_eq_const, map_one, sub_self]
  rw [hsp, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
  obtain ⟨ζ, -, hζ⟩ := h2
  have h3 : δ r / r = algebraMap (Qb p) (RatFuncAlgClosure p) ζ := sub_eq_zero.1 hζ
  unfold actsByConstant at h1
  rw [h3] at h1
  rw [eq_of_congruentToConstant_algebraMap hk' h1, map_one, div_eq_one_iff_eq hr0] at h3
  exact h3

end
end AbsoluteGrothendieck.CrossedProductTowers.LN
