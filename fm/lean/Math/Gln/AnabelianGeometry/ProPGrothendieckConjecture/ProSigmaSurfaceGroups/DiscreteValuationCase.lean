import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open IntermediateField
theorem exists_intertwiner_and_conj_embeddings {A B L Ω : Type} [Field A] [Field B] [Field L] [Field Ω] [Algebra A B] [Algebra L Ω] [Normal A B] (f : A →+* L) (θ : B →+* Ω)
    (h : ∀ z, θ (algebraMap A B z) = algebraMap L Ω (f z)) : (∃ T : (Ω ≃ₐ[L] Ω) →* (B ≃ₐ[A] B), ∀ s x, θ (T s x) = s (θ x)) ∧
    ∀ θ' : B →+* Ω, (∀ z, θ' (algebraMap A B z) = θ (algebraMap A B z)) → ∃ v : B ≃ₐ[A] B, ∀ x, θ (v x) = θ' x := by
  let _ := θ.toAlgebra
  let _ : Algebra A Ω := (θ.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have k : ∀ θ' : B →+* Ω, (∀ z, θ' (algebraMap A B z) = θ (algebraMap A B z)) → ∃ v : B ≃ₐ[A] B, ∀ x, θ (v x) = θ' x := fun θ' e =>
    ⟨AlgHom.restrictNormal' (⟨θ', e⟩ : B →ₐ[A] Ω) B, fun x => AlgHom.restrictNormal_commutes (⟨θ', e⟩ : B →ₐ[A] Ω) B x⟩
  choose T hT using fun s : Ω ≃ₐ[L] Ω => k ((s : Ω →+* Ω).comp θ) fun z => by simp [h]
  exact ⟨⟨MonoidHom.mk' T fun s t => AlgEquiv.ext fun x => θ.injective (by simp [hT]), hT⟩, k⟩

theorem finite_of_essFiniteType_embedding {K A F L : Type} [Field K] [Field A] [Field F] [Field L] [Algebra K A] [Algebra K L] [Algebra A F] [Algebra.IsAlgebraic A F]
    [Algebra.EssFiniteType K L] (g : F →+* L) (h : ∀ c, g (algebraMap A F (algebraMap K A c)) = algebraMap K L c) : Module.Finite A F := by
  let _ := g.toAlgebra
  let _ : Algebra A L := (g.comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq fun c => (h c).symm
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_comp K A L
  exact finite_of_isAlgebraic_of_essFiniteType A F L

theorem mem_valuationSubring_of_isAlgebraic {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] (V : ValuationSubring Ω) (h : ∀ c, algebraMap A Ω c ∈ V) {x : Ω}
    (hx : IsAlgebraic A x) : x ∈ V := by
  let _ : Algebra A V := ((algebraMap A Ω).codRestrict V h).toAlgebra
  have : IsScalarTower A V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.isIntegral.tower_top (A := V))
  exact y.2

theorem hj_lt {B Ω : Type} [Field B] [Field Ω] (θ : B →+* Ω) (V : ValuationSubring Ω) (x : B) :
    (V.comap θ).valuation x < 1 ↔ V.valuation (θ x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem not_infinitely_divisible_valuation_dvr {L : Type} [Field L] (O : ValuationSubring L) [IsDiscreteValuationRing O] {p : ℕ} (hp : 1 < p) {y : L} (hy : y ∉ O)
    (h : ∀ e : ℕ, ∃ z : L, z ^ p ^ e / y ∈ O ∧ y / z ^ p ^ e ∈ O ∧ z ≠ 0) : False := by
  have y0 : y ≠ 0 := fun e => hy (e ▸ O.zero_mem)
  have m : (⟨y⁻¹, (O.mem_or_inv_mem y).resolve_left hy⟩ : O) ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal O ^ n := Ideal.mem_iInf.2 fun n => by
    obtain ⟨z, a, b, z0⟩ := h n
    have hz : z ∉ O := fun e => hy (by simpa [z0] using O.mul_mem _ _ b (pow_mem e (p ^ n)))
    have h1 : (⟨z⁻¹, (O.mem_or_inv_mem z).resolve_left hz⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      O.coe_mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by simpa using hz)))
    have h2 := Ideal.mul_mem_left _ ⟨_, a⟩ (Ideal.pow_le_pow_right (Nat.lt_pow_self hp).le (Ideal.pow_mem_pow h1 (p ^ n)))
    convert h2 using 1
    ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, inv_pow]
    field_simp
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top] at m
  exact y0 (inv_eq_zero.1 (congrArg Subtype.val m))

theorem fieldMapsInduceGroupMaps_of_inertia (io : InertiaFixedRootHasValueBelow) (cu : ∀ (p : ℕ) [Fact p.Prime], CuspInertiaPPartSurvives p) : FieldMapsInduceGroupMaps := by
  classical
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' _ _ _ _ j θ p2 hp sp fg fg' tr fin jc js jk na hθ
  have := hs_gal L
  have := hs_gal L'
  have ti := θ.toRingHom.injective
  obtain ⟨⟨T, hT⟩, hv⟩ := exists_intertwiner_and_conj_embeddings ((θ.toRingHom.comp (algebraMap L' Ω')).codRestrict L fun z => hθ z z.2) θ.toRingHom fun _ => rfl
  have hT : ∀ s x, θ (T s x) = s (θ x) := hT
  have tu : ∀ s t, (∀ x, θ (t x) = s (θ x)) → t = T s := fun s t h => AlgEquiv.ext fun x => ti ((h x).trans (hT s x).symm)
  have tc : Continuous T := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one] at hU
    obtain ⟨B, hB⟩ := hs_fin hU
    exact Filter.mem_map.2 (Filter.mem_of_superset ((isOpen_fixing_finset (B.image θ)).mem_nhds fun _ _ => rfl) fun t ht => hB _ fun x hx =>
      ti ((hT t x).trans (ht _ (Finset.mem_image_of_mem _ hx))))
  have jn : ∀ t, j t = 1 ↔ ∃ h : t ∈ Ge L', (⟨t, h⟩ : Ge L') ∈ NuS L' C' P := fun t => by
    rw [← MonoidHom.mem_ker, jk]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩, fun ⟨h, hu⟩ => ⟨_, hu, rfl⟩⟩
  refine ⟨j.comp T, fun ψ => ⟨fun h => funext fun s => (h s _ (hT s)).symm, fun e s t h => by rw [e, tu s t h]; rfl⟩, jc.comp tc, ?_,
    fun s t e x hx => ?_, fun ψ => ⟨fun ⟨θ', a, b⟩ => ?_, fun ⟨u, hu, e⟩ => ?_⟩, fun V W hK hW => ?_⟩
  · obtain ⟨g, hg⟩ := exists_ringHom_factor_of_mem_range (algebraMap L Ω) (θ.toRingHom.comp (algebraMap (fixedField T.range) Ω')) fun z =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (θ z)).2 fun s => (hT s z).symm.trans (congrArg θ (z.2 ⟨_, s, rfl⟩))
    have : Algebra.EssFiniteType K L := essFiniteType_iff.2 fg
    have := finite_of_essFiniteType_embedding (K := K) (A := L') g fun c => Subtype.ext ((hg _).trans (θ.commutes c))
    have o := (fixedField T.range).fixingSubgroup_isOpen
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨T.range, (isCompact_range tc).isClosed⟩] at o
    rw [MonoidHom.range_comp, ← (jc.isClosedMap.isQuotientMap jc js).isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map j _) o
  · obtain ⟨h, -⟩ := (jn (t⁻¹ * T s)).1 (by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _)
    exact (congrArg θ (t.symm_apply_eq.1 ((hs_mem _).1 h x hx)).symm).trans (hT s x)
  · obtain ⟨v, hv⟩ := hv θ'.toRingHom fun z => a _ (.inr z.2)
    have hv : ∀ x, θ (v x) = θ' x := hv
    refine ⟨v⁻¹, inv_mem ((hs_mem _).2 fun x hx => ti ((hv x).trans (a x (.inl hx)))), fun s => ?_⟩
    rw [← b s (v⁻¹ * T s * v) fun x => by rw [← hv, ← hv, ← hT]; simp]
    simp
  · refine ⟨θ.comp (u⁻¹.restrictScalars K).toAlgHom, fun x hx => congrArg θ (hx.elim ((hs_mem _).1 (inv_mem hu) x) fun h => u⁻¹.commutes ⟨x, h⟩),
      fun s t h => ?_⟩
    rw [e, MonoidHom.comp_apply, ← tu s (u⁻¹ * t * u) fun x => (h (u x)).trans (congrArg (fun y => s (θ y)) (u.symm_apply_apply x))]
    simp [mul_assoc]
  let V' := V.comap θ.toRingHom
  have eW : V'.comap (algebraMap L' Ω') = W := SetLike.ext fun z => (hW z).symm
  have ha : ∀ x, IsAlgebraic K x → x ∈ V' := fun x => mem_valuationSubring_of_isAlgebraic V' fun c => show θ _ ∈ V from (θ.commutes c).symm ▸ hK c
  have hI : ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → ∀ x ∈ V', V'.valuation (T s x - x) < 1 := fun s hs x hx =>
    (hj_lt _ V _).2 (by rw [map_sub]; exact (hT s x).symm ▸ hs _ hx)
  have h0 : ∀ y, V'.valuation y < 1 → y⁻¹ ∈ V' → y = 0 := fun y a b => (V'.mem_nonunits_iff_or.1 a).resolve_right fun c => c b
  have pl : W ≠ ⊤ → IsPlaceTrivialOnConstants K V' := fun h => ⟨fun e => h (eW ▸ e ▸ SetLike.ext fun _ => Iff.rfl), ha⟩
  refine ⟨fun h s hs => ?_, fun dv h => ?_⟩
  · by_cases e : W = ⊤
    · have a : ∀ x, x ∈ V' := fun x => mem_valuationSubring_of_isAlgebraic (A := L') V' (fun c => (hW c).1 (e ▸ trivial)) (Algebra.IsAlgebraic.isAlgebraic x)
      rw [MonoidHom.comp_apply, show T s = 1 from AlgEquiv.ext fun x => sub_eq_zero.1 (h0 _ (hI s hs x (a x)) (a _)), map_one]
    · exact (jn _).2 ⟨(hs_mem _).2 fun x hx => sub_eq_zero.1 (h0 _ (hI s hs x (ha x hx)) (ha _ ((isAlgebraic_algEquiv_apply₂ _ hx).sub hx).inv)),
        Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V' (pl e) (eW ▸ h.resolve_left e) _ (hI s hs)⟩
  · by_contra hc
    rw [not_or, not_not] at hc
    obtain ⟨y, hy⟩ : ∃ y, y ∉ W := not_forall.1 fun a => hc.1 (top_le_iff.1 fun z _ => a z)
    have hp1 := (Fact.out : p.Prime).one_lt
    refine not_infinitely_divisible_valuation_dvr (V.comap (algebraMap L Ω)) hp1 (y := ⟨θ y, hθ y y.2⟩) (fun a => hy ((hW y).2 a)) fun e => ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : Ω') (pow_pos (zero_lt_one.trans hp1) e)
    have e1 : θ r ^ p ^ e = θ y := by rw [← map_pow, hr]
    obtain ⟨z, hz⟩ := io L Ω V (θ r) (p ^ e) (fun m hm => le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V m)) (not_lt.1 fun a =>
      (V.mem_nonunits_iff_or.1 a).elim (fun b => hm (by exact_mod_cast (algebraMap K Ω).injective (by simpa using b : algebraMap K Ω m = algebraMap K Ω 0)))
        fun b => b (by simpa using hK (m : K)⁻¹))) (by positivity) ⟨⟨_, hθ y y.2⟩, e1.symm⟩ fun s hs => by
      obtain ⟨g, hg⟩ := (jn _).1 (h s hs)
      have le : NuS L' C' P ≤ NuS L' C' {p} := sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, fun q a b => (hU.2.2.1 q a b : q = p) ▸ hp, hU.2.2.2⟩
      exact (hT s r).symm.trans (congrArg θ (cu p K Ω' L' C' p2 sp fg' tr fin na V' (pl hc.1) (eW ▸ hc.2) ⟨_, g⟩
        (le hg) (hI s hs) r e (hr ▸ y.2)))
    have y0 : V.valuation (θ y) ≠ 0 := by
      simpa using fun e0 : y = 0 => hy (e0 ▸ W.zero_mem)
    have e2 : V.valuation (algebraMap L Ω z) ^ p ^ e = V.valuation (θ y) := by rw [← hz, ← map_pow, e1]
    refine ⟨z, (V.valuation_le_one_iff _).1 ?_, (V.valuation_le_one_iff _).1 ?_, ?_⟩
    · rw [map_div₀, map_div₀, map_pow, map_pow, e2]; exact (div_self y0).le
    · rw [map_div₀, map_div₀, map_pow, map_pow, e2]; exact (div_self y0).le
    · rintro rfl
      exact y0 (by rw [← e2, map_zero, map_zero, zero_pow (by positivity)])
end ProPGrothendieck.ProSigmaSurfaceGroups
