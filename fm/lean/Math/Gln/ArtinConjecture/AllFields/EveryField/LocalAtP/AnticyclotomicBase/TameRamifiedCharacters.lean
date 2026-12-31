import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Anticyclotomic
noncomputable section
open ComplementsTheory
open scoped NumberField Pointwise
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A WeilGroupLocal.R IsDedekindDomain NumberField Filter Topology
namespace ArtinSoluble.CFT0.Tame
variable {k : Fld} [NumberField k] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] [CompactSpace Z] [TotallyDisconnectedSpace Z]
  {p : ℕ} [hp : Fact p.Prime]

open IsLocalRing in
theorem exists_local {v : HeightOneSpectrum (𝓞 k)} (h : (p : 𝓞 k) ∈ v.asIdeal) :
    ∃ l : LocalUnitGroup v →* Multiplicative (ZMod (p - 1)), Continuous l ∧ Function.Surjective l := by
  let A := (Valued.v : Valuation (AdicCompletionAt v) _).valuationSubring
  have z (a : A) : residue A a = 0 ↔ Valued.v a.1 < 1 := (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff ..)
  let i : LocalUnitGroup v →* A := ⟨⟨fun u => ⟨u.1.1, (mem_localUnitGroup_iff_valued.1 u.2).le⟩, rfl⟩, fun _ _ => rfl⟩
  let ρ : LocalUnitGroup v →* (ResidueField A)ˣ := ((residue A).toMonoidHom.comp i).toHomUnits
  have s : Function.Surjective ρ := fun u => by
    obtain ⟨a, e⟩ := residue_surjective u.1
    have : Valued.v a.1 = 1 := le_antisymm a.2 (not_lt.1 (mt (z a).2 (e ▸ u.ne_zero)))
    exact ⟨⟨Units.mk0 a.1 fun h => by simp [h] at this, mem_localUnitGroup_iff_valued.2 this⟩, Units.ext e⟩
  have lc : IsLocallyConstant ρ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.continuous_iff'.1 (Units.continuous_val.comp continuous_subtype_val : Continuous fun u : LocalUnitGroup v => u.1.1) x 1 one_pos] with y d
    rw [dist_eq_norm] at d
    exact Units.ext (sub_eq_zero.1 ((map_sub (residue A) (i y) (i x)).symm.trans ((z _).2 (Valued.toNormedField.norm_lt_one_iff.1 d))))
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  have : Finite (ResidueField A)ˣ := Set.finite_univ_iff.1 (s.range_eq ▸ lc.range_finite)
  have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((map_natCast (residue A) p).symm.trans ((z _).2 (by
    show Valued.v (p : AdicCompletionAt v) < 1
    rw [← map_natCast (algebraMap (𝓞 k) (AdicCompletionAt v))]
    exact (v.valuedAdicCompletion_eq_valuation (K := k) _).trans_lt ((v.valuation_lt_one_iff_mem _).2 h))))
  have d : p - 1 ∣ Nat.card (ResidueField A)ˣ := by
    rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_dvd_of_injective _ (Units.map_injective (f := (ZMod.castHom (dvd_refl p) (ResidueField A)).toMonoidHom) (RingHom.injective _))
  let e := (zmodCyclicMulEquiv (G := (ResidueField A)ˣ) inferInstance).symm
  let f := (ZMod.castHom d (ZMod (p - 1))).toAddMonoidHom.toMultiplicative.comp e.toMonoidHom
  exact ⟨f.comp ρ, (lc.comp f).continuous, ((ZMod.castHom_surjective d).comp e.surjective).comp s⟩

theorem pair {σ : k ≃+* k} {c : G} (hc : ∀ a, (σ a : Qb) = c a) (cm : ∀ (φ : k →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃) (hP ho) (ne : (c • P).under (𝓞 k) ≠ P.under (𝓞 k))
    (l : LocalUnitGroup v →* Z) (hl : Continuous l) (ht : ∀ a, a ^ Units.torsionOrder k = 1 → l a = 1) :
    ∃ θ : Gal k →* Z, Continuous θ ∧
      (∀ (g : Gal k) hg (g' : Gal k), g'.1 = c * g.1 * c⁻¹ → θ g / θ g' = l (recI v P hP ho g hg) ^ (classNo k * 2)) ∧
      ∀ Q : Ideal AlgebraicIntegers₃, Q.IsMaximal → Q.under (𝓞 k) ≠ P.under (𝓞 k) → Q.under (𝓞 k) ≠ (c • P).under (𝓞 k) →
        ∀ g : Gal k, g.1 ∈ Ine Q → θ g = 1 := by
  have hP' := WeilGroupLocal.A.max_smul hP c
  obtain ⟨v', ho'⟩ : ∃ w : HeightOneSpectrum (𝓞 k), (c • P).under (𝓞 k) = w.asIdeal := ⟨(ptP k inferInstance _ hP').v, rfl⟩
  obtain ⟨F, t⟩ : ∃ F : AdicCompletionAt v ≃+* AdicCompletionAt v', _ := exists_completion_transport (x := ⟨k, inferInstance, v, P, hP, ho⟩) (x' := ⟨k, inferInstance, v', c • P, hP', ho'⟩) (σ := σ) hc rfl
  have val : ∀ a : AdicCompletionAt v, Valued.v (F a) = Valued.v a := t.val
  let e : LocalUnitGroup v ≃* LocalUnitGroup v' := ⟨(Units.mapEquiv F.toMulEquiv).toEquiv.subtypeEquiv fun a => by
    rw [mem_localUnitGroup_iff_valued, mem_localUnitGroup_iff_valued, ← val]; rfl, fun a b => Subtype.ext (Units.ext (F.map_mul _ _))⟩
  have he : ∀ a, (e a).1.1 = F a.1.1 := fun _ => rfl
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  have ce : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
    (((Continuous.units_map F.toRingHom.toMonoidHom t.ex.1).comp continuous_subtype_val).subtype_mk _)
  clear_value e
  have ne' : v' ≠ v := fun e => ne (by rw [ho, ho', e])
  have tors : ∀ (x : kˣ) (a : LocalUnitGroup v) (b : LocalUnitGroup v'), IsIntegral ℤ x.1 → IsIntegral ℤ x⁻¹.1 → a.1.1 = algebraMap k _ x.1 →
      b.1.1 = algebraMap k _ x.1 → l a / l (e.symm b) = 1 := fun x a b i1 i2 ha hb => by
    have hb' : (e.symm b).1.1 = algebraMap k _ (σ.symm x.1) := F.injective (by
      rw [← he, e.apply_symm_apply, hb]
      exact ((t.ex.2 _).trans (congrArg (algebraMap k (AdicCompletionAt v')) (σ.apply_symm_apply _))).symm)
    obtain ⟨n, n0, hn⟩ := Embeddings.pow_eq_one_of_norm_eq_one k ℂ (i1.mul (map_isIntegral_int σ.symm i2)) fun φ => by
      rw [map_mul, norm_mul, ← cm φ (σ.symm _)]; simp
    have key {y : k} (h : y ^ n = 1) : y ^ Units.torsionOrder k = 1 :=
      have : NeZero (orderOf y) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, h⟩).orderOf_pos.ne'⟩
      orderOf_dvd_iff_pow_eq_one.1 (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (.orderOf y))
    replace hn := key hn
    rw [← map_div]
    refine ht _ (Subtype.ext (Units.ext ?_))
    simpa only [map_pow, map_mul, map_one, map_inv₀, Units.val_inv_eq_inv_val, ← ha, ← hb', Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv,
      div_eq_mul_inv, Units.val_pow_eq_pow_val, Units.val_mul, Subgroup.coe_one, Units.val_one] using congrArg (algebraMap k (AdicCompletionAt v)) hn
  obtain ⟨θ, hθ, h1, h2⟩ := exists_char (Z := Z) (v := fun b : Bool => b.rec v' v) (Bool.injective_iff.2 ne')
    (fun b => match b with | true => l | false => (l.comp e.symm.toMonoidHom)⁻¹)
    (by rintro (_ | _); exacts [(hl.comp ce).inv, hl])
    fun x u i1 i2 hu => by rw [Fintype.prod_bool]; exact (div_eq_mul_inv _ _).symm.trans (tors x _ _ i1 i2 (hu true) (hu false))
  refine ⟨θ, hθ, fun g hg g' eg => ?_, fun Q hQ a b => h2 Q hQ (by rintro (_ | _); exacts [b.trans_eq ho', a.trans_eq ho])⟩
  have hg' : g'.1 ∈ Ine (c • P) := fun x => by
    show g'.1 • x - x ∈ c • P
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, eg, mul_smul, smul_sub] using hg (c⁻¹ • x)
  have r : recI v' _ hP' ho' g' hg' = e (recI v P hP ho g hg) := by
    obtain ⟨⟨w, hw⟩, a, b⟩ := t.rc IdelicClassFields.classFieldTheoryStatements_holds ⟨g, inertiaSubgroupOver_le_localWeilGroup ⟨hg, g.2⟩⟩
    obtain rfl : w = g'.1 := a.trans eg.symm
    refine Subtype.ext (Units.ext ?_)
    rw [he]; exact congrArg Units.val b
  have a : θ g = l (recI v P hP ho g hg) ^ classNo k := h1 true P hP ho g hg
  have b : θ g' = (l (e.symm (recI v' _ hP' ho' g' hg')))⁻¹ ^ classNo k := h1 false _ hP' ho' g' hg'
  rw [a, b, r, e.symm_apply_apply, inv_pow, div_inv_eq_mul, pow_mul, pow_two]

theorem exists_anti {F : Fld} [NumberField F] (hle : Gal k ≤ Gal F) (h2 : (Gal k).relIndex (Gal F) = 2)
    (hc : ∀ c : G, IsComplexConjugation₅ c → c ∈ Gal F ∧ c ∉ Gal k) {P : Ideal AlgebraicIntegers₃} (hP : P.IsMaximal) (hv : (p : AlgebraicIntegers₃) ∈ P)
    (hs : Dec P ⊓ Gal F ≤ Gal k) :
    ∃ (g : Gal k) (a : Gal k →ₜ* Multiplicative (ZMod (p - 1))), g.1 ∈ Ine P ∧
      a g = .ofAdd 1 ^ (Units.torsionOrder k * (classNo k * 2)) ∧
      (∀ c ∈ Gal F, c ∉ Gal k → ∀ x y : Gal k, y.1 = c * x * c⁻¹ → a y = (a x)⁻¹) ∧
      ∀ (Q : Ideal AlgebraicIntegers₃), Q.IsMaximal → (∀ s ∈ Gal F, s • P ≠ Q) → ∀ x : Gal k, x.1 ∈ Ine Q → a x = 1 := by
  have le : F ≤ k := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k]; exact (IntermediateField.le_iff_le _ _).2 hle
  obtain ⟨σ, q⟩ := exists_isQuadraticExtensionPair le h2
  obtain ⟨c, c1, c2⟩ := q.ex
  have cm : ∀ (φ : k →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖ := fun φ x => by
    obtain ⟨j, hj⟩ := WeilGroupLocal.R.ext_emb (algebraMap k Qb) φ
    obtain ⟨s, e⟩ := exists_complexConjugation₄ j
    simp [← hj, q.res s (hc s ⟨j, e⟩).1 (hc s ⟨j, e⟩).2, e]
  obtain ⟨v, ho⟩ : ∃ w : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = w.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
  have hp := (WeilGroupLocal.R.mem_over ho).1 hv
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨l, hl, su⟩ := exists_local hp
  obtain ⟨u, d⟩ := su (.ofAdd 1)
  obtain ⟨g, hg, eg⟩ := inertiaReciprocity_surjective₂ v P hP ho u
  have hP' := WeilGroupLocal.A.max_smul hP c
  obtain ⟨θ, hθ, θ1, θ2⟩ := pair (q.res c c1 c2) cm v P hP ho (fun e => by
    obtain ⟨t, ht, e⟩ := trans_primes k (c • P) P e
    exact c2 ((mul_mem_cancel_left ht).1 (hs ⟨(mul_smul t c P).trans e.symm, mul_mem (hle ht) c1⟩))) (l ^ Units.torsionOrder k) (hl.pow _)
    fun a e => by rw [MonoidHom.pow_apply, ← map_pow, e, map_one]
  let C : Gal k →* Gal k := ((MulAut.conj c).toMonoidHom.comp (Gal k).subtype).codRestrict _ fun x => conj_mem_gal_of_relIndex_two h2 le c1 x.2
  have hC : ∀ x, (C x).1 = c * x * c⁻¹ := fun _ => rfl
  have cC : Continuous C := Continuous.subtype_mk (f := fun x : Gal k => c * x * c⁻¹) (by fun_prop) _
  have inner : ∀ t ∈ Gal k, ∀ x y : Gal k, y.1 = t * x * t⁻¹ → θ y = θ x := fun t ht x y e => by
    rw [show y = ⟨t, ht⟩ * x * ⟨t, ht⟩⁻¹ from Subtype.ext e]; simp
  have unr : ∀ (Q : Ideal AlgebraicIntegers₃), Q.IsMaximal → (∀ s ∈ Gal F, s • P ≠ Q) → ∀ x : Gal k, x.1 ∈ Ine Q → θ x = 1 := fun Q hQ h =>
    θ2 Q hQ (fun e => let ⟨t, ht, e⟩ := trans_primes k P Q e.symm; h t (hle ht) e.symm)
      fun e => let ⟨t, ht, e⟩ := trans_primes k (c • P) Q e.symm; h (t * c) (mul_mem (hle ht) c1) (by rw [mul_smul, e])
  refine ⟨g, ⟨θ / θ.comp C, hθ.div' (hθ.comp cC)⟩, hg, ?_, fun s s1 s2 x y e => ?_, fun Q hQ h x hx => ?_⟩
  · show θ g / θ (C g) = _
    rw [θ1 _ hg _ (hC _), eg, MonoidHom.pow_apply, d, ← pow_mul]
  · show θ y / θ (C y) = (θ x / θ (C x))⁻¹
    rw [inv_div, inner (s * c⁻¹) ((WeilGroupLocal.A.mul_iff h2 s1 (inv_mem c1)).2 (by simp [s2, c2])) (C x) y (by rw [e, hC]; group),
      inner (c * s) ((WeilGroupLocal.A.mul_iff h2 c1 s1).2 (by simp [s2, c2])) x (C y) (by rw [hC, e]; group)]
  · show θ x / θ (C x) = 1
    rw [unr Q hQ h x hx, unr (c • Q) (WeilGroupLocal.A.max_smul hQ c) (fun s hs e => h (c⁻¹ * s) (mul_mem (inv_mem c1) hs) (by
      rw [mul_smul, e, inv_smul_smul])) (C x) fun z => ?_, div_one]
    show (C x).1 • z - z ∈ c • Q
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hC, mul_smul, smul_sub] using hx (c⁻¹ • z)

end ArtinSoluble.CFT0.Tame
