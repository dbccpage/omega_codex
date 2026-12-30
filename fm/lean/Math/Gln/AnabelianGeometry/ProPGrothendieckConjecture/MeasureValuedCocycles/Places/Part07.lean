import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField IntermediateField

private theorem continuous_fixingSubgroup_subtype_comp {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    Continuous (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  have : FiniteDimensional K (extendScalars (le_sup_left : L ≤ L ⊔ E)) := inferInstanceAs (FiniteDimensional K ↥(L ⊔ E))
  refine ⟨extendScalars (le_sup_left : L ≤ L ⊔ E), Module.Finite.of_restrictScalars_finite K _ _, fun g hg => hs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x ((le_sup_right : E ≤ L ⊔ E) hx)

theorem map_eq_one_of_mem_inertia_of_prime_notMem (hI : FiniteSubextensionProperty) (hT : TM) (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℤ_[p]) (q : Ideal (𝓞 Ω)) (hψ : Continuous ψ) (hq : q.IsMaximal) (hp : (p : 𝓞 Ω) ∉ q)
    (g : Ω ≃ₐ[K] Ω) (hg : g ∈ q.inertia (Ω ≃ₐ[K] Ω)) : ψ g = 1 := by
  have hv : (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  set N := Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) with hN
  have h0 : N ≠ 0 := by
    rw [hN, Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField hv (RingOfIntegers.not_isField K)
  have h1 : N ≠ 1 := by
    rw [hN, Ne, Ideal.absNorm_eq_one_iff]
    exact hv.ne_top
  have key (a : ℕ) : PadicInt.toZModPow a (toAdd (ψ (g ^ (N - 1)))) = 0 := by
    let f : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ a)) := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow a).toAddMonoidHom).comp ψ
    have ho : IsOpen (f.ker : Set (Ω ≃ₐ[K] Ω)) := ((isLocallyConstant_toZModPow₉ a).comp_continuous (continuous_toAdd.comp hψ)).isOpen_fiber 0
    let L := fixedField f.ker
    have hL : L.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker, Subgroup.isClosed_of_isOpen _ ho⟩
    have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact ho)
    have : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hL]; infer_instance)
    have : NumberField L := NumberField.of_module_finite K L
    have hk (x : Ω ≃ₐ[K] Ω) : AlgEquiv.restrictNormalHom L x = 1 ↔ f x = 1 := by
      rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, restrictNormalHom_ker, hL]
    have h2 := hT K L p a (q.comap (algebraMap (𝓞 L) (𝓞 Ω))) (AlgEquiv.restrictNormalHom L g) (fun h => by
        obtain ⟨h, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω h
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, hk, map_commutatorElement,
          commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _)
      (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q) (by rw [Ideal.mem_comap, map_natCast]; exact hp)
      (by rw [← hI K Ω L q hq]; exact Subgroup.mem_map_of_mem _ hg)
      (by
        rw [← map_pow, hk, map_pow]
        change (p ^ a) • toAdd (f g) = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have h3 : (q.comap (algebraMap (𝓞 L) (𝓞 Ω))).comap (algebraMap (𝓞 K) (𝓞 L)) = q.comap (algebraMap (𝓞 K) (𝓞 Ω)) := by
      rw [Ideal.comap_comap]
      congr 1
    rw [h3, ← map_pow, hk] at h2
    exact h2
  have h4 : toAdd (ψ (g ^ (N - 1))) = 0 := PadicInt.ext_of_toZModPow.1 fun a => by rw [key, map_zero]
  rw [map_pow] at h4
  have h5 : (N - 1) • toAdd (ψ g) = 0 := h4
  have h6 : N - 1 ≠ 0 := by omega
  rw [smul_eq_zero_iff_right h6] at h5
  exact h5

theorem places_lemma_seven_of_lemmas : FiniteSubextensionProperty → TM → OpenSubgroupGaloisLemma := by
  intro hI hT p _ K Ω _ _ _ _ _ U ψ q hψ hq hp g hgq
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨L, hE, hle⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 U.mem_nhds_one
  have : NumberField L := NumberField.of_module_finite K L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  let r : (Ω ≃ₐ[L] Ω) →* U := (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom).codRestrict U
    fun g => hle (L.fixingSubgroupEquiv.symm g).2
  have hr : Continuous r := (continuous_fixingSubgroup_subtype_comp L).subtype_mk _
  have hi : L.fixingSubgroup.index ≠ 0 := by
    rw [← finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨n, hn, -, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g.1
  have h1 : ψ (g ^ n) = 1 := by
    have := map_eq_one_of_mem_inertia_of_prime_notMem hI hT p L Ω (ψ.comp r) q (hψ.comp hr) hq hp (L.fixingSubgroupEquiv ⟨_, hg⟩) fun x => pow_mem hgq n x
    refine Eq.trans (congrArg ψ (Subtype.ext ?_)) this
    ext x
    rfl
  rw [map_pow] at h1
  have h2 : n • toAdd (ψ g) = 0 := congrArg toAdd h1
  simpa [hn.ne'] using h2
end ProPGrothendieck.MeasureValuedCocycles
