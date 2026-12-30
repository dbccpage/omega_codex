import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleClassRepresentatives.WeakApproximation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K] (w₀ : FinitePlaceType K) {γ : WithZero (Multiplicative ℤ)}

abbrev integerUnitsToFieldUnits (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

def gam (γ : WithZero (Multiplicative ℤ)) : Subgroup (𝓞 K)ˣ :=
  (uA w₀ γ).comap ((sc.comp (princ K)).comp (integerUnitsToFieldUnits K))

lemma valued_princ_integerUnit_eq_one (v : (𝓞 K)ˣ) (w : FinitePlaceType K) : Valued.v ((princ K (integerUnitsToFieldUnits K v)).val w) = 1 := by
  rw [princ_apply, ArtinSoluble.Z.K.Ad.v_alg]
  have h : w.valuation K (algebraMap (𝓞 K) K v.val) * w.valuation K (algebraMap (𝓞 K) K (v⁻¹).val) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm (w.valuation_le_one _) ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h.symm
    _ ≤ _ := mul_le_of_le_one_right' (w.valuation_le_one _)

lemma gam_pow {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v : (𝓞 K)ˣ, v ^ N ∈ gam w₀ γ := by
  let U' := ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.units K
  let V : Subgroup U' := ((uA w₀ γ).comap sc).subgroupOf U'
  have hV : IsOpen (V : Set U') :=
    ((isOpen_congruenceSubgroup₃ w₀ hm hγ).preimage continuous_sc).preimage continuous_subtype_val
  have : CompactSpace U' := isCompact_iff_compactSpace.1 (ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.isCompact_units K)
  have : Finite (U' ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨V.index, Subgroup.FiniteIndex.index_ne_zero, fun v => ?_⟩
  have hv : princ K (integerUnitsToFieldUnits K v) ∈ U' := (mem_units _).2 (valued_princ_integerUnit_eq_one v)
  have h := V.pow_index_mem (⟨_, hv⟩ : U')
  simpa [V, gam, Subgroup.mem_subgroupOf, map_pow] using h

lemma gam_torsion (ht : ∀ v : (𝓞 K)ˣ, v ∈ Units.torsion K → w₀.valuation K ((v : K) - 1) ≤ γ → v = 1)
    {v : (𝓞 K)ˣ} (hv : v ∈ gam w₀ γ) (hf : IsOfFinOrder v) : v = 1 := by
  refine ht v hf ?_
  have h := ((mem_uA' w₀ γ _).1 hv w₀).2 rfl
  simp only [MonoidHom.comp_apply, det_sc, princ_apply] at h
  rw [← map_one (algebraMap K (w₀.adicCompletion K)), ← map_sub, ArtinSoluble.Z.K.Ad.v_alg] at h
  exact h

lemma mem_comap_iff (k : Kˣ) :
    k ∈ (uA w₀ γ).comap ((ArtinGalois.Z.iK K 1).comp ArtinAllFieldsProofs.Z.X.gl1) ↔ k ∈ (gam w₀ γ).map (integerUnitsToFieldUnits K) := by
  constructor
  · intro hk
    have h := (mem_uA' w₀ γ _).1 hk
    simp only [MonoidHom.comp_apply, iK_gl1_eq_sc_princ, det_sc, princ_apply] at h
    have hv : ∀ w : FinitePlaceType K, w.valuation K (k : K) = 1 := fun w => (ArtinSoluble.Z.K.Ad.v_alg (w := w) _).symm.trans (h w).1
    obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (k : K)
      fun w => (hv w).le
    obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K ((k⁻¹ : Kˣ) : K)
      fun w => by rw [Units.val_inv_eq_inv_val, map_inv₀, hv w, inv_one]
    have hab : a * b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, map_one, ha, hb, Units.mul_inv]
    have e : integerUnitsToFieldUnits K (Units.mkOfMulEqOne a b hab) = k := Units.ext ha
    refine ⟨_, ?_, e⟩
    show sc (princ K (integerUnitsToFieldUnits K _)) ∈ uA w₀ γ
    rw [e, ← iK_gl1_eq_sc_princ]
    exact hk
  · rintro ⟨v, hv, rfl⟩
    show ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 _) ∈ uA w₀ γ
    rw [iK_gl1_eq_sc_princ]
    exact hv

lemma exists_basis {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m)
    (ht : ∀ v : (𝓞 K)ˣ, v ∈ Units.torsion K → w₀.valuation K ((v : K) - 1) ≤ γ → v = 1) :
    ∃ (n : ℕ) (u : Fin n → Kˣ), n = Units.rank K ∧
      (∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K)) ∧
      Function.Injective (fun v : Fin n → ℤ => ∏ i, u i ^ v i) ∧
      Subgroup.closure (Set.range u) = (uA w₀ γ).comap ((ArtinGalois.Z.iK K 1).comp ArtinAllFieldsProofs.Z.X.gl1) := by
  let L : Submodule ℤ (Additive (𝓞 K)ˣ) := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup (gam w₀ γ))
  have htf : Module.IsTorsionFree ℤ L := Module.IsTorsionFree.of_smul_eq_zero fun c x hcx => by
    refine or_iff_not_imp_left.2 fun hc => Subtype.ext ?_
    refine congrArg Additive.ofMul (gam_torsion w₀ ht (v := Additive.toMul x.1) x.2 ?_)
    have : (Additive.toMul x.1) ^ c = 1 := by
      have := congrArg (fun z : L => Additive.toMul z.1) hcx
      simpa using this
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨c, hc, this⟩
  have : Module.Finite ℤ L := Module.IsNoetherian.finite ℤ L
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  obtain ⟨N, hN, hNp⟩ := gam_pow w₀ hm hγ
  have hr : Module.finrank ℤ L = Units.rank K := by
    have h0 : Module.finrank ℤ (Additive (𝓞 K)ˣ ⧸ L) = 0 := by
      rw [Module.finrank_eq_zero_iff]
      intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L x
      refine ⟨N, by exact_mod_cast hN, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show Additive.toMul ((N : ℤ) • v) ∈ gam w₀ γ
      simpa using hNp (Additive.toMul v)
    have := Submodule.finrank_quotient_add_finrank L
    rw [h0, zero_add, Units.finrank_eq] at this
    exact this
  let b := Module.finBasis ℤ L
  let u : Fin (Module.finrank ℤ L) → Kˣ := fun i => integerUnitsToFieldUnits K (Additive.toMul (b i).1)
  have hp : ∀ c : Fin (Module.finrank ℤ L) → ℤ,
      ∏ i, u i ^ c i = integerUnitsToFieldUnits K (Additive.toMul (∑ i, c i • b i : L).1) := fun c => by
    rw [Submodule.coe_sum, toMul_sum, map_prod]
    simp [u]
  refine ⟨_, u, hr, fun i => ⟨_, rfl⟩, fun c c' h => ?_, le_antisymm ?_ ?_⟩
  · simp only [hp] at h
    have h' : (∑ i, c i • b i) = ∑ i, c' i • b i :=
      Subtype.ext (Additive.toMul.injective (Units.map_injective RingOfIntegers.coe_injective h))
    have := congrArg b.equivFun h'
    rwa [← b.equivFun_symm_apply, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at this
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_comap_iff w₀ _).2 ⟨_, (b i).2, rfl⟩
  · intro k hk
    obtain ⟨v, hv, rfl⟩ := (mem_comap_iff w₀ _).1 hk
    let x : L := ⟨Additive.ofMul v, hv⟩
    have := hp (b.repr x)
    rw [b.sum_repr x] at this
    rw [show integerUnitsToFieldUnits K v = integerUnitsToFieldUnits K (Additive.toMul x.1) from rfl, ← this]
    exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

end ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
