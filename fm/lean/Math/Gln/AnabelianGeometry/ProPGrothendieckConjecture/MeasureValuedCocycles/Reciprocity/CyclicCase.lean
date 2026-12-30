import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise IntermediateField

theorem exists_surjective_ker_eq_fixingSubgroup_rootsOfUnity (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (m : ℕ) (h0 : m ≠ 0) :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (ψ : (Ω ≃ₐ[K] Ω) →* B) (E : IntermediateField K Ω) (_ : FiniteDimensional K E),
      Function.Surjective ψ ∧ ψ.ker = E.fixingSubgroup ∧ ∀ g, ψ g = 1 ↔ ∀ z : Ω, z ^ m = 1 → g z = z := by
  have : NeZero m := ⟨h0⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  have h1 : ∀ g : Ω ≃ₐ[K] Ω, (hζ.autToPow K).rangeRestrict g = 1 ↔ g ζ = ζ := fun g => by
    rw [← Subtype.coe_inj, MonoidHom.coe_rangeRestrict, OneMemClass.coe_one]
    have hg := hζ.autToPow_spec K g
    have h2 := hζ.autToPow_spec K 1
    rw [map_one, AlgEquiv.one_apply] at h2
    refine ⟨fun h => by rw [← hg, h, h2], fun h => Units.ext (ZMod.val_injective m ?_)⟩
    exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [hg, h, h2])
  refine ⟨(hζ.autToPow K).range, inferInstance, inferInstance, (hζ.autToPow K).rangeRestrict, K⟮ζ⟯,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ), MonoidHom.rangeRestrict_surjective _, ?_, fun g => (h1 g).trans ⟨fun h z hz => ?_, fun h => h ζ hζ.pow_eq_one⟩⟩
  · ext g
    rw [MonoidHom.mem_ker, h1, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x hx => ?_, fun h => h ζ (IntermediateField.mem_adjoin_simple_self K ζ)⟩
    have : K⟮ζ⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      have : Subgroup.zpowers g ≤ MulAction.stabilizer (Ω ≃ₐ[K] Ω) ζ := Subgroup.zpowers_le.2 h
      exact fun a => this a.2
    exact this hx ⟨g, Subgroup.mem_zpowers g⟩
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, h]

theorem exists_subgroup_idealExtension_surjective {K C : Type} [Field K] [NumberField K] [CommGroup C] [Finite C] (m : ℕ) (e : Ideal (𝓞 K) → C) :
    ∃ (H : Subgroup C) (e' : Ideal (𝓞 K) → H), (∀ I, IsNonzeroCoprimeIdeal m I → (om e' I).1 = om e I) ∧ ∀ a, ∃ I, IsNonzeroCoprimeIdeal m I ∧ om e' I = a := by
  classical
  let H : Subgroup C :=
    { carrier := {x | ∃ I, IsNonzeroCoprimeIdeal m I ∧ om e I = x}
      one_mem' := ⟨⊤, idealCoprime_top m, idealExtension_top₂ e⟩
      mul_mem' := by
        rintro _ _ ⟨I, hI, rfl⟩ ⟨J, hJ, rfl⟩
        exact ⟨I * J, idealCoprime_mul_iff.2 ⟨hI, hJ⟩, idealExtension_mul₂ e hI.1 hJ.1⟩
      inv_mem' := by
        rintro _ ⟨I, hI, rfl⟩
        refine ⟨I ^ (Nat.card C - 1), idealCoprime_pow hI _, ?_⟩
        rw [idealExtension_pow, eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one'] }
  let e' : Ideal (𝓞 K) → H := fun q => if h : e q ∈ H then ⟨e q, h⟩ else 1
  have key : ∀ I, IsNonzeroCoprimeIdeal m I → (om e' I).1 = om e I := fun I hI => by
    have := idealExtension_map H.subtype e' I
    rw [Subgroup.subtype_apply] at this
    rw [← this]
    refine om_congr_of_isMaximal fun q hq hle => ?_
    have h : e q ∈ H := ⟨q, (idealCoprime_iff_notMem_of_isMaximal hq).2 ((idealCoprime_iff.1 hI).2 q hq hle), om_of_isMaximal e hq⟩
    simp only [e', dif_pos h, Subgroup.subtype_apply]
  refine ⟨H, e', key, fun a => ?_⟩
  obtain ⟨I, hI, h⟩ := a.2
  exact ⟨I, hI, Subtype.ext ((key I hI).trans h)⟩

theorem artin_map_kernel_of_lemmas : FrobeniusElementProperties → NormFrobeniusCompatibility → TotallyComplexAbelianGroupLemma → FiniteAbelianIdealExtensionLemma → FrobeniusGeneration → ArtinMapKernel := by
  intro hF hN hC hU hO K Ω _ _ _ _ _ _ A _ _ m c h0 hc hr
  obtain ⟨B, _, _, ψ, E, _, hs, hk, hψ⟩ := exists_surjective_ker_eq_fixingSubgroup_rootsOfUnity K Ω m h0
  have : NumberField E := NumberField.of_module_finite K E
  have : IsGalois K Ω := gal_isGalois K Ω
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  obtain ⟨d, hd, hdr⟩ := hC K Ω B m ψ h0 fun g hg => (hψ g).2 hg
  obtain ⟨H, e, he, ha⟩ := exists_subgroup_idealExtension_surjective m (fun q => (d q, c q))
  have he' : ∀ I, IsNonzeroCoprimeIdeal m I → (om e I).1 = (om d I, om c I) := fun I hI => by
    rw [he I hI]
    exact Prod.ext (idealExtension_map (MonoidHom.fst B A) _ I).symm (idealExtension_map (MonoidHom.snd B A) _ I).symm
  have hmem : ∀ (g : Ω ≃ₐ[K] Ω) (q : Ideal (𝓞 Ω)), q.IsMaximal → (m : 𝓞 Ω) ∉ q → IsFrobeniusElementAt g q →
      (ψ g, c (q.comap (algebraMap (𝓞 K) (𝓞 Ω)))) ∈ H := fun g q hq hm hg => by
    have hv : (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    have := he' _ ((idealCoprime_iff_notMem_of_isMaximal hv).2 (by simpa [Ideal.mem_comap] using hm))
    rw [om_of_isMaximal d hv, om_of_isMaximal c hv, hd g q hq hm hg] at this
    exact this ▸ (om e _).2
  have hle : Nat.card H ≤ Module.finrank K E := by
    refine hU K E H m e h0 (fun ν hν h => Subtype.ext ?_) ha fun Q hQ hm => Subtype.ext ?_
    · rw [he' _ (idealCoprime_span_of_dvd_sub_one hν h), hdr ν hν h, hc ν hν h]; rfl
    · obtain ⟨q, hq, rfl⟩ := gal_over E Ω Q
      have hm' : (m : 𝓞 Ω) ∉ q := by simpa [Ideal.mem_comap] using hm
      obtain ⟨φ, hφ⟩ := (hF K Ω).1 q hq
      obtain ⟨g, hg⟩ := (hF E Ω).1 q hq
      have h1 := (hN K Ω E B m ψ d hd).1 g q hq hm' hg
      have h2 : ψ (rs E g) = 1 := by
        rw [← MonoidHom.mem_ker, hk, ← range_galoisRestrictScalars]; exact ⟨g, rfl⟩
      have h3 := hr φ q hq hm' hφ
      have h4 := hd φ q hq hm' hφ
      set v := q.comap (algebraMap (𝓞 K) (𝓞 Ω)) with hv
      set Q := q.comap (algebraMap (𝓞 E) (𝓞 Ω)) with hQ'
      have hvm : v.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
      have : Q.LiesOver v := ⟨by ext a; exact Iff.rfl⟩
      obtain ⟨f, hf⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q v
      have hcp : IsNonzeroCoprimeIdeal m v := (idealCoprime_iff_notMem_of_isMaximal hvm).2 (by simpa [hv, Ideal.mem_comap] using hm')
      simp only [hf, idealExtension_pow, om_of_isMaximal d hvm, MonoidHom.comp_apply, h2] at h1
      rw [hf, he' _ (idealCoprime_pow hcp f), idealExtension_pow, idealExtension_pow, om_of_isMaximal d hvm, om_of_isMaximal c hvm, h1, h3 f ((hψ _).1 (by rw [map_pow, ← h4, h1]))]
      rfl
  let π : H →* B := (MonoidHom.fst B A).comp H.subtype
  have hsurj : Function.Surjective π := by
    have hT := hO K Ω (π.range.comap ψ) m h0
      (Subgroup.isOpen_mono (H₁ := ψ.ker) (fun g hg => by rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg]; exact one_mem _)
        (hk ▸ IntermediateField.fixingSubgroup_isOpen E))
      fun g q hq hm hg => ⟨⟨_, hmem g q hq hm hg⟩, rfl⟩
    intro b
    obtain ⟨g, rfl⟩ := hs b
    have : g ∈ π.range.comap ψ := hT ▸ Subgroup.mem_top g
    exact this
  have hB : Module.finrank K E = Nat.card B := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, ← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
  have hbij : Function.Bijective π := hsurj.bijective_of_nat_card_le (hB ▸ hle)
  let ε := MulEquiv.ofBijective π hbij
  refine ⟨((MonoidHom.snd B A).comp H.subtype).comp (ε.symm.toMonoidHom.comp ψ), fun g q hq hm hg => ?_, fun g hg => ?_⟩
  · have : ε.symm (ψ g) = ⟨_, hmem g q hq hm hg⟩ := ε.symm_apply_eq.2 rfl
    show _ = ((ε.symm (ψ g) : H) : B × A).2
    rw [this]
  · simp only [MonoidHom.comp_apply, (hψ g).2 hg, map_one]
end ProPGrothendieck.MeasureValuedCocycles
