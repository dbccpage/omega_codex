import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.LyingOver

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology

namespace GeneralLinearForms.LanglandsGroupStatements

theorem fac_pol {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a : Multiset ℂ) : A.charpoly = pol a ↔ A.charpoly.roots = a :=
  ⟨fun h => h ▸ Polynomial.roots_multiset_prod_X_sub_C a,
    fun h => h ▸ (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic IsAlgClosed.card_roots_eq_natDegree).symm⟩

theorem s_fac : St_fac := by
  intro unz abs fr K _ _ d r fin m hm
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  obtain ⟨P, hP⟩ := unz _ d r.toMonoidHom fin
  let u : GaloisGroup K →* unitaryGroup (Fin d) ℂ :=
    ((Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r.toMonoidHom)).codRestrict _ hP
  have uv : ∀ σ, (u σ).val = (P * r σ * P⁻¹).val := fun _ => rfl
  have u1 : ∀ σ, u σ = 1 ↔ r σ = 1 := fun σ => by
    rw [Subtype.ext_iff, uv]
    exact Units.val_eq_one.trans (by simp)
  have uc : ∀ σ, (u σ).val.charpoly = (r σ).val.charpoly := fun σ => by
    rw [uv, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  have o1 : r ⁻¹' (Set.range r \ {1})ᶜ ∈ 𝓝 (1 : GaloisGroup K) :=
    ((fin.subset Set.diff_subset).isClosed.isOpen_compl.preimage r.continuous).mem_nhds (by simp)
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K _ _).1
    (inter_mem o1 ((stabilizer_isOpen_of_isIntegral (K := K) ζ).mem_nhds (one_mem _)))
  have : NumberField E := NumberField.of_module_finite K E
  have : IsGalois K E := ⟨⟩
  have zE : ζ ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    exact fun σ h => (hE h).2
  let π : GaloisGroup K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have on : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective _
  have ker : π.ker ≤ u.ker := fun σ h => (u1 σ).2 (by
    rw [IntermediateField.restrictNormalHom_ker] at h
    simpa using (hE h).1)
  obtain ⟨r₀, h₀⟩ : ∃ r₀ : Gal(E/K) →* unitaryGroup (Fin d) ℂ, ∀ σ, r₀ (π σ) = u σ :=
    ⟨π.liftOfSurjective on ⟨u, ker⟩, fun σ => π.liftOfRightInverse_comp_apply _ _ ⟨u, ker⟩ σ⟩
  have cm : ∀ σ (x : 𝓞 E), algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) (π σ • x) = σ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) x := fun σ x =>
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ E (x : E))
  have dn : ∀ (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (Q : Pl E), Q.asIdeal = 𝔓.under (𝓞 E) → ∀ (n : ℕ) (σ : GaloisGroup K),
      (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ n ∈ 𝔓) → IsFr Q n (π σ) := fun 𝔓 Q e n σ h x => by
    rw [e, Ideal.under, Ideal.mem_comap, map_sub, map_pow, cm]
    exact h _
  have F := fr K E
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, r₀, ⟨⟨ζ, zE⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap E (AlgebraicClosure K)) hζ (algebraMap E _).injective⟩,
    fun N h g => ?_, fun v a h 𝔓 _ hv σ => ?_, F.unr.mono fun v un a h Q hQ g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨σ, rfl⟩ := on g
    rw [h₀, ← map_pow, u1, map_pow, h]
  · have e : (𝔓.under (𝓞 E)).under (𝓞 K) = v.asIdeal := by rw [Ideal.under_under, ← hv.over]
    let Q : Pl E := ⟨𝔓.under (𝓞 E), inferInstance, fun h0 => v.ne_bot (by rw [← e, h0, Ideal.under_bot])⟩
    have := h Q (HeightOneSpectrum.ext e) (π σ)
    rw [h₀, u1, uc, ← fac_pol] at this
    exact ⟨fun k => this.1 (dn 𝔓 Q rfl 1 σ (by simpa using k)), fun k => this.2 (dn 𝔓 Q rfl _ σ k)⟩
  · rw [un Q hQ g hg, map_one]
  · obtain ⟨𝔓, h1, h2⟩ := abs_over E (AlgebraicClosure K) Q
    have h3 : 𝔓.LiesOver v.asIdeal := ⟨by rw [← Ideal.under_under (B := 𝓞 E), ← h2.over, ← hQ]; rfl⟩
    obtain ⟨σ, hσ⟩ := (abs K v).2 𝔓 h1.isPrime h3
    rw [mul_inv_eq_one.1 (un Q hQ _ (F.div Q _ _ _ hg (dn 𝔓 Q h2.over _ σ hσ))), h₀, uc, ← fac_pol]
    exact (h 𝔓 h1.isPrime h3 σ).2 hσ

end GeneralLinearForms.LanglandsGroupStatements
