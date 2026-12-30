import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter Topology
open scoped Pointwise
theorem wp_eventually_prime_pow_smul_eq_zero {p : ℕ} [Fact p.Prime] (w : PadicQuotientModule p) : ∀ᶠ n in atTop, p ^ n • w = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x).norm.eventually_le_const (u := 1) (by simp)] with n o
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨_, o⟩, by simp; rfl⟩)
theorem lf_of (hMB : DecompositionGroupsMeetPrimeToP ∧ CompletionsNoCyclicDegreeP ∧ ClosedFieldProperties ∧ LocalPowersAndCharacters ∧ ReciprocityAllExponents ∧ CharacterExistenceAllPowers ∧ LocalCompatibilityAllPowers ∧ TransferIsIdealExtension ∧ ChoiceOfBaseField) (km : KummerRootsAndCocycles) : LF := by
  rintro p m hp K M N _ _ _ _ _ _ _ _ _ _ p2 pm m0 cs pw U - y H ⟨s, V, -, e⟩ c hc
  obtain ⟨-, -, -, k1, ι, i1, i2, i3, k2⟩ := km p m K M N p2 pm m0 cs
  have ck := (hMB.2.2.1 p m K M N p2 pm m0 cs).2.1
  have : IsGalois K N := IsAlgClosure.isGalois K N
  have := IsGalois.tower_top_of_isGalois K M N
  have : IsAlgClosed N := IsAlgClosure.isAlgClosed K
  have cl : IsClosed (H : Set (M ≃ₐ[K] M)) := e ▸ V.isClosed.inter (isClosed_stabilizer_ideal K M y)
  have := isCompact_iff_compactSpace.1 cl.isCompact
  obtain ⟨n, o⟩ := (hc.1.range_finite.eventually_all.2 fun w _ => wp_eventually_prime_pow_smul_eq_zero w).exists
  obtain ⟨F, _, ν, I, b, -, ⟨cp, J, k, h1, h2⟩, h3, h4⟩ := k2 H cl c hc n (funext fun u => o _ ⟨u, rfl⟩)
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), eq_comm, FaithfulSMul.algebraMap_eq_zero_iff] at h3
    rw [h3, Set.singleton_zero, Ideal.span_zero, eq_comm, Ideal.mul_eq_bot] at h1
    exact h1.elim cp.1 fun z => pow_ne_zero k (Nat.cast_ne_zero.2 m0) (z.le h2)
  have := s.1
  obtain ⟨w, a, rfl⟩ := exists_isMaximal_comap_eq M N y
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M N b) hp.out.pos
  let x' : 𝓞 N := ⟨x, IsIntegral.of_pow hp.out.pos (hx ▸ (algebraMap _ (𝓞 N) b).isIntegral_coe)⟩
  obtain ⟨x0, fx⟩ := k1 w x' 1 a (pw _ s) (by
    rw [pow_one, show x' ^ p = algebraMap _ _ b from RingOfIntegers.ext hx]
    exact ⟨(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 b0, fun g _ => RingOfIntegers.ext (g.commutes _)⟩)
  replace x0 : x ≠ 0 := fun z => x0 (RingOfIntegers.ext z)
  let r : (N ≃ₐ[K] N) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have hr γ z : algebraMap M N (r γ z) = γ (algebraMap M N z) := γ.restrictNormal_commutes M z
  have cr : Continuous r := continuous_algEquiv_of_eventually_eq₂ _ fun t z => (eventually_algEquiv_apply_eq₃ t (algebraMap M N z)).mono fun s h => (algebraMap M N).injective (by rw [hr, hr, h])
  let D := stabilizer (N ≃ₐ[K] N) w ⊓ H.comap r
  let q : D →* H := (r.comp D.subtype).codRestrict H fun γ => γ.2.2
  have sj : Function.Surjective q := fun g => by
    obtain ⟨t, b⟩ := exists_eq_smul_of_comap_eq M N (g.1.liftNormal N • w) w ((comap_smul_algebraMap (g.1.liftNormal_commutes N) w).trans (e.le g.2).2)
    have : r (t.restrictScalars K * g.1.liftNormal N) = g := AlgEquiv.ext fun z => (algebraMap M N).injective ((hr _ _).trans ((congrArg t (g.1.liftNormal_commutes N z)).trans (t.commutes _)))
    exact ⟨⟨t.restrictScalars K * g.1.liftNormal N, (mul_smul _ _ _).trans b.symm, Subgroup.mem_comap.2 (by rw [this]; exact g.2)⟩, Subtype.ext this⟩
  let j : Multiplicative (PadicQuotientModule p) →* N := ((algebraMap M N).comp (algebraMap (𝓞 M) M)).toMonoidHom.comp ι
  have ij : ∀ {s t}, j (ofAdd s) * x = j (ofAdd t) * x → s = t := fun h => i1 (RingOfIntegers.ext ((algebraMap M N).injective (mul_right_cancel₀ x0 h)))
  have pw (γ : D) : (γ.1 x / x) ^ p = j (ofAdd (c (q γ))) := by
    rw [div_pow, ← map_pow, hx, ← hr, div_eq_iff (hx ▸ pow_ne_zero p x0)]
    exact (congrArg (fun z : 𝓞 M => algebraMap M N z) (h4 (q γ))).trans (by simp [j])
  have ex (u : H) : ∃ t, ∀ γ, q γ = u → γ.1 x = j (ofAdd t) * x := by
    obtain ⟨γ, rfl⟩ := sj u
    have z : (γ.1 x / x) ^ p ^ (n + 1) = 1 := by rw [pow_succ', pow_mul, pw, ← map_pow, ← ofAdd_nsmul, o _ ⟨_, rfl⟩, ofAdd_zero, map_one]
    obtain ⟨ζ, h⟩ := ck _ _ z
    rw [← h, ← map_pow, map_eq_one_iff _ (algebraMap M N).injective] at z
    obtain ⟨t, ht⟩ := i2 ⟨ζ, IsIntegral.of_pow (pow_pos hp.out.pos _) (z ▸ isIntegral_one)⟩ (n + 1) (RingOfIntegers.ext z)
    refine ⟨t.toAdd, fun γ' l => ?_⟩
    rw [show j (ofAdd t.toAdd) = γ.1 x / x from (congrArg (fun z : 𝓞 M => algebraMap M N z) ht).trans h, div_mul_cancel₀ _ x0]
    have := fx { (γ⁻¹ * γ').1 with commutes' := fun z => (hr _ z).symm.trans (by rw [show r (γ⁻¹ * γ').1 = (q (γ⁻¹ * γ')).1 from rfl, map_mul, map_inv, l, inv_mul_cancel]; rfl) } (γ⁻¹ * γ').2.1
    exact γ.1.symm_apply_eq.1 (congrArg (fun z : 𝓞 N => (z : N)) this)
  choose c' h using ex
  refine ⟨c', ⟨fun S => ?_, fun u v => ?_⟩, funext fun u => ?_⟩
  · have : CompactSpace D := isCompact_iff_compactSpace.1 ((isClosed_stabilizer_ideal K N w).inter (cl.preimage cr)).isCompact
    refine (IsQuotientMap.of_surjective_continuous sj ((cr.comp continuous_subtype_val).subtype_mk _)).isOpen_preimage.1 ?_
    exact (IsLocallyConstant.iff_eventually_eq (c' ∘ q)).2 (fun γ => ((continuous_subtype_val.tendsto γ).eventually (eventually_algEquiv_apply_eq₃ γ.1 x)).mono fun δ l => ij ((h _ δ rfl).symm.trans (l.trans (h _ γ rfl)))) S
  · obtain ⟨γ, rfl⟩ := sj u
    obtain ⟨δ, rfl⟩ := sj v
    refine ij ((h _ _ (map_mul q γ δ)).symm.trans ?_)
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h _ δ rfl, map_mul, h _ γ rfl, ofAdd_add, map_mul, mul_left_comm, mul_assoc]
    exact congrArg (fun z => _ * (z * x)) ((hr _ _).symm.trans (congrArg (fun z : 𝓞 M => algebraMap M N z) (i3 (q γ) (c' (q δ)))))
  · obtain ⟨γ, rfl⟩ := sj u
    refine ij (congrArg (· * x) ?_)
    rw [← pw, h _ γ rfl, mul_div_cancel_right₀ _ x0, ← map_pow]
    rfl
end ProPGrothendieck.RestrictedRamification.B
