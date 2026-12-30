import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.CocycleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.CentralEmbeddingProblems

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
variable {p : ℕ} [Fact p.Prime]
theorem normal_and_relIndex_zpowers_sup_eq_prime {G : Type} [Group G] {N : Subgroup G} {σ : G} (h : σ ∈ Subgroup.normalizer (N : Set G)) (h1 : σ ∉ N) (h2 : σ ^ p ∈ N) :
    (N.subgroupOf (Subgroup.zpowers σ ⊔ N)).Normal ∧ N.relIndex (Subgroup.zpowers σ ⊔ N) = p := by
  have n := Subgroup.normal_subgroupOf_of_le_normalizer (sup_le (Subgroup.zpowers_le_of_mem h) Subgroup.le_normalizer)
  let s : ↥(Subgroup.zpowers σ ⊔ N) := ⟨σ, Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)⟩
  refine ⟨n, (orderOf_eq_card_of_forall_mem_zpowers (g := QuotientGroup.mk' (N.subgroupOf _) s) ((QuotientGroup.mk'_surjective _).forall.2 fun ⟨x, o⟩ => ?_)).symm.trans
    (orderOf_eq_prime ((QuotientGroup.eq_one_iff (s ^ p)).2 h2) (mt (QuotientGroup.eq_one_iff s).1 h1))⟩
  obtain ⟨i, n, m, rfl⟩ := (hc_mem_sup h x).1 o
  exact ⟨i, QuotientGroup.eq.2 (show (σ ^ i)⁻¹ * (σ ^ i * n) ∈ N by simpa using m)⟩
theorem exists_twoCocycle_eq_coboundary_of_norm {M E : Type} [Field M] [Field E] [Algebra M E] [FiniteDimensional M E] (hG : IsPGroup p (E ≃ₐ[M] E)) (c : (E ≃ₐ[M] E) → (E ≃ₐ[M] E) → E) (hc0 : ∀ σ τ, c σ τ ≠ 0)
    (hc : ∀ σ τ υ, c σ τ * c (σ * τ) υ = σ (c τ υ) * c σ (τ * υ)) (hN : ∀ (N : Subgroup (E ≃ₐ[M] E)) σ, σ ∈ Subgroup.normalizer (N : Set (E ≃ₐ[M] E)) → σ ∉ N → σ ^ p ∈ N → ∀ a : Eˣ,
      (∀ n ∈ N, n • a = a) → σ • a = a → ∃ β : Eˣ, (∀ n ∈ N, n • β = β) ∧ ∏ i ∈ Finset.range p, σ ^ i • β = a) : ∃ b : (E ≃ₐ[M] E) → E, (∀ σ, b σ ≠ 0) ∧ ∀ σ τ, c σ τ * b (σ * τ) = b σ * σ (b τ) := by
  let c' : hc_Coc (E ≃ₐ[M] E) Eˣ := ⟨fun σ τ => Units.mk0 (c σ τ) (hc0 σ τ), fun σ τ υ => Units.ext (hc σ τ υ)⟩
  obtain ⟨s, hs1, hs2⟩ := hc_split hG (hc_ext c') hilbert90_subgroup hN
  refine ⟨fun σ => ((s σ).a⁻¹ : Eˣ), fun σ => Units.ne_zero _, fun σ τ => ?_⟩
  have h1 : ∀ x, (s x).g = x := hs1
  have h2 : (s (σ * τ)).a = (s σ).a * σ • (s τ).a * c'.1 σ τ := by rw [hs2, hc_mul_a, h1, h1]
  have h3 : c'.1 σ τ * (s (σ * τ)).a⁻¹ = (s σ).a⁻¹ * σ • (s τ).a⁻¹ := by
    rw [h2, smul_inv', mul_inv, mul_comm, inv_mul_cancel_right, mul_inv]
  exact congrArg Units.val h3
theorem projective_galois_of_norm_surjective {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] [IsGalois M Ω] [IsAlgClosed Ω] {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (hN : ∀ (N : Subgroup (Ω ≃ₐ[M] Ω)) σ, IsOpen (N : Set (Ω ≃ₐ[M] Ω)) → σ ∈ Subgroup.normalizer (N : Set (Ω ≃ₐ[M] Ω)) → σ ∉ N → σ ^ p ∈ N → ∀ a : Ω, (∀ n ∈ N, n a = a) → σ a = a →
      ∃ x, (∀ n ∈ N, n x = x) ∧ ∏ i ∈ Finset.range p, (σ ^ i) x = a) : AbsoluteGrothendieck.PuncturedLineInertia.Proj p (Ω ≃ₐ[M] Ω) := by
  intro P Q _ _ q ⟨_, hP, hq, hc, hcard⟩ t ht
  have hp : p.Prime := Fact.out
  obtain ⟨e, he1, he2, he3⟩ : ∃ e : q.ker →* M, Function.Injective e ∧ (∀ x, e x ^ p = 1) ∧ ∀ w : Ω, w ^ p = 1 → ∃ x, algebraMap M Ω (e x) = w := by
    let ψ : q.ker ≃* rootsOfUnity p M := mulEquivOfPrimeCardEq hcard hζ.card_rootsOfUnity
    refine ⟨((Units.coeHom M).comp (rootsOfUnity p M).subtype).comp ψ.toMonoidHom, (Units.val_injective.comp Subtype.val_injective).comp ψ.injective, fun x => ?_, fun w hw => ?_⟩
    · rw [← map_pow, show x ^ p = 1 from hcard ▸ pow_card_eq_one', map_one]
    · obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (algebraMap M Ω).injective).eq_pow_of_pow_eq_one hw
      exact ⟨ψ.symm (rootsOfUnity.mkOfPowEq (ζ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])), by simp⟩
  obtain ⟨E, _, _, t', ht1, ht2⟩ := hc_fin t ht
  obtain ⟨s, a, hs, ha, haa⟩ := hc_fac q hq hc
  have he0 : ∀ x, e x ≠ 0 := fun x h => by simpa [h, hp.ne_zero] using he2 x
  let ρ := AlgEquiv.restrictNormalHom (F := M) (K₁ := Ω) E
  have hρ : ∀ (γ : Ω ≃ₐ[M] Ω) (y : E), ((ρ γ y : E) : Ω) = γ y := fun γ y => AlgEquiv.restrictNormalHom_apply E γ y
  obtain ⟨b, hb0, hb⟩ : ∃ b : (E ≃ₐ[M] E) → E, (∀ σ, b σ ≠ 0) ∧ ∀ σ τ, algebraMap M E (e (a (t' σ) (t' τ))) * b (σ * τ) = b σ * σ (b τ) := by
    have su : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective Ω
    exact exists_twoCocycle_eq_coboundary_of_norm ((hP.of_surjective q hq).of_injective t' ht1) (fun σ τ => algebraMap M E (e (a (t' σ) (t' τ)))) (fun σ τ => (map_ne_zero _).mpr (he0 _)) (fun σ τ υ => by
      rw [AlgEquiv.commutes, ← map_mul, ← map_mul, ← map_mul, ← map_mul, map_mul t', map_mul t', haa]) fun N => su.forall.2 fun σ a1 a2 a3 a a4 a5 => by
      have l : E.fixingSubgroup ≤ N.comap ρ := E.restrictNormalHom_ker.ge.trans (Subgroup.ker_le_comap _ _)
      obtain ⟨x, x1, x2⟩ := hN (N.comap ρ) σ (Subgroup.isOpen_mono l E.fixingSubgroup_isOpen) (Subgroup.le_normalizer_comap ρ a1) a2 (by simpa using a3) a.1
        (fun n i => (hρ _ _).symm.trans (congrArg (·.1.1) (a4 _ i))) ((hρ _ _).symm.trans (congrArg (·.1.1) a5))
      obtain ⟨x, rfl⟩ : ∃ y : E, y.1 = x := ⟨⟨x, InfiniteGalois.fixedField_fixingSubgroup E ▸ fun g => x1 g (l g.2)⟩, rfl⟩
      have x0 : x ≠ 0 := fun o => a.ne_zero (Subtype.ext (x2.symm.trans (Finset.prod_eq_zero (Finset.mem_range.2 hp.pos) (by simp [o]))))
      refine ⟨.mk0 x x0, su.forall.2 fun n i => Units.ext (Subtype.ext ((hρ _ _).trans (x1 n i))), Units.ext (Subtype.ext (Eq.trans ?_ x2))⟩
      rw [Units.coe_prod, SubmonoidClass.coe_finsetProd]
      exact Finset.prod_congr rfl fun i _ => by rw [← map_pow]; exact hρ _ _
  obtain ⟨x, hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (fun σ : E ≃ₐ[M] E => Units.mk0 (b σ ^ p) (pow_ne_zero p (hb0 σ))) (fun σ τ => Units.ext (by
      show b (σ * τ) ^ p = σ (b τ ^ p) * b σ ^ p
      rw [map_pow, ← mul_pow, mul_comm, ← hb, mul_pow, ← map_pow, he2, map_one, one_mul]))
  have hx' : ∀ σ : E ≃ₐ[M] E, σ x = b σ ^ p * x := fun σ =>
    congrArg Units.val (div_eq_iff_eq_mul.mp (hx σ))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x : E) : Ω) hp.pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hr
    exact x.ne_zero (Subtype.ext hr.symm)
  let B : (Ω ≃ₐ[M] Ω) → Ω := fun γ => (b (ρ γ) : E)
  have hB0 : ∀ γ, B γ ≠ 0 := fun γ h => hb0 _ (Subtype.ext h)
  have hB : ∀ γ δ, algebraMap M _ (e (a (t γ) (t δ))) * B (γ * δ) = B γ * γ (B δ) := fun γ δ => by
    have h := congrArg (Subtype.val : E → Ω) (hb (ρ γ) (ρ δ))
    rw [← map_mul, ht2, ht2, MulMemClass.coe_mul, MulMemClass.coe_mul, hρ] at h
    exact h
  have hw : ∀ γ : Ω ≃ₐ[M] Ω, (γ r / (r * B γ)) ^ p = 1 := fun γ => by
    have h := congrArg (Subtype.val : E → Ω) (hx' (ρ γ))
    rw [hρ, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hr, map_pow, ← mul_pow, mul_comm] at h
    rw [div_pow, h]
    exact div_self (pow_ne_zero p (mul_ne_zero hr0 (hB0 γ)))
  choose u hu using fun γ => he3 _ (hw γ)
  have hinj := (algebraMap M Ω).injective.comp he1
  have huu : ∀ γ δ, u (γ * δ) = u γ * u δ * a (t γ) (t δ) := fun γ δ => by
    apply hinj
    have h1 : algebraMap M Ω (e (u δ)) = γ (δ r) / (γ r * γ (B δ)) := by
      rw [← γ.commutes, hu, map_div₀, map_mul]
    have h2 : γ (B δ) = algebraMap M _ (e (a (t γ) (t δ))) * B (γ * δ) / B γ := by
      rw [hB, mul_div_cancel_left₀ _ (hB0 γ)]
    have h3 : algebraMap M Ω (e (a (t γ) (t δ))) ≠ 0 := (map_ne_zero _).mpr (he0 _)
    have h4 : γ r ≠ 0 := (map_ne_zero _).mpr hr0
    have h5 := hB0 γ
    have h6 := hB0 (γ * δ)
    simp only [Function.comp_apply, map_mul]
    rw [h1, h2, hu, hu, AlgEquiv.mul_apply]
    field_simp
  refine ⟨MonoidHom.mk' (fun γ => (u γ : P) * s (t γ)) fun γ δ => ?_, ?_, fun γ => ?_⟩
  · have h1 := Subgroup.mem_center_iff.mp (hc (u δ).2) (s (t γ))
    rw [huu, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, ← ha, mul_assoc, mul_assoc,
      ← mul_assoc (s (t γ)), h1, mul_assoc]
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
    have h1 : IsOpen ((fun δ : Ω ≃ₐ[M] Ω => γ⁻¹ * δ) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[M] Ω) r : Set _)) :=
      (stabilizer_isOpen_of_isIntegral r).preimage (continuous_const.mul continuous_id)
    filter_upwards [ht.eventually_eq γ, h1.mem_nhds (x := γ) (by simp)] with δ h2 h3
    have h4 : δ r = γ r := γ.symm_apply_eq.mp h3
    have h5 : ρ δ = ρ γ := ht1 (by rw [ht2, ht2, h2])
    have h6 : u δ = u γ := hinj (by
      show algebraMap M _ (e (u δ)) = algebraMap M _ (e (u γ))
      rw [hu, hu, h4]
      simp only [B, h5])
    show (u δ : P) * s (t δ) = u γ * s (t γ)
    rw [h6, h2]
  · show q ((u γ : P) * s (t γ)) = t γ
    rw [map_mul, hs, (u γ).2, one_mul]
theorem inertiaProjective_of_normSurjective (l1 : L1) (ns : NormSurjective) : InertiaProjective := by
  intro p hp G o l
  let M := IntermediateField.fixedField (G ⊓ PadicInertiaSubgroup₂ p)
  have e : M.fixingSubgroup = G ⊓ PadicInertiaSubgroup₂ p := InfiniteGalois.fixingSubgroup_fixedField ⟨G ⊓ PadicInertiaSubgroup₂ p, (G.isClosed_of_isOpen o).inter ((l1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (.inl (.inl rfl))).2⟩
  let ε := M.fixingSubgroupEquiv
  let φ := M.fixingSubgroup.subtype.comp ε.symm.toMonoidHom
  have cφ : Continuous φ := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun t z => RestrictedRamification.eventually_algEquiv_apply_eq₃ t z
  have iφ : Function.Injective φ := Subtype.val_injective.comp ε.symm.injective
  have cε : Continuous ε := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun t z => (continuous_subtype_val.tendsto t).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ t.1 z)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have k := projective_galois_of_norm_surjective (M := M) (Ω := Qb p) (ζ := ⟨ζ, fun g => (mem_fixingSubgroup_iff _).1 (l g.2.1) ζ z.1⟩) (.of_map_of_injective (f := algebraMap M (Qb p)) z (algebraMap M (Qb p)).injective)
    fun N σ oN a1 a2 a3 a a4 a5 => by
      obtain ⟨O, oO, w⟩ := (cφ.isClosedEmbedding iφ).isInducing.isOpen_iff.1 oN
      obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oO.inter o) ⟨map_one φ ▸ w.ge N.one_mem, G.one_mem⟩
      have r : ∀ g, φ g ∈ G ⊓ PadicInertiaSubgroup₂ p := fun g => e.le (ε.symm g).2
      have t : ∀ H, N.map φ ≤ H → H ≤ G ⊓ PadicInertiaSubgroup₂ p → (H ⊔ V.toSubgroup) ⊓ PadicInertiaSubgroup₂ p = H := fun H h1 h2 => le_antisymm (fun x ⟨i, j⟩ => by
        obtain ⟨y, m, u, n, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 i
        have : φ (ε ⟨u, e.ge ⟨(v n).2, ((PadicInertiaSubgroup₂ p).mul_mem_cancel_left (h2 m).2).1 j⟩⟩) = u := congrArg Subtype.val (ε.symm_apply_apply _)
        exact mul_mem m (h1 ⟨_, w.le (show φ _ ∈ O from this.symm ▸ (v n).1), this⟩)) (le_inf le_sup_left (h2.trans inf_le_right))
      have l1 : N.map φ ≤ G ⊓ PadicInertiaSubgroup₂ p := Subgroup.map_le_iff_le_comap.2 fun g _ => r g
      have n2 : φ σ ∉ N.map φ := mt (Subgroup.mem_map_iff_mem iφ).1 a2
      have ix := normal_and_relIndex_zpowers_sup_eq_prime (Subgroup.le_normalizer_map φ ⟨σ, a1, rfl⟩) n2 ⟨_, a3, map_pow φ σ p⟩
      have := ns p (Subgroup.zpowers (φ σ) ⊔ N.map φ ⊔ V.toSubgroup) (Subgroup.isOpen_mono le_sup_right V.isOpen) (N.map φ ⊔ V.toSubgroup) (sup_le_sup_right le_sup_right _)
        (Subgroup.isOpen_mono le_sup_right V.isOpen) (φ σ)
      rw [t _ le_sup_right (sup_le (Subgroup.zpowers_le_of_mem (r σ)) l1), t _ le_rfl l1] at this
      obtain ⟨x, x1, x2⟩ := this (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (fun i => n2 ((t _ le_rfl l1).le ⟨i, (r σ).2⟩)) ix.1 ix.2 a
        (show _ ≤ MulAction.stabilizer _ a from sup_le (Subgroup.zpowers_le_of_mem a5) (Subgroup.map_le_iff_le_comap.2 a4))
      exact ⟨x, fun n i => x1 _ ⟨n, i, rfl⟩, Eq.trans (Finset.prod_congr rfl fun i _ => by rw [← map_pow]; rfl) x2⟩
  rw [← e]
  intro P Q _ _ q c t ht
  obtain ⟨s, s1, s2⟩ := k P Q q c (t.comp ε.symm.toMonoidHom) (ht.comp_continuous (cφ.subtype_mk _))
  exact ⟨s.comp ε.toMonoidHom, s1.comp_continuous cε, fun y => (s2 _).trans (congrArg t (ε.symm_apply_apply y))⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
