import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.PurityKummerExtension
theorem eig {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] (T : V →ₗ[k] V) (W : Submodule k V) (hW : ∀ v ∈ W, T v ∈ W) (n : ℕ) :
    ∀ p : k[X], p.natDegree = n → p ≠ 0 → ∀ v ∈ W, v ≠ 0 → aeval T p v = 0 → ∃ μ, ∃ w ∈ W, p.IsRoot μ ∧ w ≠ 0 ∧ T w = μ • w := by
  induction n with
  | zero =>
    intro p h hp v _ hv e
    rw [eq_C_of_natDegree_eq_zero h] at e hp
    simp [hv] at e; simp [e] at hp
  | succ n ih =>
    intro p h hp v hW' hv e
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    by_cases h1 : T v = μ • v
    · exact ⟨μ, v, hW', hμ, hv, h1⟩
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hμ
    have hq := right_ne_zero_of_mul hp
    rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at h
    obtain ⟨ν, w, a, b, c⟩ := ih q (by omega) hq (T v - μ • v) (W.sub_mem (hW v hW') (W.smul_mem _ hW')) (sub_ne_zero.2 h1) (by
      rw [mul_comm, map_mul] at e; simpa using e)
    exact ⟨ν, w, a, root_mul_left_of_isRoot _ b, c⟩
theorem grp {G Q : Type} [Group G] [Group Q] [Finite Q] {l : ℕ} [hl : Fact l.Prime] (hQ : IsPGroup l Q) (φ : G →* Q) (g : G) (hg : φ g ≠ 1) :
    ∃ (N : Subgroup G) (σ : G), N.Normal ∧ φ.ker ≤ N ∧ σ ∉ N ∧ σ ^ l ∈ N ∧ ∀ h, ∃ i : ℕ, (σ ^ i)⁻¹ * h ∈ N := by
  have : Nontrivial φ.range := ⟨⟨φ g, g, rfl⟩, 1, fun h => hg (congrArg Subtype.val h)⟩
  obtain ⟨n, hn, hc⟩ := (hQ.to_subgroup φ.range).nontrivial_iff_card.1 this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := φ.range) l (n := n) (hc ▸ pow_dvd_pow _ (by omega))
  have hi : K.index = l := by
    have := K.card_mul_index
    rw [hK, hc, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.1.pos _) this
  have : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hc, hl.1.pow_minFac (by omega)])
  have h2 : (K.comap φ.rangeRestrict).index = l := by rw [K.index_comap_of_surjective φ.rangeRestrict_surjective, hi]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ K.comap φ.rangeRestrict := by
    by_contra! h
    rw [(Subgroup.eq_top_iff' _).2 h, Subgroup.index_top] at h2
    exact hl.1.one_lt.ne h2
  refine ⟨K.comap φ.rangeRestrict, σ, inferInstance, fun x hx => ?_, hσ, h2 ▸ Subgroup.pow_index_mem _ _, fun h => ?_⟩
  · rw [Subgroup.mem_comap, show φ.rangeRestrict x = 1 from Subtype.ext hx]; exact one_mem _
  · obtain ⟨i, hi⟩ := mem_powers_of_prime_card (G := G ⧸ K.comap φ.rangeRestrict) h2 (g := σ) (g' := h) (fun e => hσ ((QuotientGroup.eq_one_iff _).1 e))
    exact ⟨i, QuotientGroup.eq.1 hi⟩
variable {C Ω : Type} [CommRing C] [IsDomain C] [Field Ω] [IsAlgClosed Ω] [Algebra C Ω] [FaithfulSMul C Ω] [Algebra.IsAlgebraic C Ω]
theorem gal : ∃ (P : Type) (_ : Field P) (_ : Algebra P Ω) (_ : Algebra C P) (_ : IsScalarTower C P Ω) (q : ℕ) (_ : ExpChar Ω q), IsGalois P Ω ∧
    ∀ x : P, ∃ (n : ℕ) (c c' : C), c ≠ 0 ∧ algebraMap P Ω x ^ q ^ n * algebraMap C Ω c = algebraMap C Ω c' := by
  letI := FractionRing.liftAlgebra C Ω
  have := FractionRing.isScalarTower_liftAlgebra C Ω
  have : Algebra.IsAlgebraic (FractionRing C) Ω := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective C _)
  have : IsAlgClosure (FractionRing C) Ω := ⟨inferInstance, inferInstance⟩
  have := ringExpChar.expChar (FractionRing C)
  refine ⟨perfectClosure (FractionRing C) Ω, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, ringExpChar (FractionRing C),
    expChar_of_injective_algebraMap (algebraMap (FractionRing C) Ω).injective _, SpecializationValuationComparison.gal, fun x => ?_⟩
  obtain ⟨n, z, hz⟩ := SpecializationValuationComparison.perf x
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors C) z
  refine ⟨n, b, a, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have := congrArg (algebraMap _ Ω) h
  rwa [map_mul, hz, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
theorem exists_kummer_generator₄ (k : Type) [Field k] [IsAlgClosed k] [Algebra k C] {Q : Type} [Group Q] [Finite Q] {l : ℕ} [hl : Fact l.Prime] (hk : (l : k) ≠ 0) (hQ : IsPGroup l Q)
    (φ : (Ω ≃ₐ[C] Ω) →* Q) (T : Finset Ω) (hT : ∀ h, (∀ t ∈ T, h t = t) → φ h = 1) (g) (hg : φ g ≠ 1) :
    ∃ (y : Ω) (f : C) (σ : Ω ≃ₐ[C] Ω), y ^ l = algebraMap C Ω f ∧ σ y ≠ y ∧ ∀ h, φ h = 1 → h y = y := by
  obtain ⟨N, σ, hN, hker, h1, h2, h3⟩ := grp hQ φ g hg
  obtain ⟨P, _, _, _, _, q, _, _, hP⟩ := gal (C := C) (Ω := Ω)
  have inj := FaithfulSMul.algebraMap_injective C Ω
  have fr : ∀ (n : ℕ) (a b : Ω), a ^ q ^ n = b ^ q ^ n → a = b := fun n a b h => (iterateFrobenius Ω q n).injective h
  let r : (Ω ≃ₐ[P] Ω) →* (Ω ≃ₐ[C] Ω) := MonoidHom.mk' (fun h => h.restrictScalars C) fun _ _ => rfl
  have hr : Function.Surjective r := fun h => ⟨AlgEquiv.ofRingEquiv (f := h.toRingEquiv) fun x => by
    obtain ⟨n, c, c', hc, e⟩ := hP x
    have := congrArg h e
    rw [map_mul, h.commutes, h.commutes, ← e, mul_left_inj' ((map_ne_zero_iff _ inj).2 hc), map_pow] at this
    exact fr n _ _ this, rfl⟩
  obtain ⟨x, hx, hx'⟩ : ∃ x, (∀ h ∈ N, h x = x) ∧ σ x ≠ x := by
    obtain ⟨σ, rfl⟩ := hr σ
    have ho : IsOpen (N.comap r : Set (Ω ≃ₐ[P] Ω)) := Subgroup.isOpen_mono (H₁ := ⨅ t : T, MulAction.stabilizer _ t.1)
      (fun h hh => hker (hT _ fun t ht => Subgroup.mem_iInf.1 hh ⟨t, ht⟩)) (by
        rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun t => stabilizer_isOpen_of_isIntegral t.1)
    by_contra! h
    refine h1 ((InfiniteGalois.fixingSubgroup_fixedField ⟨N.comap r, Subgroup.isClosed_of_isOpen _ ho⟩).le
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h x fun τ hτ => ?_))
    obtain ⟨τ, rfl⟩ := hr τ
    exact hx ⟨τ, hτ⟩
  letI : Algebra k Ω := ((algebraMap C Ω).comp (algebraMap k C)).toAlgebra
  have : IsScalarTower k C Ω := .of_algebraMap_eq fun _ => rfl
  let W : Submodule k Ω :=
    { carrier := {x | ∀ h ∈ N, h x = x}
      add_mem' := fun a b h hh => by rw [map_add, a h hh, b h hh]
      zero_mem' := fun h _ => map_zero h
      smul_mem' := fun c x a h hh => (map_smul (h.restrictScalars k) c x).trans (congrArg _ (a h hh)) }
  let S := (σ.restrictScalars k).toLinearMap
  have hS : ∀ v ∈ W, S v ∈ W := fun v hv h hh => σ.symm_apply_eq.1 (hv _ (hN.conj_mem' h hh σ))
  have hp : ∀ (i : ℕ) v, (S ^ i) v = (σ ^ i) v := fun i => by
    induction i with
    | zero => intro; rfl
    | succ i ih => intro v; rw [pow_succ, pow_succ]; exact ih _
  have h0 : ¬ (∑ i ∈ Finset.range l, (X : k[X]) ^ i).IsRoot 1 := by simpa [eval_finsetSum] using hk
  obtain ⟨μ, w, a, b, c, d⟩ := eig S W hS _ (∑ i ∈ Finset.range l, (X : k[X]) ^ i) rfl (fun e => h0 (by rw [e]; simp)) (S x - x) (W.sub_mem (hS x hx) hx) (sub_ne_zero.2 hx') (by
    have := congrArg (fun p => aeval S p x) (geom_sum_mul (X : k[X]) l)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, hp, hx _ h2, Module.End.one_apply, sub_self, Module.End.mul_apply] at this
    rw [map_sub]; exact this)
  have hμ : μ ^ l = 1 := by
    have := congrArg (eval μ) (geom_sum_mul (X : k[X]) l)
    rw [eval_mul, b.eq_zero] at this; simpa [sub_eq_zero] using this.symm
  have d' : σ w = μ • w := d
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := P) (w ^ l)).2 fun τ => by
    obtain ⟨i, hi⟩ := h3 (r τ)
    have e1 : σ ∈ MulAction.stabilizer _ (w ^ l) := show σ _ = _ by rw [map_pow, d', _root_.smul_pow, hμ, one_smul]
    have e2 : (σ ^ i)⁻¹ * r τ ∈ MulAction.stabilizer _ (w ^ l) := show ((σ ^ i)⁻¹ * r τ) _ = _ by rw [map_pow, a _ hi]
    exact (mul_mem_cancel_left (inv_mem (pow_mem e1 i))).1 e2
  obtain ⟨n, c1, c', hc, e⟩ := hP z
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl.1.ne_zero
  refine ⟨w ^ q ^ n * algebraMap C Ω c1, c' * c1 ^ m, σ, by rw [map_mul, ← e, hz, map_pow]; ring, fun e => h0 ?_,
    fun h hh => by rw [map_mul, map_pow, h.commutes, a h (hker hh)]⟩
  rw [map_mul, σ.commutes, mul_left_inj' ((map_ne_zero_iff _ inj).2 hc), map_pow] at e
  have := fr _ _ _ e
  rw [d', ← sub_eq_zero] at this
  have : (μ - 1) • w = 0 := by rw [sub_smul, one_smul, this]
  rwa [← sub_eq_zero.1 ((smul_eq_zero_iff_left c).1 this)]
end PadicSections.G.FunctionFieldLanglands.PurityKummerExtension
