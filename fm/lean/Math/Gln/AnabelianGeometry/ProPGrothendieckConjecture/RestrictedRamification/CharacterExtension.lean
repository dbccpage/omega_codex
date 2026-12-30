import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
open Filter Topology
theorem continuous_algEquiv_of_eventually_eq₂ {T A B : Type} [TopologicalSpace T] [Field A] [Field B] [Algebra A B] (φ : T → (B ≃ₐ[A] B))
    (H : ∀ t z, ∀ᶠ s in 𝓝 t, φ s z = φ t z) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro t
  have key : Tendsto (fun s => (φ t)⁻¹ * φ s) (𝓝 t) (𝓝 1) := by
    intro U hU
    obtain ⟨N, hN, sub⟩ := (krullTopology_mem_nhds_one_iff A B U).1 hU
    let b := Module.finBasis A N
    have : ∀ᶠ s in 𝓝 t, ∀ i, φ s (b i) = φ t (b i) := eventually_all.2 fun i => H t _
    refine mem_map.2 (this.mono fun s hs => sub ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have e : (φ s).toLinearMap ∘ₗ N.val.toLinearMap = (φ t).toLinearMap ∘ₗ N.val.toLinearMap := b.ext hs
    have e' : φ s y = φ t y := LinearMap.congr_fun e ⟨y, hy⟩
    simp [e']
  have := key.const_mul (φ t)
  simpa [ContinuousAt] using this

theorem eventually_algEquiv_apply_eq₃ {A B : Type} [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] (t : B ≃ₐ[A] B) (z : B) :
    ∀ᶠ s in 𝓝 t, s z = t z := by
  have o := stabilizer_isOpen_of_isIntegral (K := A) z
  have c : Continuous fun s : B ≃ₐ[A] B => t⁻¹ * s := continuous_const_mul _
  have : ∀ᶠ s in 𝓝 t, t⁻¹ * s ∈ MulAction.stabilizer (B ≃ₐ[A] B) z :=
    (o.preimage c).mem_nhds (by simp)
  refine this.mono fun s hs => ?_
  have : t⁻¹ (s z) = z := hs
  exact t.symm_apply_eq.1 this
section
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
omit [IsGalois K Ω] in
theorem smulCommClass_galois_ringOfIntegers : SMulCommClass (Ω ≃ₐ[K] Ω) (𝓞 K) (𝓞 Ω) := ⟨fun g a b => by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingOfIntegers.ext (g.commutes (a : K))⟩
theorem isInvariant_galois_ringOfIntegers : Algebra.IsInvariant (𝓞 K) (𝓞 Ω) (Ω ≃ₐ[K] Ω) := ⟨fun b hb => by
  have h : (b : Ω) ∈ (⊥ : IntermediateField K Ω) := by
    rw [← InfiniteGalois.fixedField_bot]
    intro g
    exact congrArg (fun x : 𝓞 Ω => (x : Ω)) (hb g)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 h
  have : IsIntegral ℤ a := by
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective).1 (ha ▸ b.isIntegral_coe)
  exact ⟨⟨a, this⟩, RingOfIntegers.ext ha⟩⟩
theorem continuousSMul_galois_ringOfIntegers : @ContinuousSMul (Ω ≃ₐ[K] Ω) (𝓞 Ω) _ _ ⊥ := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := K) (x : Ω) using 1
  ext g
  exact ⟨fun h => congrArg (fun x : 𝓞 Ω => (x : Ω)) h, fun h => RingOfIntegers.ext h⟩
theorem exists_eq_smul_of_comap_eq (w w' : Ideal (𝓞 Ω)) [w.IsPrime] [w'.IsPrime]
    (h : w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = w'.comap (algebraMap (𝓞 K) (𝓞 Ω))) : ∃ g : Ω ≃ₐ[K] Ω, w' = g • w := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuousSMul_galois_ringOfIntegers K Ω
  have := isInvariant_galois_ringOfIntegers K Ω
  have := smulCommClass_galois_ringOfIntegers K Ω
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) w w' h
omit [IsGalois K Ω] in
theorem exists_isMaximal_comap_eq (v : Ideal (𝓞 K)) [v.IsMaximal] : ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v :=
  Ideal.exists_ideal_over_maximal_of_isIntegral v (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω))]; exact bot_le)
theorem isClosed_stabilizer_ideal (w : Ideal (𝓞 Ω)) : IsClosed (stabilizer (Ω ≃ₐ[K] Ω) w : Set (Ω ≃ₐ[K] Ω)) := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuousSMul_galois_ringOfIntegers K Ω
  rw [show (stabilizer (Ω ≃ₐ[K] Ω) w : Set (Ω ≃ₐ[K] Ω)) = ⋂ z, (fun g => g⁻¹ • z) ⁻¹' {y | y ∈ w ↔ z ∈ w} from Set.ext fun g => by
    simp [SetLike.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]]
  exact isClosed_iInter fun z => (isClosed_discrete _).preimage (continuous_inv.smul continuous_const)
end
section
variable {K K' M N : Type} [Field K] [Field K'] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K' N]
theorem comap_smul_algebraMap {γ : N ≃ₐ[K'] N} {g : M ≃ₐ[K] M} (h : ∀ z, γ (algebraMap M N z) = algebraMap M N (g z)) (w : Ideal (𝓞 N)) : (γ • w).comap (algebraMap (𝓞 M) (𝓞 N)) = g • w.comap (algebraMap (𝓞 M) (𝓞 N)) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap,
    show γ⁻¹ • algebraMap (𝓞 M) (𝓞 N) a = algebraMap (𝓞 M) (𝓞 N) (g⁻¹ • a) from RingOfIntegers.ext (γ.symm_apply_eq.2 ((h _).trans (congrArg _ (g.apply_symm_apply _))).symm)]
theorem place_smul₅ {m : ℕ} (g : M ≃ₐ[K] M) {x : Ideal (𝓞 M)} (h : IsPlaceOver₃ m x) : IsPlaceOver₃ m (g • x) :=
  ⟨have := h.1; Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ g), Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by rw [show g⁻¹ • (m : 𝓞 M) = m from map_natCast (MulSemiringAction.toRingHom _ _ g⁻¹) m]; exact h.2)⟩
variable [Algebra K N] [IsScalarTower K M N] [IsGalois K N]
theorem exists_place_lift_smul_eq {m : ℕ} (g : M ≃ₐ[K] M) {x : Ideal (𝓞 M)} (h : IsPlaceOver₃ m x) (e : g • x = x) : ∃ (w : Ideal (𝓞 N)) (γ : N ≃ₐ[K] N), IsPlaceOver₃ m w ∧ x = w.comap (algebraMap _ _) ∧ γ • w = w ∧ ∀ z, γ (algebraMap M N z) = algebraMap M N (g z) := by
  have := IsGalois.tower_top_of_isGalois K M N
  have := h.1
  obtain ⟨w, a, rfl⟩ := exists_isMaximal_comap_eq M N x
  obtain ⟨t, b⟩ := exists_eq_smul_of_comap_eq M N (g.liftNormal N • w) w ((comap_smul_algebraMap (g.liftNormal_commutes N) w).trans e)
  exact ⟨w, t.restrictScalars K * g.liftNormal N, ⟨a, by simpa using Ideal.mem_comap.1 h.2⟩, rfl, (mul_smul _ _ _).trans b.symm, fun z => (congrArg t (g.liftNormal_commutes N z)).trans (t.commutes _)⟩
end
theorem exists_character_extension_openSubgroup {n : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Pf G] [Group H] [TopologicalSpace H] (i : H →* G) (e : IsEmbedding i) {φ} (h : φ ∈ ContinuousCharactersModN n H) :
    ∃ U : OpenSubgroup G, ∃ ψ ∈ ContinuousCharactersModN n U, ∀ x, ∃ m, ψ ⟨i x, m⟩ = φ x := by
  obtain ⟨O, o, w⟩ := e.isOpen_iff.1 h
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (map_one i ▸ w.ge φ.ker.one_mem)
  let q := (QuotientGroup.mk' V.toSubgroup).comp i
  let l := q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective ⟨φ, fun x k => w.le (v ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val k)))⟩
  have a : V.toSubgroup ≤ q.range.comap (QuotientGroup.mk' V.toSubgroup) := fun x k => ⟨1, (map_one q).trans ((QuotientGroup.eq_one_iff x).2 k).symm⟩
  refine ⟨⟨_, Subgroup.isOpen_mono a V.isOpen⟩, l.comp ((QuotientGroup.mk' V.toSubgroup).subgroupComap _), Subgroup.isOpen_mono (H₁ := V.toSubgroup.subgroupOf _) (fun x k => ?_) (V.isOpen.preimage continuous_subtype_val),
    fun x => ⟨⟨x, rfl⟩, q.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv q.rangeRestrict_surjective) _ x⟩⟩
  exact (congrArg l (Subtype.ext ((QuotientGroup.eq_one_iff (N := V.toSubgroup) x.1).2 k))).trans l.map_one
theorem characterExtension_aux (fl : MeasureCocycleFlow) (sh : CharactersGiveCocycle) (su : SU) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {G X : Type} [Group G] [TopologicalSpace G] [Pf G] [MulAction G X] (S : Set X) (x x' : X) (Z : Subgroup G) (C : Set G)
    (cs : ∀ z : X, IsClosed (stabilizer G z : Set G)) (st : ∀ u : G, ∀ z ∈ S, u • z ∈ S) (xS : x ∈ S) (xS' : x' ∈ S) (cz : IsClosed (Z : Set G)) (t : SplitMapsKilledByPower (G := G) p S) (zl : Z ≤ stabilizer G x ⊓ stabilizer G x')
    (n : x = x' ∨ x' ∉ orbit G x) (k : Z = ⊥ ∧ x = x' ∧ C = ∅ ∨ ∃ c : Multiplicative ℤ_[p] →ₜ* G, Function.Injective c ∧ Z = c.toMonoidHom.range ∧ C = OpenPartNormalizers c) (P) (sy : IsTransferClosedSystem (p := p) Z P)
    (nz : ∀ ψ ∈ P ⊤ 1, ∃ u, u.1 • x = x ∧ ψ u ≠ 1) (lo : ∀ V ≥ Z, IsOpen (V : Set G) → ∀ j, ∀ ψ ∈ P V j, ∀ z ∈ S, z ∉ orbit V x → z ∉ orbit V x' → ∀ v : V, v • z = z → ψ v = 1) :
    CharactersKilling₂ p ({g | g • x = x ∨ g • x' = x'} ∪ C) ⊆ {1} := by
  obtain ⟨δ, cy, ⟨ψ, m, h0⟩, cb⟩ := sh p G p2 Z P cz sy
  have o : ∀ {V : Subgroup G} {u : G} {y z : X}, u⁻¹ • z ∈ orbit V y → z ∈ orbit G y := fun ⟨v, e⟩ => ⟨_ * v.1, (mul_smul _ _ _).trans (smul_eq_iff_eq_inv_smul _ |>.2 e)⟩
  have f : ∀ {V : Subgroup G} {u : G} {z : X} (v : V), u * v * u⁻¹ ∈ stabilizer G z → v • u⁻¹ • z = u⁻¹ • z := fun v e => by
    rw [eq_inv_smul_iff, Subgroup.smul_def, ← mul_smul, ← mul_smul]; exact e
  have a : ∀ {V : Subgroup G} {u : G} {z : X}, u⁻¹ • z ∈ orbit V z → u ∈ (stabilizer G z : Set G) * V := fun {V u z} ⟨v, e⟩ =>
    ⟨u * v, (mul_smul _ _ _).trans (smul_eq_iff_eq_inv_smul _ |>.2 e), _, inv_mem v.2, mul_inv_cancel_right _ _⟩
  obtain ⟨ε, c1, c2, c3, c4⟩ := su p G p2 Z _ _ _ C δ cy zl
    (cb _ _ (cs x) (.inr rfl) fun V l q j ψ m u h v e => lo V l q j ψ m _ (st _ _ xS) (mt a h) (n.elim (fun i => i ▸ mt a h) fun i w => i (mem_orbit_symm.1 (o w))) v (f v e))
    (cb _ _ (cs x') (.inr rfl) fun V l q j ψ m u h v e => lo V l q j ψ m _ (st _ _ xS') (n.elim (fun i => i ▸ mt a (i ▸ h)) fun i w => i (o w)) (mt a h) v (f v e)) rfl
    (k.elim (fun i => .inl ⟨i.1, congrArg _ i.2.1, i.2.2⟩) .inr)
  obtain ⟨u, e, w⟩ := nz ψ m
  have l := (stabilizer G x ⊔ stabilizer G x' ⊔ Subgroup.closure C).le_topologicalClosure
  rw [← fl p G p2 X S _ ε (Subgroup.isClosed_topologicalClosure _) t c1 c3 (fun z i => ?_) ⟨u, l (Subgroup.mem_sup_left (Subgroup.mem_sup_left e)), c2 u ▸ mt (h0 u) w⟩]
  · exact fun θ i => ⟨i.1, Subgroup.topologicalClosure_minimal _ (sup_le (sup_le (fun g j => i.2 (.inl (.inl j))) fun g j => i.2 (.inl (.inr j))) ((Subgroup.closure_le _).2 fun g j => i.2 (.inr j))) (θ.ker.isClosed_of_isOpen i.1)⟩
  by_cases h : x ∈ orbit G z
  · exact .inl (h.imp fun u (e : u • z = x) => by rw [e]; exact fun g j => l (Subgroup.mem_sup_left (Subgroup.mem_sup_left j)))
  by_cases h' : x' ∈ orbit G z
  · exact .inl (h'.imp fun u (e : u • z = x') => by rw [e]; exact fun g j => l (Subgroup.mem_sup_left (Subgroup.mem_sup_right j)))
  exact .inr (c4 _ (by simpa using cb _ _ (cs z) (.inl rfl) fun V l q j ψ m u _ v e => lo V l q j ψ m _ (st _ _ i) (fun w => h (mem_orbit_symm.1 (o w))) (fun w => h' (mem_orbit_symm.1 (o w))) v (f v e)))
end ProPGrothendieck.RestrictedRamification
