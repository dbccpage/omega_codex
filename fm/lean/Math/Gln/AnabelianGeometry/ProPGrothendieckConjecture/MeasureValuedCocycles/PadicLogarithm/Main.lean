import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Cocycles

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField Topology
open scoped Pointwise

theorem continuous_restrictScalarsHom (k K Ω : Type) [Field k] [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω] :
    Continuous (AlgEquiv.restrictScalarsHom k : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[k] Ω)) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hs⟩ := hs
  let b := Module.finBasis k E
  have h : ∀ᶠ g : Ω ≃ₐ[K] Ω in 𝓝 1, ∀ i, g (b i) = b i := Filter.eventually_all.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := K) (b i : Ω)).mem_nhds (Subgroup.one_mem _)
  refine h.mono fun g hg => hs fun x => ?_
  exact DFunLike.congr_fun (b.ext (f₁ := (g.restrictScalars k).toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap) hg) x

theorem isOpenEmbedding_restrictScalarsHom (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra ℚ Ω] [IsScalarTower ℚ K Ω] :
    IsOpenEmbedding (AlgEquiv.restrictScalarsHom ℚ : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[ℚ] Ω)) := by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  have := isProfiniteGroup_galoisGroup K Ω
  have := isProfiniteGroup_galoisGroup ℚ Ω
  have hc := continuous_restrictScalarsHom ℚ K Ω
  let L := (IsScalarTower.toAlgHom ℚ K Ω).fieldRange
  have : FiniteDimensional ℚ L := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K Ω)).toLinearEquiv.finiteDimensional
  refine ⟨(hc.isClosedEmbedding (AlgEquiv.restrictScalarsHom_injective ℚ)).isEmbedding, ?_⟩
  exact Subgroup.isOpen_mono (H₁ := L.fixingSubgroup) (H₂ := (AlgEquiv.restrictScalarsHom ℚ : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[ℚ] Ω)).range)
    (fun t ht => ⟨AlgEquiv.ofRingEquiv (f := t.toRingEquiv) fun y => ht ⟨_, y, rfl⟩, rfl⟩) L.fixingSubgroup_isOpen

theorem relIndex_map_ne_zero_of_injective {G H : Type} [Group G] [Group H] (r : G →* H) (hr : Function.Injective r) [r.range.FiniteIndex] (J : Subgroup G) (S : Subgroup H)
    (h : J.relIndex (S.comap r) ≠ 0) : (J.map r).relIndex S ≠ 0 := by
  rw [← Subgroup.relIndex_map_map_of_injective _ _ hr, Subgroup.map_comap_eq] at h
  refine Subgroup.relIndex_ne_zero_trans h ?_
  rw [Subgroup.inf_relIndex_right]
  exact Subgroup.FiniteIndex.index_ne_zero

section
variable {p : ℕ} [Fact p.Prime] {G P E P' E' : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))}

omit [Pf P] in
theorem exists_Eqv_trans_symm (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : ℤ_[p]ˣ) (J₀ : Subgroup G) (α : P ≃ₜ* P') (hα : Eqv M M' (fun _ => l) J₀ α) :
    ∃ M'' : MarkedFreeProPExtension χ s P E', M''.c = M.c ∧ ∀ J (β : P ≃ₜ* P') (u : ℤ_[p]ˣ), Eqv M M' (fun _ => u) J β →
      Eqv M M'' (fun _ => (l⁻¹ * u : ℤ_[p]ˣ)) J (β.trans α.symm) := by
  have hq : ∀ i, ∃ q : P', α (M.c i (ofAdd 1)) = q * M'.c i (ofAdd (l : ℤ_[p])) * q⁻¹ := fun i => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (hα.1 i)
    exact ⟨q, hq.symm⟩
  choose q hq using hq
  let j : P →ₜ* E' := ⟨M'.j.toMonoidHom.comp α.toMulEquiv.toMonoidHom, M'.j.continuous_toFun.comp α.continuous⟩
  have hj : ∀ a, j a = M'.j (α a) := fun _ => rfl
  refine ⟨⟨j, M'.π, M.c, M'.inj.comp α.injective, M'.surj, fun e => ?_, M.free, fun e i => ?_⟩, rfl, fun J β u h => ⟨fun i => ?_, ?_⟩⟩
  · rw [M'.ex]
    exact ⟨fun ⟨a, ha⟩ => ⟨α.symm a, by simpa [hj] using ha⟩, fun ⟨a, ha⟩ => ⟨α a, ha⟩⟩
  · obtain ⟨r, hr⟩ := M'.mark (e * M'.j (q i)) i
    have hπ : M'.π (e * M'.j (q i)) = M'.π e := by rw [map_mul, (M'.ex _).2 ⟨_, rfl⟩, mul_one]
    rw [hπ] at hr
    have h1 := map_apply_ofAdd_eq_conj_of_one (M'.c i) (M'.j.comp (M'.c (s (M'.π e) i)))
      ((MulAut.conj (e * M'.j (q i))).toMonoidHom.comp M'.j.toMonoidHom)
      (show Continuous fun a => (e * M'.j (q i)) * M'.j a * (e * M'.j (q i))⁻¹ by fun_prop) (χ (M'.π e)) (M'.j r)
      (by rw [map_mul, map_mul, map_inv] at hr; exact hr) (l : ℤ_[p])
    have h2 := map_apply_ofAdd_eq_conj_of_one (M.c (s (M'.π e) i)) (M'.c (s (M'.π e) i)) α.toMulEquiv.toMonoidHom α.continuous _ _ (hq _) (χ (M'.π e))
    refine ⟨α.symm (r * (q (s (M'.π e) i))⁻¹), ?_⟩
    change (e * M'.j (q i)) * M'.j _ * (e * M'.j (q i))⁻¹ = M'.j r * M'.j _ * (M'.j r)⁻¹ at h1
    change α _ = _ at h2
    rw [mul_comm (l : ℤ_[p])] at h2
    simp only [hj, map_mul, map_inv, hq, h2, ContinuousMulEquiv.apply_symm_apply]
    refine Eq.trans (by group) (h1.trans (by group; rfl))
  · have h2 := map_apply_ofAdd_eq_conj_of_one (M.c i) (M'.c i) α.toMulEquiv.toMonoidHom α.continuous _ _ (hq i) (l⁻¹ * u : ℤ_[p]ˣ)
    change α _ = _ at h2
    rw [← Units.val_mul, mul_inv_cancel_left] at h2
    have := α.symm.toMulEquiv.toMonoidHom.map_isConj ((isConj_iff.2 ⟨_, h2.symm⟩).symm.trans (h.1 i))
    change IsConj (α.symm (α _)) _ at this
    rw [ContinuousMulEquiv.symm_apply_apply] at this
    exact this
  · simpa [hj] using h.2

omit [Pf E'] in
theorem eq_conj_of_Bl (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P E') (A : FreePair₂ p P) (hx : A.x = M.c 0) (hy : A.y = M.c 1) (hc : M'.c = M.c) (u : ℤ_[p]ˣ)
    (J : Subgroup G) (α : P ≃ₜ* P) (hα : Eqv M M' (fun _ => u) J α) : ∃ (β : MulAut P) (f : P), A.IsNormalisedAutomorphism (β, u) f ∧
      ∀ (e : E) (e' : E') (σ σ' : MulAut P) (v : ℤ_[p]ˣ) (a a' q : P), M.π e ∈ J → M'.π e' = M.π e → A.IsNormalisedAutomorphism (σ, v) a → A.IsNormalisedAutomorphism (σ', v) a' →
        (∀ r, e * M.j r * e⁻¹ = M.j (q * σ r * q⁻¹)) → (∀ r, e' * M'.j r * e'⁻¹ = M'.j (σ' r)) → σ' = β * σ * β⁻¹ := by
  obtain ⟨⟨B, hB⟩, -, -⟩ := normalised_automorphism_subgroup_holds p P A
  obtain ⟨q, f, hf⟩ := automorphism_normalisation_holds p P A α.toMulEquiv u α.continuous_toFun
    (by have := hα.1 0; rw [hc, ← hx] at this; exact this) (by have := hα.1 1; rw [hc, ← hy] at this; exact this)
  refine ⟨_, f, hf, fun e e' σ σ' v a a' q1 he hπ ha ha' h1 h2 => ?_⟩
  obtain ⟨e2, he2, h⟩ := hα.2 e he
  obtain ⟨q2, hq⟩ := (M'.ex (e' * e2⁻¹)).1 (by rw [map_mul, map_inv, he2, hπ, mul_inv_cancel])
  have k : ∀ x, σ' (α x) = (q2 * α q1) * α (σ x) * (q2 * α q1)⁻¹ := fun x => M'.inj (by
    have := h x _ (h1 x)
    simp only [map_mul, map_inv] at this ⊢
    rw [← h2, hq]
    calc _ = (e' * e2⁻¹) * (e2 * M'.j (α x) * e2⁻¹) * (e' * e2⁻¹)⁻¹ := by group
      _ = _ := by rw [this]; group)
  generalize q2 * α q1 = q0 at k
  obtain ⟨b, hb⟩ := (hB _).1 (B.mul_mem (B.mul_mem ((hB _).2 ⟨_, hf⟩) ((hB _).2 ⟨_, ha⟩)) (B.inv_mem ((hB _).2 ⟨_, hf⟩)))
  rw [Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_inv_cancel_comm] at hb
  have e3 : σ' = MulAut.conj (q0 * α (σ (α.symm q)) * q⁻¹) * (MulAut.conj q * α.toMulEquiv * σ * (MulAut.conj q * α.toMulEquiv)⁻¹) := by
    rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
    ext x
    obtain ⟨q, rfl⟩ := α.surjective q
    change σ' (α q * α x * (α q)⁻¹) = (q0 * α (σ (α.symm (α q))) * (α q)⁻¹) * (α q * α (σ x) * (α q)⁻¹) *
      (q0 * α (σ (α.symm (α q))) * (α q)⁻¹)⁻¹
    rw [map_mul, map_mul, map_inv, k, k, α.symm_apply_apply]
    group
  have h0 := (normalised_automorphism_lemma_holds p P A _ v _ _ _ hb (e3 ▸ ha')).1
  rw [h0] at e3
  simpa using e3
end

private theorem smul_isMaximal_and_natCast_mem {p : ℕ} {G R : Type} [Group G] [CommRing R] [MulSemiringAction G R] (g : G) (w : Ideal R) (h : w.IsMaximal ∧ (p : R) ∈ w) :
    (g • w).IsMaximal ∧ (p : R) ∈ g • w := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ R g), ?_⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rwa [← map_natCast (MulSemiringAction.toRingHom _ R g⁻¹) p] at h2

theorem extension_pair_action_lemma_of_lemmas : RationalGaloisActionLemma → RationalGaloisTowerLemma → ExtensionPairActionLemma := by
  intro hOG hCG p _ K Ω P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n s M M' hG h1 h
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  have := isProfiniteGroup_galoisGroup K Ω
  have := isProfiniteGroup_galoisGroup ℚ Ω
  have := gal_int K Ω
  obtain ⟨A, ρ, U₀, hx, hy, hA, hW, hU₀, hρ⟩ := hG
  have hχ := (places_lemma_one_holds p K Ω).1
  obtain ⟨w₀, hw₀, hp₀⟩ : ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w := by
    obtain ⟨v, hv, hp⟩ := gal_place K p
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
    exact ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
  obtain ⟨u₀, J₀, α₀, hJ₀, hα₀⟩ := h w₀ hw₀ hp₀
  obtain ⟨N, hc, hN⟩ := exists_Eqv_trans_symm M M' u₀ J₀ α₀ hα₀
  obtain ⟨U₁, hU₁, -, -, hK⟩ := extension_pair_lemma_holds p _ P E P E' n _ s M N hχ
  have hU : IsOpen ((U₀ ⊓ U₁ : Subgroup _) : Set (Ω ≃ₐ[K] Ω)) := hU₀.inter hU₁
  obtain ⟨d, τ, f, hf, H⟩ := profinite_extension_lemma_holds p _ P E' n _ s N A (U₀ ⊓ U₁) hχ (by rw [hc, hx]) (by rw [hc, hy]) hU fun e he => hK e he.2
  let r : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[ℚ] Ω) := AlgEquiv.restrictScalarsHom ℚ
  have hr : IsOpenEmbedding r := isOpenEmbedding_restrictScalarsHom K Ω
  have hsm : ∀ g (w : Ideal (𝓞 Ω)), r g • w = g • w := fun g w => by
    ext a
    simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  have hcy : ∀ g, cy p ℚ Ω (r g) = cy p K Ω g := fun g => rfl
  have : r.range.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen r.range hr.isOpen_range
    exact Subgroup.finiteIndex_of_finite_quotient
  let r' : (U₀ ⊓ U₁ : Subgroup _) →* (Ω ≃ₐ[ℚ] Ω) := r.comp (Subgroup.subtype _)
  have hr' : IsOpenEmbedding r' := hr.comp hU.isOpenEmbedding_subtypeVal
  let ι := Function.invFun r'
  have hι : ∀ g, ι (r' g) = g := Function.leftInverse_invFun hr'.injective
  let ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P := fun g => (τ (ι g)).1
  have hB : ∀ g, A.IsNormalisedAutomorphism ((τ g).1, cy p ℚ Ω (r' g)) (f g) := fun g => by
    have e : cy p ℚ Ω (r' g) = (τ g).2 := (hcy g.1).trans (H g).2.1.symm
    rw [e]
    exact (H g).2.2.1
  have hA' : A.IsNormalisedAction₂ r'.range ρ' := by
    refine ⟨hr'.isOpen_range, ?_, f ∘ ι, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      simp only [ρ']
      rw [← map_mul, hι, hι, hι, map_mul, Prod.fst_mul]
    · rintro _ ⟨g, rfl⟩
      refine (hr'.continuousAt_iff.1 ?_).continuousWithinAt
      have : (f ∘ ι) ∘ r' = f := funext fun x => congrArg f (hι x)
      rw [this]
      exact hf.continuousAt
    · rintro _ ⟨g, rfl⟩
      simpa only [ρ', Function.comp, hι] using hB g
  let R : Ideal (𝓞 Ω) → ℤ_[p]ˣ → Prop := fun w u => ∃ (J : Subgroup (Ω ≃ₐ[K] Ω)) (α : P ≃ₜ* P'),
    J.relIndex (MulAction.stabilizer _ w) ≠ 0 ∧ Eqv M M' (fun _ => u) J α
  have hV : ∀ w u, R w u → A.ConjugateActionsAt r'.range ρ ρ' w (u₀⁻¹ * u) := by
    rintro w u ⟨J, α, hJ, hα⟩
    obtain ⟨β, a, hβ, k⟩ := eq_conj_of_Bl M N A hx hy hc _ J _ (hN J α u hα)
    refine ⟨β, a, J.map r, hβ, relIndex_map_ne_zero_of_injective r hr.injective J _ ?_, ?_⟩
    · convert hJ using 2
      ext g
      rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, hsm]
    · rintro _ ⟨g', hg', e'⟩ ⟨g, rfl⟩
      obtain rfl : g' = g.1 := hr.injective e'
      obtain ⟨e, he⟩ := M.surj g.1
      obtain ⟨q, hq⟩ := hρ e (he ▸ g.2.1)
      obtain ⟨f₀, -, hf₀⟩ := hA.2.2
      simp only [ρ', hι]
      refine k e (d g) _ _ _ _ _ q (he ▸ hg') ((H g).1.trans he.symm) (hf₀ (r' g) trivial) (hB g) ?_ (H g).2.2.2
      rw [he] at hq
      exact hq
  have hO : ∀ w (c : Ω ≃ₐ[ℚ] Ω) u u', w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w → c = 1 ∨ IsComplexConjugationMap c → R w u → R (c • w) u' → u = u' := fun w c u u' hw hc a b =>
    mul_left_cancel (hOG p Ω P A _ ρ ρ' hA hW hA' (fun w a b => (h w a b).elim fun u c => ⟨_, hV w u c⟩) w c _ _ hw.1 hw.2 hc (hV _ _ a) (hV _ _ b))
  let T : Subgroup (Ω ≃ₐ[ℚ] Ω) :=
    { carrier := {c | ∀ w u u', w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w → R w u → R (c • w) u' → u = u'}
      one_mem' := fun w u u' hw => hO w 1 u u' hw (.inl rfl)
      mul_mem' := fun {a b} ha hb w u u' hw k k' => by
        have hw' := smul_isMaximal_and_natCast_mem b w hw
        obtain ⟨v, hv⟩ := h _ hw'.1 hw'.2
        exact (hb w u v hw k hv).trans (ha _ v u' hw' hv (by rwa [← mul_smul]))
      inv_mem' := fun {a} ha w u u' hw k k' => (ha _ u' u (smul_isMaximal_and_natCast_mem a⁻¹ w hw) k' (by rwa [smul_inv_smul])).symm }
  have hT : ∀ g : Ω ≃ₐ[K] Ω, g.restrictScalars ℚ ∈ T := by
    rintro g w u u' hw ⟨J, α, hJ, hα⟩ k
    refine hO (r g • w) 1 u u' (smul_isMaximal_and_natCast_mem _ w hw) (.inl rfl) ?_ (by rwa [one_smul])
    obtain ⟨β, hβ⟩ := (holdsTR p _ P E P' E' n _ s M M' _ J).2 (fun _ _ => rfl) α g hα
    refine ⟨_, β, ?_, hβ⟩
    rwa [hsm, MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  have hall : ∀ w : {w : Ideal (𝓞 Ω) | w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w}, R w.1 u₀ := by
    rintro ⟨w, hw, hp⟩
    have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
    have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w₀
    obtain ⟨c, hc, rfl⟩ := hCG K Ω T hT (fun c hc w u u' hw => hO w c u u' hw (.inr hc)) w₀ w hw₀ hw
      (h1 _ _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
        (by simpa [Ideal.mem_comap] using hp₀) (by simpa [Ideal.mem_comap] using hp))
    obtain ⟨u, hu⟩ := h _ hw hp
    rw [hc w₀ u₀ u ⟨hw₀, hp₀⟩ ⟨J₀, α₀, hJ₀, hα₀⟩ hu]
    exact hu
  choose J α hJ hα using hall
  refine ⟨u₀, α ⟨w₀, hw₀, hp₀⟩, holdsAE p K Ω P E P' E' n s M M' _ _ J _ _ (fun _ _ => rfl)
    (fun w => ⟨w.2.1, w.2.2, fun e => hJ w (Subgroup.relIndex_eq_zero_of_le_right (Ideal.inertia_le_stabilizer _) e), _, hα w⟩) (hα _) (.inl fun v hv hp => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
  exact ⟨w, ⟨hw, by simpa [Ideal.mem_comap] using hp⟩, rfl⟩
end ProPGrothendieck.MeasureValuedCocycles
