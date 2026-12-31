import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] {L L' : IntermediateField K Ω}
  [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω ≃ₐ[L'] Ω) →* E} {T T' : BranchedGaloisCover (algebraicClosure K Ω) ((Ge L).map φ)}
  {e : T.KK →ₐ[algebraicClosure K Ω] Ω} {e' : T'.KK →ₐ[algebraicClosure K Ω] Ω}

theorem embedding_towerMorphism_equivariant_of_unique (R : hmR φ _ T e) (R' : hmR j _ T' e') (hc : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x)
    {θ0 : T'.KK →ₐ[algebraicClosure K Ω] T.KK} (h0 : T'.Mor T θ0) (hu : ∀ θ, T'.Mor T θ → θ = θ0)
    {s : Ω ≃ₐ[L] Ω} {t : Ω ≃ₐ[L'] Ω} (hst : φ s = j t) (z z' : T'.KK) (hz : e' z' = t (e' z)) :
    e (θ0 z') = s (e (θ0 z)) := by
  obtain ⟨τ, hτ⟩ := R.tau s
  obtain ⟨τ', hτ'⟩ := R'.tau t
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_map_geometricGroup φ s
  let θ1 : T'.KK →ₐ[algebraicClosure K Ω] T.KK :=
    { toRingHom := (τ.symm : T.KK →+* T.KK).comp (θ0.toRingHom.comp (τ' : T'.KK →+* T'.KK))
      commutes' := fun c => by
        have hcc : IsAlgebraic K (c : Ω) := mem_algebraicClosure_iff.1 c.2
        let c' : algebraicClosure K Ω := ⟨s c, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ s hcc)⟩
        change τ.symm (θ0 (τ' _)) = _
        rw [tower_aut_algebraMap_const_eq hτ' c c' (hc s t hst _ hcc).symm, θ0.commutes, RingEquiv.symm_apply_eq, tower_aut_algebraMap_const_eq hτ c c' rfl] }
  have h1 : T'.Mor T θ1 := fun d y => by
    change τ.symm (θ0 (τ' _)) = T.af d (τ.symm (θ0 (τ' y)))
    rw [R'.conj hτ' d (κ d) (by rw [hκ, hst]), h0, RingEquiv.symm_apply_eq, R.conj hτ d (κ d) (hκ d),
      RingEquiv.apply_symm_apply]
  have h2 : τ.symm (θ0 (τ' z)) = θ0 z := DFunLike.congr_fun (hu θ1 h1) z
  have h3 : z' = τ' z := e'.toRingHom.injective (hz.trans (hτ' z).symm)
  rw [← hτ, ← h2, RingEquiv.apply_symm_apply, h3]

theorem exists_tower_mor_compatible_embedding (R : hmR φ _ T e) (R' : hmR j _ T' e') (f : L' →ₐ[K] L) (θ : Ω ≃ₐ[K] Ω) (h1 : ∀ x, IsAlgebraic K x → θ x = x)
    (h2 : ∀ z : L', θ z = f z) (h3 : ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[L'] Ω), (∀ x, θ (t x) = s (θ x)) → j t = φ s) :
    ∃ θ1, T'.Mor T θ1 ∧ ∀ z, e (θ1 z) = θ (e' z) := by
  have key : ∀ s ∈ Ge L, ∃ t ∈ Ge L', j t = φ s ∧ ∀ x, θ (t x) = s (θ x) := fun s hs => by
    let t : Ω ≃ₐ[L'] Ω := AlgEquiv.ofRingEquiv (f := (θ.toRingEquiv.trans s.toRingEquiv).trans θ.symm.toRingEquiv) fun z => by
      change θ.symm (s (θ z)) = z
      rw [AlgEquiv.symm_apply_eq, h2]; exact s.commutes (f z)
    have ht : ∀ x, θ (t x) = s (θ x) := fun x => θ.apply_symm_apply _
    refine ⟨t, (hm_mem t).2 fun x hx => θ.injective ?_, h3 s t ht, ht⟩
    rw [ht, h1 x hx, (hm_mem s).1 hs x hx]
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e.toRingHom ((θ : Ω →+* Ω).comp e'.toRingHom) fun z => (R.rng _).2 fun s hs h => by
    obtain ⟨t, ht, hj, hθ⟩ := key s hs
    change s (θ (e' z)) = θ (e' z)
    rw [← hθ, (R'.rng (e' z)).1 ⟨z, rfl⟩ t ht (hj.trans h)]
  have hw' : ∀ z, e (w z) = θ (e' z) := hw
  refine ⟨{ toRingHom := w, commutes' := fun c => e.toRingHom.injective ?_ }, fun d z => e.toRingHom.injective ?_, hw'⟩
  · change e (w _) = e _
    rw [hw', e.commutes, e'.commutes]; exact h1 _ (mem_algebraicClosure_iff.1 c.2)
  · obtain ⟨s, hs, hd⟩ := R.sur d
    obtain ⟨t, ht, hj, hθ⟩ := key s hs
    change e (w _) = e (T.af d (w z))
    rw [hw', R'.act t ht d (hj.trans hd), hθ, R.act s hs d hd, hw']

theorem exists_field_embedding_inducing_hom [IsAlgClosed Ω] [IsGalois L Ω] [Algebra.IsAlgebraic L' Ω] (hL : Algebra.trdeg K L = 1) (hL' : Algebra.trdeg K L' = 1)
    (R : hmR φ _ T e) (R' : hmR j _ T' e') (hj : Function.Surjective j)
    (hc : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x)
    (hf : ∀ u ∈ Ge L', (∀ z, u (e' z) = e' z) → j u = 1) (hT : ∃! θ, T'.Mor T θ) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[L'] Ω), (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  obtain ⟨θ0, h0, hu⟩ := hT
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e'.toRingHom (algebraMap L' Ω) R'.base
  have hw' : ∀ z, e' (w z) = z := hw
  obtain ⟨f0, hf0⟩ := exists_ringHom_factor_of_mem_range (algebraMap L Ω) ((e.comp θ0).toRingHom.comp w) fun z => by
    have : e (θ0 (w z)) ∈ (⊥ : IntermediateField L Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro s
      obtain ⟨t, ht⟩ := hj (φ s)
      exact (embedding_towerMorphism_equivariant_of_unique R R' hc h0 hu ht.symm (w z) (w z) (by rw [hw']; exact (t.commutes z).symm)).symm
    exact mem_bot.1 this
  have hf0' : ∀ z, (f0 z : Ω) = e (θ0 (w z)) := hf0
  have hk : ∀ x (hx : IsAlgebraic K x), ∃ y, e' y = x ∧ e (θ0 y) = x := fun x hx =>
    ⟨algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 hx⟩, e'.commutes _, (e.comp θ0).commutes _⟩
  let f : L' →ₐ[K] L :=
    { toRingHom := f0
      commutes' := fun c => Subtype.ext <| by
        obtain ⟨y, hy, hy'⟩ := hk (algebraMap K Ω c) (isAlgebraic_algebraMap c)
        have : w (algebraMap K L' c) = y := e'.toRingHom.injective ((hw' _).trans hy.symm)
        change (f0 _ : Ω) = _
        rw [hf0', this, hy']; rfl }
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange e'.toRingHom (e.comp θ0).toRingHom
    (isAlgebraic_subfield_of_trdeg_eq_one hL' hL' (AlgHom.id K L') _ fun z => ⟨w z, hw z⟩) (isAlgebraic_subfield_of_trdeg_eq_one hL' hL f _ fun z => ⟨w z, (hf0 z).symm⟩)
  have hθ' : ∀ z, θ (e' z) = e (θ0 z) := hθ
  have h1 : ∀ x, IsAlgebraic K x → θ x = x := fun x hx => by
    obtain ⟨y, hy, hy'⟩ := hk x hx
    rw [← hy, hθ', hy, hy']
  refine ⟨f, ⟨AlgEquiv.ofRingEquiv (f := θ) fun c => h1 _ (isAlgebraic_algebraMap c), h1, fun z => ?_, fun s t h => ?_⟩, ?_⟩
  · change θ z = f0 z
    rw [hf0', ← hθ', hw']
  · obtain ⟨t', ht'⟩ := hj (φ s)
    have ha : ∀ z, (t⁻¹ * t') (e' z) = e' z := fun z => by
      obtain ⟨z', hz'⟩ := R'.keep t' z
      have h5 : θ (t' (e' z)) = θ (t (e' z)) := by
        rw [← hz', hθ', embedding_towerMorphism_equivariant_of_unique R R' hc h0 hu ht'.symm z z' hz', ← hθ']; exact (h _).symm
      rw [AlgEquiv.mul_apply, θ.injective h5, ← AlgEquiv.mul_apply]; simp
    have := hf _ ((hm_mem _).2 fun x hx => by obtain ⟨y, hy, -⟩ := hk x hx; rw [← hy, ha]) ha
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this, ht']
  · rintro f' ⟨θ', a1, a2, a3⟩
    obtain ⟨θ1, m1, m2⟩ := exists_tower_mor_compatible_embedding R R' f' θ' a1 a2 a3
    ext z
    change (f' z : Ω) = f0 z
    rw [hf0', ← hu θ1 m1, m2, hw', a2]
end ProPGrothendieck
