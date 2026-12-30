import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q]
theorem exists_ringAut_restrict_of_range_stable {K L : Type} [Field K] [Field L] (e : K →+* L) (s : RingAut L)
    (h : ∀ w, s w ∈ Set.range e ↔ w ∈ Set.range e) : ∃ t : RingAut K, ∀ z, e (t z) = s (e z) := by
  have h1 : ∀ z, ∃ y, e y = s (e z) := fun z => (h _).2 ⟨z, rfl⟩
  choose f hf using h1
  let f' : K →+* K :=
    { toFun := f
      map_one' := e.injective (by rw [hf, map_one, map_one])
      map_mul' := fun x y => e.injective (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := e.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun x y => e.injective (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  refine ⟨RingEquiv.ofBijective f' ⟨f'.injective, fun y => ?_⟩, hf⟩
  obtain ⟨z, hz⟩ := (h (s.symm (e y))).1 ⟨y, by simp⟩
  exact ⟨z, e.injective (by
    show e (f z) = _
    rw [hf, hz]; simp)⟩
theorem exists_restrict_ov_subtower (T T1 : BranchedGaloisCover k Q) (θ : T1.KK →ₐ[k] T.KK) (hθ : T1.Mor T θ) (σ : k → k) (τ : RingAut T.KK) (κ : MulAut Q)
    (B : Finset T.KK) (B1 : Finset T1.KK) (hτ : ∀ z, τ z ∈ θ.fieldRange ↔ z ∈ θ.fieldRange) (hO : T.LiesOverWithActionFixing σ τ κ B)
    (hB : ∀ z ∈ B1, θ z ∈ B) : ∃ τ1 : RingAut T1.KK, (∀ z, θ (τ1 z) = τ (θ z)) ∧ T1.LiesOverWithActionFixing σ τ1 κ B1 := by
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (θ : T1.KK →+* T.KK) τ hτ
  have ht' : ∀ z, θ (t z) = τ (θ z) := ht
  refine ⟨t, ht', fun c => θ.injective ?_, fun d z => θ.injective ?_, fun z hz => θ.injective ?_⟩
  · show θ _ = θ _
    rw [ht', θ.commutes, θ.commutes, hO.1]
  · show θ _ = θ _
    rw [ht', hθ, hθ, hO.2.1, ht']
  · show θ _ = θ _
    rw [ht', hO.2.2 _ (hB z hz)]
theorem semilinear_keeps_adjoin {K L : Type} [Field K] [Field L] [Algebra k K] (e : K →+* L) (s : RingAut L) (σ : k ≃+* k) (B : Set K)
    (hc : ∀ c, s (e (algebraMap k K c)) = e (algebraMap k K (σ c))) (hB : ∀ z ∈ B, s (e z) = e z) (w : L) :
    s w ∈ e '' IntermediateField.adjoin k B ↔ w ∈ e '' IntermediateField.adjoin k B := by
  have key : ∀ (s : RingAut L) (σ : k ≃+* k), (∀ c, s (e (algebraMap k K c)) = e (algebraMap k K (σ c))) →
      (∀ z ∈ B, s (e z) = e z) → ∀ z ∈ IntermediateField.adjoin k B, s (e z) ∈ e '' IntermediateField.adjoin k B := by
    intro s σ hc hB z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact ⟨x, IntermediateField.subset_adjoin _ _ hx, (hB x hx).symm⟩
    | algebraMap c => exact ⟨_, IntermediateField.algebraMap_mem _ (σ c), (hc c).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', h1, h2⟩ := hx
      obtain ⟨y', h3, h4⟩ := hy
      exact ⟨x' + y', add_mem h1 h3, by rw [map_add, map_add, map_add, h2, h4]⟩
    | inv x _ hx =>
      obtain ⟨x', h1, h2⟩ := hx
      exact ⟨x'⁻¹, inv_mem h1, by rw [map_inv₀, map_inv₀, map_inv₀, h2]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', h1, h2⟩ := hx
      obtain ⟨y', h3, h4⟩ := hy
      exact ⟨x' * y', mul_mem h1 h3, by rw [map_mul, map_mul, map_mul, h2, h4]⟩
  constructor
  · rintro ⟨z, hz, h⟩
    have := key s.symm σ.symm (fun c => by rw [RingEquiv.symm_apply_eq, hc]; simp)
      (fun z hz => by rw [RingEquiv.symm_apply_eq, hB z hz]) z hz
    rwa [h, RingEquiv.symm_apply_apply] at this
  · rintro ⟨z, hz, rfl⟩
    exact key s σ hc hB z hz
end ProPGrothendieck
