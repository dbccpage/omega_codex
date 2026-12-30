import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SemilinearAdjoin

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical IntermediateField Topology
theorem act_frac {P L L' : Type} [CommRing P] [Field L] [Field L'] (φ : P →+* L) (ψ : P →+* L') (h : ∀ r, ψ r = 0 ↔ φ r = 0) (hs : ∀ z, ∃ r s, z = φ r / φ s) :
    ∃ θ : L →+* L', ∀ r, θ (φ r) = ψ r := by
  have : IsFractionRing φ.range L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, e⟩ := hs z
    exact ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, e⟩
  let f : φ.range →+* L' := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨ψ, fun r hr => (h r).2 (congrArg Subtype.val hr)⟩
  have hf : ∀ r, f (φ.rangeRestrict r) = ψ r := fun r => RingHom.liftOfRightInverse_comp_apply _ _ _ _ r
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
    obtain ⟨r, rfl⟩ := φ.rangeRestrict_surjective y
    exact Subtype.ext ((h r).1 ((hf r).symm.trans hy))
  exact ⟨IsFractionRing.lift hi, fun r => (IsFractionRing.lift_algebraMap hi (φ.rangeRestrict r)).trans (hf r)⟩
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem act_ind {S : Set L} (hS : adjoin k S = ⊤) (A : Subfield L) (h1 : ∀ c, algebraMap k L c ∈ A) (h2 : S ⊆ A) (z : L) : z ∈ A :=
  (adjoin_le_iff (T := A.toIntermediateField h1)).2 h2 (hS ▸ mem_top)
theorem act_lift (S : Set L) (hf : S.Finite) (hS : adjoin k S = ⊤) : ∃ s : Finset k, ∀ σ : k ≃+* k, (∀ x ∈ s, σ x = x) →
    ∃ θ : L ≃+* L, (∀ c, θ (algebraMap k L c) = algebraMap k L (σ c)) ∧ ∀ z ∈ S, θ z = z := by
  have := hf.to_subtype
  let φ : MvPolynomial S k →+* L := (aeval (R := k) ((↑) : S → L)).toRingHom
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker φ)
  refine ⟨G.biUnion fun g => g.support.image g.coeff, fun σ hσ => ?_⟩
  have key : ∀ σ : k ≃+* k, (∀ x ∈ G.biUnion fun g => g.support.image g.coeff, σ x = x) → ∀ r, φ r = 0 → φ (map (σ : k →+* k) r) = 0 := fun σ hσ r hr => by
    have : RingHom.ker φ ≤ RingHom.ker (φ.comp (map (σ : k →+* k))) := by
      rw [← hG, Submodule.span_le]
      intro g hg
      have e : map (σ : k →+* k) g = g := MvPolynomial.ext _ _ fun d => by
        rw [coeff_map]
        by_cases hd : d ∈ g.support
        · exact hσ _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image_of_mem _ hd⟩)
        · simp [notMem_support_iff.1 hd]
      show φ (map (σ : k →+* k) g) = 0
      rw [e]
      exact (hG ▸ Submodule.subset_span hg : g ∈ RingHom.ker φ)
    exact this hr
  obtain ⟨θ, hθ⟩ := act_frac φ (φ.comp (map (σ : k →+* k))) (fun r => ⟨fun h => by
    have := key σ.symm (fun x hx => σ.symm_apply_eq.2 (hσ x hx).symm) _ h
    rwa [MvPolynomial.map_map, RingEquiv.symm_comp, MvPolynomial.map_id] at this, key σ hσ r⟩) fun z => by
      have : z ∈ adjoin k (Set.range ((↑) : S → L)) := by rw [Subtype.range_coe, hS]; exact mem_top
      exact (mem_adjoin_range_iff _ _ _).1 this
  have h1 : ∀ c, θ (algebraMap k L c) = algebraMap k L (σ c) := fun c => by simpa [φ] using hθ (C c)
  have h2 : ∀ z ∈ S, θ z = z := fun z hz => by simpa [φ] using hθ (X ⟨z, hz⟩)
  exact ⟨RingEquiv.ofBijective θ ⟨θ.injective, act_ind hS θ.fieldRange (fun c => ⟨_, by rw [h1, σ.apply_symm_apply]⟩) fun z hz => ⟨z, h2 z hz⟩⟩, h1, h2⟩
theorem act_cen {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (j : Q →* E) (κ : E →* MulAut Q) (hc : Continuous j) (hi : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (M : Subgroup Q) (hM : IsOpen (M : Set Q)) :
    ∀ᶠ e in 𝓝 (1 : E), ∀ q, (κ e q)⁻¹ * q ∈ M := by
  have hO : IsOpen (j '' (M : Set Q)ᶜ)ᶜ := (hM.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl
  have hC : Continuous fun z : E × Q => (z.1 * j z.2 * z.1⁻¹)⁻¹ * j z.2 := by fun_prop
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (e * j q * e⁻¹)⁻¹ * j q ∈ (j '' (M : Set Q)ᶜ)ᶜ) fun q _ =>
    (hO.preimage hC).mem_nhds (by
      rintro ⟨x, hx, e⟩
      have : x = 1 := hi (by simpa using e)
      exact hx (this ▸ M.one_mem))
  refine this.mono fun e he q => by_contra fun h => he q trivial ⟨_, h, by rw [map_mul, map_inv, hκ]⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
