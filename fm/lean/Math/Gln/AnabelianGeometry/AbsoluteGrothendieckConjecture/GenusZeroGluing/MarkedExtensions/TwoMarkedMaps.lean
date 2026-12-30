import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.OuterAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps)

theorem co_iso {A B B' : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B]
    [Group B'] [TopologicalSpace B'] [T2Space B'] {p : A →* B} {p' : A →* B'} (h : Continuous p) (h' : Continuous p')
    (s : Function.Surjective p) (s' : Function.Surjective p') (hk : ∀ a : A, p' a = 1 ↔ p a = 1) :
    ∃ θ : B' ≃* B, Continuous θ ∧ ∀ a : A, θ (p' a) = p a := by
  have hker : p'.ker = p.ker := Subgroup.ext hk
  let θ : B' ≃* B := (QuotientGroup.quotientKerEquivOfSurjective p' s').symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective p s))
  have e : ∀ a : A, θ (p' a) = p a := fun a => by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective p' s').symm (p' a) = (a : A ⧸ p'.ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    show QuotientGroup.quotientKerEquivOfSurjective p s (QuotientGroup.quotientMulEquivOfEq hker
      ((QuotientGroup.quotientKerEquivOfSurjective p' s').symm (p' a))) = _
    rw [h1]; rfl
  refine ⟨θ, (h'.isClosedMap.isQuotientMap h' s').continuous_iff.2 ?_, e⟩
  have : (θ ∘ p' : A → B) = p := funext e
  rw [this]; exact h

section
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K] {Ω : Type} [Field Ω] [Algebra K Ω]

theorem co_alg {ι : Kb k →+* Ω} (h : IsEmbeddingOverBase K ι) (s : Kb k) : IsAlgebraic K (ι s) := by
  have h1 : IsAlgebraic k s := Algebra.IsAlgebraic.isAlgebraic s
  exact h1.ringHom_of_comp_eq (algebraMap k K) ι (algebraMap k K).injective (RingHom.ext fun c => (h c).symm)

variable [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]

theorem conj_mem_geo {η : Ω ≃ₐ[RatFunc K] Ω} (h : η ∈ Geo K Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) : γ * η * γ⁻¹ ∈ Geo K Ω := by
  intro z hz
  have h1 : IsAlgebraic K (γ⁻¹ z) := hz.algHom ((γ⁻¹.restrictScalars K).toAlgHom)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h _ h1]
  exact γ.apply_symm_apply z

variable {E : Type} [Group E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Ω} {π : (Ω ≃ₐ[RatFunc K] Ω) →* E}

omit [Algebra k K] [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem proj_eq_of_embedding_eq (h : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) {γ : Ω ≃ₐ[RatFunc K] Ω} {σ : AbsGaloisGroup₂ k}
    (hσ : ∀ s : Kb k, ι (σ s) = γ (ι s)) : pr (π γ) = σ :=
  AlgEquiv.ext fun s => ι.injective ((h γ s).trans (hσ s).symm)

noncomputable def co_geo (ho : IsEmbeddingOverBase K ι) (h : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) : Geo K Ω →* pr.ker :=
  (π.comp (Geo K Ω).subtype).codRestrict pr.ker fun γ => proj_eq_of_embedding_eq h fun s => (γ.2 _ (co_alg ho s)).symm
end

variable (l : ℕ) [Fact l.Prime]

theorem co_loc2 (hHopf : Hopf_Cut l) (hKer : Ker_Cut l) (hCan : Can_Cut) (hDcp : Dcp_Cut)
    (k : Type) [Field k] [NumberField k] (K : Type) [Field K] [Algebra k K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (n : ℕ)
    (z : Fin n → pr.ker) (z' : Fin n → pr'.ker) (y : Fin n → K) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E)
    (π' : (Ω ≃ₐ[RatFunc K] Ω) →* E') (hε : Eps ε) (ho : IsEmbeddingOverBase K ι) (hp : Continuous pr) (hp' : Continuous pr')
    (hy : Function.Injective y) (hz : Fre l z) (hz' : Fre l z') (hπ : IsMarkedMap pr ε z K y ι π) (hπ' : IsMarkedMap pr' ε z' K y ι π') :
    ∃ θ : pr'.ker ≃* pr.ker, (∀ γ ∈ Geo K Ω, ∃ f : pr'.ker, (f : E') = π' γ ∧ (θ f : E) = π γ) ∧
      Iso (EmbeddingDecompositionGroup K ι) pr pr' z z' θ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := co_cpt hp
  have := co_cpt hp'
  have := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure (K := K) (Ω := Ω)
  have : CompactSpace (Geo K Ω) := isCompact_iff_compactSpace.1 AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_geo_closed.isCompact
  have one : ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
      [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (z : Fin n → pr.ker) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E),
      Continuous pr → Fre l z → ∀ hπ : IsMarkedMap pr ε z K y ι π, Continuous (co_geo ho hπ.2.1) ∧
        Function.Surjective (co_geo ho hπ.2.1) ∧
        ∀ γ : Geo K Ω, co_geo ho hπ.2.1 γ = 1 ↔ InL l K y (γ : Ω ≃ₐ[RatFunc K] Ω) := by
    intro E _ _ _ _ _ _ pr z π hp hz hπ
    have := co_cpt hp
    have c : Continuous (co_geo ho hπ.2.1) := continuous_induced_rng.2 (hπ.1.comp continuous_subtype_val)
    have s : Function.Surjective (co_geo ho hπ.2.1) := by
      rw [← MonoidHom.range_eq_top]
      refine (hHopf pr.ker n z hz).1 _ (isCompact_range c).isClosed fun i => ?_
      obtain ⟨ν, f, ⟨O, -, h1, -⟩, h2⟩ := hπ.2.2.2 i
      exact ⟨_, ⟨⟨ν, h1.1⟩, rfl⟩, (isConj_iff.2 ⟨f, Subtype.ext h2.symm⟩).symm⟩
    exact ⟨c, s, hKer K Ω pr.ker n y z _ hy hz c s fun γ h => Subtype.ext (hπ.2.2.1 γ h)⟩
  obtain ⟨c, s, hk⟩ := one E pr z π hp hz hπ
  obtain ⟨c', s', hk'⟩ := one E' pr' z' π' hp' hz' hπ'
  obtain ⟨θ, hθ, e⟩ := co_iso c c' s s' fun γ => (hk' γ).trans (hk γ).symm
  refine ⟨θ, fun γ hγ => ⟨co_geo ho hπ'.2.1 ⟨γ, hγ⟩, rfl, by rw [e]; rfl⟩, hθ, fun i => ?_, fun e' he' => ?_⟩
  · obtain ⟨ν, f, h1, h2⟩ := hπ.2.2.2 i
    obtain ⟨ν', f', h1', h2'⟩ := hπ'.2.2.2 i
    obtain ⟨g, hg, hν⟩ := (hCan K Ω (fun M : ℕ+ => ι (ε M)) (y i)
      (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2])).2 ν ν' h1 h1'
    obtain ⟨O, -, h3, -⟩ := h1
    obtain ⟨O', -, h3', -⟩ := h1'
    have e1 : co_geo ho hπ.2.1 ⟨ν, h3.1⟩ = f * z i * f⁻¹ := Subtype.ext h2
    have e2 : co_geo ho hπ'.2.1 ⟨ν', h3'.1⟩ = f' * z' i * f'⁻¹ := Subtype.ext h2'
    have e3 : (⟨ν', h3'.1⟩ : Geo K Ω) = ⟨g, hg⟩ * ⟨ν, h3.1⟩ * (⟨g, hg⟩ : Geo K Ω)⁻¹ := Subtype.ext hν
    have e4 := e ⟨ν', h3'.1⟩
    rw [e2, e3, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, e1] at e4
    refine isConj_iff.2 ⟨f⁻¹ * (co_geo ho hπ.2.1 ⟨g, hg⟩)⁻¹ * θ f', ?_⟩
    calc _ = f⁻¹ * (co_geo ho hπ.2.1 ⟨g, hg⟩)⁻¹ * (θ f' * θ (z' i) * (θ f')⁻¹) * co_geo ho hπ.2.1 ⟨g, hg⟩ * f := by
          group
      _ = z i := by rw [e4]; group
  · obtain ⟨γ, hγ⟩ := hDcp k K Ω ι ho _ he'
    have h1 : e' * (π' γ)⁻¹ ∈ pr'.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, proj_eq_of_embedding_eq hπ'.2.1 hγ, mul_inv_cancel]
    obtain ⟨δ, hδ⟩ := s' ⟨_, h1⟩
    have h2 : π' (δ * γ) = e' := by
      have h3 : π' δ = e' * (π' γ)⁻¹ := congrArg Subtype.val hδ
      rw [map_mul, h3, inv_mul_cancel_right]
    refine ⟨π (δ * γ), ?_, fun f => ?_⟩
    · rw [← h2]
      exact proj_eq_of_embedding_eq hπ.2.1 (hπ'.2.1 _)
    · obtain ⟨η, rfl⟩ := s' f
      have e1 : MulAut.conjNormal e' (co_geo ho hπ'.2.1 η) = co_geo ho hπ'.2.1 ⟨_, conj_mem_geo η.2 (δ * γ)⟩ := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply, ← h2]
        show _ = π' (_ * _ * _)
        rw [map_mul π' _ (_)⁻¹, map_mul π' _ (η : Ω ≃ₐ[RatFunc K] Ω), map_inv]; rfl
      rw [e1, e, e]
      apply Subtype.ext
      rw [MulAut.conjNormal_apply]
      show π (_ * _ * _) = _
      rw [map_mul π _ (_)⁻¹, map_mul π _ (η : Ω ≃ₐ[RatFunc K] Ω), map_inv]; rfl

theorem co_loc (hHopf : Hopf_Cut l) (hKer : Ker_Cut l) (hCan : Can_Cut) (hDcp : Dcp_Cut) : Loc_Cut l := by
  intro k _ _ K _ _ Ω _ _ _ _ _ ι E _ _ _ _ _ _ E' _ _ _ _ _ _ pr pr' ε n z z' y π π' hε ho hp hp' hy hz hz' hπ hπ'
  obtain ⟨θ, -, h⟩ := co_loc2 l hHopf hKer hCan hDcp k K Ω ι E E' pr pr' ε n z z' y π π' hε ho hp hp' hy hz hz' hπ hπ'
  exact ⟨θ, h⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
