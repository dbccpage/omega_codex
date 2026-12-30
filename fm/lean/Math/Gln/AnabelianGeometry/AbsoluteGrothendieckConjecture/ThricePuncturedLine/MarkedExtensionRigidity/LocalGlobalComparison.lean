import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.TwoMarkedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GeneratorsAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.MaximalRankQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.Hopfian

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Gam uu)
open AbsoluteGrothendieck.L0 (Qb)
variable (l : ℕ) [Fact l.Prime]

theorem exists_ker_mulEquiv_localGroup (hBC : ConstantExtensionAtInfinity) (k : Type) [Field k] [NumberField k] [Algebra k ℚ_[l]] {ι : Kb k →+* Qb l}
    (hι : IsEmbeddingOverBase ℚ_[l] ι) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F} {x : Fin 3 → F} {ε : ℕ+ → Kb k}
    {h : ℤ_[l]ˣ} (hε : Eps ε) (hF : Fre l fun c : Fin 2 => x c.castSucc) (hL : IsLocalThreePointLineQuotient l ρ x (fun M => ι (ε M)) h)
    {Ω₀ : Type} [Field Ω₀] [Algebra k Ω₀] [Algebra (RatFunc k) Ω₀] [IsScalarTower k (RatFunc k) Ω₀]
    [IsAlgClosure (RatFunc k) Ω₀] {ι₀ : Kb k →+* Ω₀} (h₀ : IsEmbeddingOverBase k ι₀)
    {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] {pr' : E' →* AbsGaloisGroup₂ k} {z' : Fin 2 → pr'.ker} {π₀ : (Ω₀ ≃ₐ[RatFunc k] Ω₀) →* E'}
    (hp' : Continuous pr') (hz' : Fre l z') (hM : IsMarkedMap pr' ε z' k (![0, 1] : Fin 2 → k) ι₀ π₀) :
    ∃ θ : pr'.ker ≃* F, Continuous θ ∧
      (∀ c : Fin 2, ∃ f y : F, IsPadicPower₂ l (x c.castSucc) (h : ℤ_[l]) y ∧ θ (z' c) = f * y * f⁻¹) ∧
      (∃ (ν : Ω₀ ≃ₐ[RatFunc k] Ω₀) (f' : pr'.ker) (f y : F), CanI k (fun M : ℕ+ => ι₀ (ε M)) ν ∧ (f' : E') = π₀ ν ∧
        IsPadicPower₂ l (x 2) (h : ℤ_[l]) y ∧ θ f' = f * y * f⁻¹) ∧
      ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e' : E', (e', (σ : padicAbsGaloisGroup l)) ∈ Gam pr' l ι ∧
        ∀ f : pr'.ker, θ (MulAut.conjNormal e' f) = ρ σ (θ f) := by
  obtain ⟨Ω, _, _, _, _, _, j, π, c, s, hout, hT, hm, νI, fI, yI, i1, i2, i3⟩ := hL
  have := co_cpt hp'
  have := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure (K := ℚ_[l]) (Ω := Ω)
  have : CompactSpace (Geo ℚ_[l] Ω) := isCompact_iff_compactSpace.1 AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_geo_closed.isCompact
  let ι' : Kb k →+* Ω := j.toRingHom.comp ι
  have ho : IsEmbeddingOverBase ℚ_[l] ι' := fun a => by
    show j (ι _) = _
    rw [hι a, j.commutes]
  have hy : Function.Injective (![0, 1] : Fin 2 → ℚ_[l]) := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨π', hπ', hI⟩ := hBC k Ω₀ ι₀ ℚ_[l] Ω ι' E' pr' ε 0 z' ![0, 1] ![0, 1] π₀ hε h₀ ho hy
    (fun i => by fin_cases i <;> simp [uu]) hM
  have c' : Continuous (co_geo ho hπ'.2.1) := continuous_induced_rng.2 (hπ'.1.comp continuous_subtype_val)
  have s' : Function.Surjective (co_geo ho hπ'.2.1) := by
    rw [← MonoidHom.range_eq_top]
    refine eq_top_of_isConj_basis l hz' _ (isCompact_range c').isClosed fun i => ?_
    obtain ⟨ν, f, ⟨O, -, h1, -⟩, h2⟩ := hπ'.2.2.2 i
    exact ⟨_, ⟨⟨ν, h1.1⟩, rfl⟩, (isConj_iff.2 ⟨f, Subtype.ext h2.symm⟩).symm⟩
  have hk' := ge_ker l (free_pro_l_hopfian l) ℚ_[l] Ω pr'.ker 2 _ z' _ hy hz' c' s' fun γ h => Subtype.ext (hπ'.2.2.1 γ h)
  have hk := ge_ker l (free_pro_l_hopfian l) ℚ_[l] Ω F 2 _ _ π hy hF c s hout
  obtain ⟨θ, hθ, e⟩ := co_iso c c' s s' fun γ => (hk' γ).trans (hk γ).symm
  refine ⟨θ, hθ, fun i => ?_, ?_, fun σ => ?_⟩
  · obtain ⟨ν, f, y, h1, hp, h2⟩ := hm i
    obtain ⟨ν', f', h1', h2'⟩ := hπ'.2.2.2 i
    obtain ⟨g, hg, hν⟩ := (canonical_generators_exist_conj ℚ_[l] Ω (fun M : ℕ+ => ι' (ε M)) _
      (fun M => (hε.1 M).map_of_injective ι'.injective) (fun M N => by rw [← map_pow, hε.2])).2 ν ν' h1 h1'
    obtain ⟨O', -, h3', -⟩ := h1'
    have e2 : co_geo ho hπ'.2.1 ⟨ν', h3'.1⟩ = f' * z' i * f'⁻¹ := Subtype.ext h2'
    have e3 : (⟨ν', h3'.1⟩ : Geo ℚ_[l] Ω) = ⟨g, hg⟩ * ν * (⟨g, hg⟩ : Geo ℚ_[l] Ω)⁻¹ := Subtype.ext hν
    have e4 := e ⟨ν', h3'.1⟩
    rw [e2, e3, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h2] at e4
    refine ⟨(θ f')⁻¹ * π ⟨g, hg⟩ * f, y, hp, ?_⟩
    calc _ = (θ f')⁻¹ * (θ f' * θ (z' i) * (θ f')⁻¹) * θ f' := by group
      _ = _ := by rw [e4]; group
  · obtain ⟨ν, n1, n2⟩ := hI νI i1
    exact ⟨ν, co_geo ho hπ'.2.1 νI, fI, yI, n1, n2, i2, by rw [e, i3]⟩
  · obtain ⟨T, t1, t2⟩ := hT σ
    refine ⟨π' T, fun a => j.toRingHom.injective ?_, fun f => ?_⟩
    · show ι' (pr' (π' T) a) = j ((σ : padicAbsGaloisGroup l) (ι a))
      rw [hπ'.2.1, ← t1]; rfl
    · obtain ⟨η, rfl⟩ := s' f
      have e1 : MulAut.conjNormal (π' T) (co_geo ho hπ'.2.1 η) = co_geo ho hπ'.2.1 ⟨_, conj_mem_geo η.2 T⟩ := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply]
        show _ = π' (_ * _ * _)
        rw [map_mul π' _ (_)⁻¹, map_mul π' _ (η : Ω ≃ₐ[RatFunc ℚ_[l]] Ω), map_inv]; rfl
      rw [e1, e, e]
      exact t2 η _ rfl

end AbsoluteGrothendieck.ThricePuncturedLine
