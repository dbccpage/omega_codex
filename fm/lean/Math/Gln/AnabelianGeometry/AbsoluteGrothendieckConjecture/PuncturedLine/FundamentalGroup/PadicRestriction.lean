import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.LineOverCompletions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.MarkedRestriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Cardinality

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProLQuotientsDensityOne AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms NumberField IsDedekindDomain
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k}
  {ε : ℕ+ → Kb k} {m : ℕ} {x : Fin (m + 3) → E} [Algebra k ℚ_[p]] {ι : Kb k →+* Qb p} {y : Fin (m + 2) → ℚ_[p]}
  {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (RatFunc ℚ_[p]) Ω] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
  [IsAlgClosure (RatFunc ℚ_[p]) Ω] {ι0 : Qb p →+* Ω} {π : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E}

theorem as_lq (hε : Eps ε) (h0 : ∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c)
    (h : MpA pr ε x ℚ_[p] y (ι0.comp ι) π) (hx : ∀ c : Fin (m + 3), x c ∈ pr.ker) :
    ∃ φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* Gam pr p ι, (∀ γ, (φ γ : E × padicAbsGaloisGroup p).1 = π γ) ∧
      IsMarkedLineQuotient p (prT pr p ι) (fun c => ks ⟨x c, hx c⟩) y ι0 (fun M : ℕ+ => ι0 (ι (ε M))) φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have ho : IsEmbeddingOverBase (k := ℚ_[p]) ℚ_[p] ι0 := h0
  let r : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* padicAbsGaloisGroup p := dn_res ho
  have hr : ∀ γ s, ι0 (r γ s) = γ (ι0 s) := dn_res_spec ho
  have hg : ∀ γ ∈ Geo ℚ_[p] Ω, r γ = 1 := fun γ hγ =>
    AlgEquiv.ext fun s => ι0.injective ((hr γ s).trans (hγ _ (ge_ιalg s ho)))
  let φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* Gam pr p ι := (π.prod r).codRestrict _ fun γ z =>
    ι0.injective ((h3 γ z).trans (hr γ (ι z)).symm)
  have key : ∀ (ν : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (f : E) (c : Fin (m + 3)) (hf : f ∈ pr.ker), ν ∈ Geo ℚ_[p] Ω →
      π ν = f * x c * f⁻¹ → φ ν = ((ks ⟨f, hf⟩ * ks ⟨x c, hx c⟩ * (ks ⟨f, hf⟩)⁻¹ : (prT pr p ι).ker) : Gam pr p ι) :=
    fun ν f c hf a1 a2 => by
      rw [← map_inv, ← map_mul, ← map_mul]
      exact Subtype.ext (Prod.ext a2 (hg ν a1))
  refine ⟨φ, fun _ => rfl, h0, (h2.prodMk (dn_res_cont ho)).subtype_mk _, fun g => ?_, hr,
    fun γ hγ => Subtype.ext (Prod.ext (h4 γ hγ) (hg γ (as_out hγ).1)), as_sys (ι0.comp ι) hε, fun c => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := as_res_onto ho (g : E × padicAbsGaloisGroup p).2
    obtain ⟨δ, a1, a2⟩ := h7 _ (AbelianCover.gm_ker (g * (φ γ)⁻¹) (mul_inv_eq_one.2 hγ.symm))
    refine ⟨δ * γ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show π (δ * γ) = _
      rw [map_mul, a2]
      exact inv_mul_cancel_right _ _
    · show r (δ * γ) = _
      rw [map_mul, hg δ a1, one_mul]; exact hγ
  · obtain ⟨ν, f, a1, a2, a3⟩ := h5 c
    exact ⟨ν, _, a2, key ν f _ a1 a2.choose_spec.2.1.1 a3⟩
  · obtain ⟨ν, f, a1, a2, a3⟩ := h6
    exact ⟨ν, _, a2, key ν f _ a1 a2.choose_spec.2.2.1.1 a3⟩

theorem cofinalWeightConditions_of_isMarkedLineQuotient (hA : At_Cut p) (hC : LocalTheoremConverse p) (hp : p ≠ 2) (hc : Continuous pr) (hs : Function.Surjective pr)
    (hP : Pre0 pr.ker x) (hM : IsCyclotomicMarking pr x)
    (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c))
    (hy : Function.Injective y) {x' : Fin (m + 3) → (prT pr p ι).ker} (hx : Same pr x p ι x') {ζ : ℕ+ → Ω}
    {φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* Gam pr p ι} (h : IsMarkedLineQuotient p (prT pr p ι) x' y ι0 ζ φ) : CofinalWeightConditions pr p ι x' := by
  have : CompactSpace (Gam pr p ι) := isCompact_iff_compactSpace.1 (gm_isClosed hc).isCompact
  obtain ⟨KK, _, _, ac, j, a, -⟩ := hA (Gam pr p ι) (prT pr p ι) (m + 2) x' y Ω ι0 ζ φ hy h
  exact (hC hp ⊤ (Gam pr p ι) (prT pr p ι) 0 (m + 3) Fin.elim0 Fin.elim0 x' KK ac isOpen_univ continuous_padicRestrictionProj
    (padicRestrictionProj_surjective hs hι) (by omega) (by omega) (MarkedRestriction.gm_pre hP hx) (MarkedRestriction.gm_mk hc hM hx) a).2
end

theorem as_instP (hL : LineGroupIsMarkedExtension) (hA : At_Cut p) (hC : LocalTheoremConverse p) : PadicInstanceOfLocalHypotheses p := by
  intro hp Ω _ _ _ _ _ ι0 m y hy h0
  have hk : Cardinal.mk ℚ_[p] ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective).trans (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_card p).le
  obtain ⟨E, _, _, _, _, _, _, pr, ε, x, π, a1, a2, a3, a4, a5, a6⟩ := hL ℚ_[p] Ω ι0 m y hk hy h0
  obtain ⟨φ, b1, b2⟩ := as_lq (ι := RingHom.id (Qb p)) a2 h0 a1.1 a5.1
  have : CompactSpace (Gam pr p (RingHom.id (Qb p))) := isCompact_iff_compactSpace.1 (gm_isClosed a3).isCompact
  have hx : Same pr x p (RingHom.id (Qb p)) fun c => ks ⟨x c, a5.1 c⟩ := fun _ => rfl
  refine ⟨Gam pr p (RingHom.id (Qb p)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, prT pr p _, _, _, φ, b2, fun γ => Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (a1.2.2 γ), continuous_padicRestrictionProj,
    padicRestrictionProj_surjective a4 fun _ => rfl, MarkedRestriction.gm_pre a5 hx, MarkedRestriction.gm_mk a3 a6 hx, cofinalWeightConditions_of_isMarkedLineQuotient hA hC hp a3 a4 a5 a6 (fun _ => rfl) hy hx b2⟩
  · rw [← b1, h]; rfl
  · refine Subtype.ext (Prod.ext ((b1 γ).trans h) (AlgEquiv.ext fun z => ?_))
    have h1 := (φ γ).2 z
    rw [b1, h, map_one] at h1
    exact h1.symm

theorem as_instR (hR : Res_Cut) (hA : At_Cut p) (hC : LocalTheoremConverse p) (hT : LineWeightOneCharacters p) : PuncturedLineDegreeOneHypotheses p := by
  intro k _ _ Ω _ _ _ _ _ ι m y E _ _ _ _ _ _ pr ε x π _ v hy hL hε hc hs hP hM hp h1 h2
  obtain ⟨ι1, hι1⟩ := as_emb k ℚ_[p] (Qb p)
  obtain ⟨ι0, h0⟩ := as_emb ℚ_[p] ℚ_[p] (AlgebraicClosure (RatFunc ℚ_[p]))
  obtain ⟨π', h⟩ := exists_marked_baseChange (K := ℚ_[p]) (ι' := ι0.comp ι1) hR hε hL.1 fun c => (congrArg ι0 (hι1 c)).trans (h0 _)
  obtain ⟨φ, -, b⟩ := as_lq hε h0 h hP.1
  have hy' : Function.Injective fun c => algebraMap k ℚ_[p] (y c) := (algebraMap k ℚ_[p]).injective.comp hy
  exact ⟨hp, h1, h2, ι1, _, hι1, fun _ => rfl, cofinalWeightConditions_of_isMarkedLineQuotient hA hC hp hc hs hP hM hι1 hy' (fun _ => rfl) b,
    fun M _ => hT hp k E pr ε m x ι1 _ _ _ ι0 φ hε hc hs hP hM hι1 (fun _ => rfl) hy' b M⟩

theorem as_iff (hP : ProfiniteSurfaceGroupLocal.IsGaloisGroupUnramifiedOutside p) (hC : LocalTheoremConverse p) (hQ : CurveQuotientField p) : LocalTheoremEquivalence p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7
  refine ⟨hP hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7, fun h => ?_⟩
  obtain ⟨KK, _, _, ac, a⟩ := hQ Γ E π g n x True a2 h
  exact (hC hp Γ E π g n α β x KK ac a1 a2 a3 a4 a5 a6 a7 a).2

theorem puncturedRationalLineHypotheses_of_global (hL : LineGroupIsMarkedExtension) (hD : PuncturedLineGlobalHypotheses) (hR : ∀ (p : ℕ) [Fact p.Prime], PuncturedLineDegreeOneHypotheses p) (hQ : OddPrimesDensityOne) :
    PuncturedRationalLineHypotheses := by
  intro Ω _ _ _ _ _ ι m y hm hy hι
  obtain ⟨E, _, _, _, _, _, _, pr, ε, x, π, a1, a2, a3, a4, a5, a6⟩ := hL ℚ Ω ι m y
    (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum) hy hι
  obtain ⟨⟨d, b1, b2⟩, -⟩ := hD ℚ Ω ι m y E pr ε x π hy a1 a2 a3 a4 a5 a6
  obtain ⟨P, c1, c2⟩ := hQ
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, pr, ε, x, π, 1, P, d, a1,
    Or.inl (Module.finrank_self ℚ).symm, Or.inl ⟨by omega, by omega⟩, a2, a3, a4, a5, a6, b1, b2, c1, fun v hv => ?_⟩
  obtain ⟨p, _, d1, d2, d3⟩ := c2 v hv
  exact ⟨p, inferInstance, inferInstance, hR p ℚ Ω ι m y E pr ε x π v hy a1 a2 a3 a4 a5 a6 d1 d2 d3⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
