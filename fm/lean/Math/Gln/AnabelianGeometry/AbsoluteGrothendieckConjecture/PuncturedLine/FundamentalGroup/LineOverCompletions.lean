import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.LineOverField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GeneratorsAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.IntegralValuations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.Main

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights NumberField IsDedekindDomain
noncomputable section
set_option synthInstance.maxHeartbeats 200000

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k}
  {ε : ℕ+ → Kb k} {m : ℕ} {x : Fin (m + 3) → E}

theorem as_sys {Ω : Type} [Field Ω] (ι : Kb k →+* Ω) (hε : Eps ε) : Sys fun M : ℕ+ => ι (ε M) :=
  ⟨fun M => (hε.1 M).map_of_injective ι.injective, fun M N => by rw [← map_pow, hε.2]⟩

theorem full_and_fullInertia_of_marked {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K} {Ω : Type} [Field Ω] [Algebra K Ω]
    [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {ι : Kb k →+* Ω}
    {π : (Ω ≃ₐ[RatFunc K] Ω) →* E} (h : MpA pr ε x K y ι π) : Full pr ε x K y ∧ IsMarkedMapWithInfinity pr ε x K y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  refine ⟨⟨Ω, _, _, _, inferInstance, inferInstance, ι, π, h1, h2, h3,
    fun O a a1 a2 γ a3 => h4 γ ⟨O, a, a1, a2, a3⟩, fun c => ?_⟩,
    ⟨Ω, _, _, _, inferInstance, inferInstance, ι, π, h1, h2, h3, h4, h5, h6⟩⟩
  obtain ⟨ν, f, b1, ⟨O, b2, b3, b4⟩, b5⟩ := h5 c
  exact ⟨O, f, ν, b2, b1, b3, b4, b5⟩

variable [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω}
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω'] {ι' : Kb k →+* Ω'} {y : Fin (m + 2) → k}
  {π : (Ω ≃ₐ[RatFunc k] Ω) →* E}

theorem exists_marked_baseChange (hR : Res_Cut) (hε : Eps ε) (h : MpA pr ε x k y ι π) (hι' : IsEmbeddingOverBase K ι') :
    ∃ π' : (Ω' ≃ₐ[RatFunc K] Ω') →* E, MpA pr ε x K (fun c => algebraMap k K (y c)) ι' π' := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨J, res, r, r'⟩ := hR k Ω ι K Ω' ι' h1 hι'
  have s := as_sys ι hε
  have s' := as_sys ι' hε
  have key : ∀ (ν : Ω ≃ₐ[RatFunc k] Ω) (ν' : Ω' ≃ₐ[RatFunc K] Ω') (f z : E), f ∈ pr.ker → π ν = f * z * f⁻¹ →
      (∃ g ∈ Geo k Ω, res ν' = g * ν * g⁻¹) → ∃ f' ∈ pr.ker, π.comp res ν' = f' * z * f'⁻¹ := by
    rintro ν ν' f z hf e ⟨g, hg, e'⟩
    refine ⟨π g * f, mul_mem (co_geo h1 h3 ⟨g, hg⟩).2 hf, ?_⟩
    rw [MonoidHom.comp_apply, e', map_mul, map_mul, map_inv, e]; group
  refine ⟨π.comp res, hι', h2.comp r.cont, fun γ z => ?_, fun γ hγ => ?_, fun c => ?_, ?_, fun f hf => ?_⟩
  · rw [← r.cst, MonoidHom.comp_apply, h3, r.eqv, r.cst]
  · rcases r'.out _ y γ hγ with e | e
    · rw [MonoidHom.comp_apply, e, map_one]
    · exact h4 _ e
  · obtain ⟨ν, f, a1, a2, a3⟩ := h5 c
    obtain ⟨ν', b⟩ := (canonical_generators_exist_conj K Ω' _ (algebraMap k K (y c)) s'.1 s'.2).1
    obtain ⟨f', c1, c2⟩ := key ν ν' f _ a1 a3 ((canonical_generators_exist_conj k Ω _ (y c) s.1 s.2).2 _ _ a2 (r'.can ε _ ν' b))
    exact ⟨ν', f', c1, b, c2⟩
  · obtain ⟨ν, f, a1, a2, a3⟩ := h6
    obtain ⟨O, ν', b⟩ := exists_canonical_inertia_generator_at_infinity (K := K) (Ω := Ω') s'.1 s'.2
    have b' : CanI K (fun M : ℕ+ => ι' (ε M)) ν' := ⟨O, b.1.1, b.1.2, b.2.1, b.2.2.2⟩
    obtain ⟨f', c1, c2⟩ := key ν ν' f _ a1 a3 (generators_at_infinity_conj k Ω _ s.1 s.2 _ _ a2 (r'.canI ε ν' b'))
    exact ⟨ν', f', c1, b', c2⟩
  · obtain ⟨γ, a1, rfl⟩ := h7 f hf
    obtain ⟨γ', b1, rfl⟩ := r.onto γ a1
    exact ⟨γ', b1, rfl⟩
end

theorem as_emb (k : Type) [Field k] (K : Type) [Field K] [Algebra k K] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] : ∃ ι : Kb k →+* Ω, IsEmbeddingOverBase K ι := by
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  let ι' : Kb k →ₐ[k] Ω := IsAlgClosed.lift
  exact ⟨ι'.toRingHom, fun c => ι'.commutes c⟩

theorem as_instD (hR : Res_Cut) : PuncturedLineGlobalHypotheses := by
  intro k _ _ Ω _ _ _ _ _ ι m y E _ _ _ _ _ _ pr ε x π hy hL hε hc hs hP hM
  have hm := MarkedExtensions.markedExtensionProperties_main k E pr (m + 3) x (by omega) hc hs hP hM
  obtain ⟨d, hd⟩ := (MarkedExtensions.gr_ex k E pr ε m x hε hm).1
  refine ⟨⟨d, hd, val_classes_of_full hy hε hm (full_and_fullInertia_of_marked hL.1).1 hd⟩, fun v => ?_⟩
  obtain ⟨ι', hι'⟩ := as_emb k (v.adicCompletion k) (AlgebraicClosure (RatFunc (v.adicCompletion k)))
  obtain ⟨π', h⟩ := exists_marked_baseChange hR hε hL.1 hι'
  exact ⟨_, (algebraMap k (v.adicCompletion k)).injective.comp hy, full_and_fullInertia_of_marked h⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
