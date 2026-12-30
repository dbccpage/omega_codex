import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeExtensionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Imm uu)
variable (l : ℕ) [Fact l.Prime]

theorem freeProLExtensionGluing_of_hyps (hTH : AbsoluteGrothendieck.DegreeOnePrimeRigidity.TH_Cut) (hImm : AbsoluteGrothendieck.LocalLinesDensityOne.CompletionIsImmediate) (hBC : ConstantExtensionAffine) (hNE : AuxiliaryStatement l)
    (hDens : DecompositionGroupsDensityOne l) (hEx : Ex_Cut l) (hLoc : Loc_Cut l) : FreeProLExtensionGluing l := by
  intro k _ _ E _ _ _ _ _ _ pr ε m z P p hε hMX hFre hP hF Ω _ _ _ _ _ ι ho
  have hp : Function.Injective p := by
    obtain ⟨v, hv⟩ := (hTH k P hP).2.nonempty
    obtain ⟨y, _, _, _, _, _, _, _, _, hy, hu, -⟩ := hF v hv
    intro i j hij
    have h1 : uu y 0 i = uu y 0 j := by rw [hu, hu, hij]
    have h2 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hy e) (by simp)
    exact hy (sub_left_inj.1 ((div_left_inj' h2).1 h1))
  obtain ⟨E', _, _, _, _, _, _, pr', z', π', hMX', hFre', hMp', hs', hk'⟩ := hEx k Ω ι ε m p hε ho hp
  have loc : ∀ v ∈ P, ∃ D : Subgroup (AbsGaloisGroup₂ k), (∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (w : Valuation K (WithZero (Multiplicative ℤ))) (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω),
      Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D = EmbeddingDecompositionGroup K ι) ∧ ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' z z' θ := by
    intro v hv
    obtain ⟨y, Ω', _, _, _, _, _, ι', π, hy, hu, f1, hM⟩ := hF v hv
    refine ⟨EmbeddingDecompositionGroup (v.adicCompletion k) ι', ⟨_, _, _, _, Ω', _, _, ι', hImm k v, f1, rfl⟩, ?_⟩
    obtain ⟨π'', h''⟩ := hBC k Ω ι (v.adicCompletion k) Ω' ι' E' pr' ε m z' p y π' hε ho f1 hy hu hMp'
    exact hLoc k (v.adicCompletion k) Ω' ι' E E' pr pr' ε (m + 2) z z' y π π'' hε f1 hMX.1 hMX'.1 hy hFre hFre' hM h''
  choose! D hD1 hD2 using loc
  obtain ⟨hχ, hcov⟩ := hDens k P D hP hD1
  obtain ⟨Φ, ⟨c1, c2, c3⟩, -⟩ := hNE (AbsGaloisGroup₂ k) (chi l k) E E' pr pr' (m + 2) m z z' id ⊤ _ hχ hFre hMX hMX' hcov
    (by rintro _ ⟨v, hv, -, rfl⟩; exact hD2 v hv)
  refine ⟨Φ.toMonoidHom.comp π', ⟨c1.comp hMp'.1, fun γ s => ?_, fun γ h => ?_, fun c => ?_⟩,
    Φ.surjective.comp hs', fun γ => ?_⟩
  · show ι (pr (Φ (π' γ)) s) = _
    rw [c2, hMp'.2.1]
  · rw [MonoidHom.comp_apply, hMp'.2.2.1 γ h, map_one]
  · obtain ⟨ν, f, h1, h2⟩ := hMp'.2.2.2 c
    obtain ⟨t, ht, h3⟩ := c3 c
    refine ⟨ν, ⟨Φ f * t, pr.ker.mul_mem (by rw [MonoidHom.mem_ker, c2]; exact f.2) ht⟩, h1, ?_⟩
    show Φ (π' ν) = Φ f * t * z c * (Φ f * t)⁻¹
    rw [h2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, h3]
    group
  · rw [← hk']
    exact map_eq_one_iff Φ Φ.injective

theorem co_emb (k : Type) [Field k] (K : Type) [Field K] [Algebra k K] :
    ∃ ι : Kb k →+* AlgebraicClosure (RatFunc K), IsEmbeddingOverBase K ι := by
  letI : Algebra k (AlgebraicClosure (RatFunc K)) :=
    ((algebraMap K (AlgebraicClosure (RatFunc K))).comp (algebraMap k K)).toAlgebra
  let j : Kb k →ₐ[k] AlgebraicClosure (RatFunc K) := IsAlgClosed.lift
  exact ⟨j.toRingHom, fun c => j.commutes c⟩

theorem freeProLExtensionGluingInstance_of_hyps (hBC : ConstantExtensionAffine) (hEx : Ex_Cut l) : FreeProLExtensionGluingInstance l := by
  intro k _ _ m p ε hε p0 p1 hp
  obtain ⟨ι, ho⟩ := co_emb k k
  obtain ⟨E, _, _, _, _, _, _, pr, z, π, h1, h2, h3, -, -⟩ := hEx k _ ι ε m p hε ho hp
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, pr, z, h1, h2, fun v => ?_⟩
  obtain ⟨ι', ho'⟩ := co_emb k (v.adicCompletion k)
  have hy : Function.Injective fun j => algebraMap k (v.adicCompletion k) (p j) :=
    (algebraMap k (v.adicCompletion k)).injective.comp hp
  have hu : ∀ j : Fin (m + 2), uu (fun j => algebraMap k (v.adicCompletion k) (p j)) 0 j =
      algebraMap k (v.adicCompletion k) (p j) := fun j => by simp [uu, p0, p1]
  obtain ⟨π', h'⟩ := hBC k _ ι (v.adicCompletion k) _ ι' E pr ε m z p _ π hε ho ho' hy hu h3
  exact ⟨_, _, _, _, _, inferInstance, inferInstance, ι', π', hy, hu, ho', h'⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
