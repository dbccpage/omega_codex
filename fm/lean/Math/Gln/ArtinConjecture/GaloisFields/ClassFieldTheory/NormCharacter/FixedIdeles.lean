import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleNorms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.BiquadraticNormGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole

open NumberField IsDedekindDomain AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {F₀ F k K : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F]
variable [Field k] [NumberField k] [Field K] [NumberField K]
variable [Algebra F₀ F] [Algebra F₀ k] [Algebra F K] [Algebra k K]

theorem emb_norm {M L : Type} [Field M] [NumberField M] [Field L] [NumberField L] [Algebra M L] (τ : M →+* ℂ) (a : L)
    (ha : a ≠ 0) :
    τ (Algebra.norm M a) = ∏ σ ∈ Finset.univ.filter (fun σ : L →+* ℂ => σ.comp (algebraMap M L) = τ), σ a := by
  have h := congrArg (fun x : IdeleGroup₃ M => (embeddingComponent x τ : ℂ)) (relativeIdeleNorm_principal (K := M) (Units.mk0 a ha))
  simp only [embeddingComponent_ratI, embeddingComponent_nmI] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · rw [← Finset.prod_filter, Units.coe_prod]
    exact Finset.prod_congr rfl fun σ _ => embeddingComponent_ratI _ _

theorem norm_square (sq : ∀ x : F₀, algebraMap F K (algebraMap F₀ F x) = algebraMap k K (algebraMap F₀ k x))
    (d : k) (d2 : ∃ e : F₀, algebraMap F₀ k e = d ^ 2)
    (genk : ∀ x : k, ∃ u v : F₀, x = algebraMap F₀ k u + algebraMap F₀ k v * d)
    (genK : ∀ x : K, ∃ u v : F, x = algebraMap F K u + algebraMap F K v * algebraMap k K d)
    (g : K ≃ₐ[F] K) (hg : g (algebraMap k K d) = -algebraMap k K d)
    (a : F) : Algebra.norm k (algebraMap F K a) = algebraMap F₀ k (Algebra.norm F₀ a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let τ : k →+* ℂ := Classical.choice inferInstance
  apply τ.injective
  rw [emb_norm τ _ (by simpa using ha), show τ (algebraMap F₀ k (Algebra.norm F₀ a))
    = τ.comp (algebraMap F₀ k) (Algebra.norm F₀ a) from rfl, emb_norm _ _ ha]
  refine Finset.prod_bij (fun σ _ => σ.comp (algebraMap F K)) (fun σ h => ?_) (fun σ h σ' h' e => ?_)
    (fun φ h => ?_) fun σ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [← h]
    exact RingHom.ext fun x => congrArg σ (sq x)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    refine RingHom.ext fun x => ?_
    obtain ⟨u, v, rfl⟩ := genK x
    rw [map_add, map_mul, map_add, map_mul]
    exact congrArg₂ _ (RingHom.congr_fun e u) (congrArg₂ _ (RingHom.congr_fun e v)
      ((RingHom.congr_fun h d).trans (RingHom.congr_fun h' d).symm))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    let σ : K →+* ℂ := ComplexEmbedding.lift K φ
    have hσ : σ.comp (algebraMap F K) = φ := ComplexEmbedding.lift_comp_algebraMap K φ
    obtain ⟨σ', h1, h2⟩ : ∃ σ' : K →+* ℂ, σ'.comp (algebraMap F K) = φ ∧ σ' (algebraMap k K d) = τ d := by
      have s2 : σ (algebraMap k K d) ^ 2 = τ d ^ 2 := by
        obtain ⟨e, he⟩ := d2
        rw [← map_pow, ← map_pow, ← he, ← map_pow, ← he, ← sq]
        exact (RingHom.congr_fun hσ _).trans (RingHom.congr_fun h e)
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ s2 with s | s
      · exact ⟨σ, hσ, s⟩
      · refine ⟨σ.comp g.toRingEquiv.toRingHom, ?_, ?_⟩
        · rw [← hσ]
          exact RingHom.ext fun x => congrArg σ (g.commutes x)
        · show σ (g (algebraMap k K d)) = τ d
          rw [hg, map_neg, s, neg_neg]
    refine ⟨σ', RingHom.ext fun x => ?_, h1⟩
    obtain ⟨u, v, rfl⟩ := genk x
    show σ' (algebraMap k K _) = τ _
    rw [map_add, map_mul, map_add, map_mul, map_add, map_mul, ← sq, ← sq, h2]
    exact congrArg₂ _ ((RingHom.congr_fun h1 _).trans (RingHom.congr_fun h u))
      (congrArg (· * τ d) ((RingHom.congr_fun h1 _).trans (RingHom.congr_fun h v)))

theorem inc_two {M L : Type} [Field M] [NumberField M] [Field L] [NumberField L] [Algebra M L] [IsGalois M L]
    {g : L ≃ₐ[M] L} (hg : ∀ x, x ∈ Subgroup.zpowers g) (h2 : g * g = 1) (h1 : g ≠ 1) (x : IdeleGroup₃ L) :
    iI M L (nmI M x) = x * cjI g.toRingEquiv x := by
  rw [NonSolubleDescent.CoboundaryLemmas.ideleIncl_norm_eq_prod_conj hg, orderOf_eq_prime (p := 2) (by rw [pow_two, h2]) h1]
  simp [Finset.prod_range_succ]

theorem descend_sq (sq : ∀ x : F₀, algebraMap F K (algebraMap F₀ F x) = algebraMap k K (algebraMap F₀ k x))
    (d : k) (hd : d ≠ 0) (d2 : ∃ e : F₀, algebraMap F₀ k e = d ^ 2)
    (genk : ∀ x : k, ∃ u v : F₀, x = algebraMap F₀ k u + algebraMap F₀ k v * d)
    (genK : ∀ x : K, ∃ u v : F, x = algebraMap F K u + algebraMap F K v * algebraMap k K d)
    [IsGalois F K] [IsGalois F₀ k] (g : K ≃ₐ[F] K) (g0 : k ≃ₐ[F₀] k)
    (hg : g (algebraMap k K d) = -algebraMap k K d) (hg0 : g0 d = -d)
    (z : IdeleGroup₃ K) (hz : cjI g.toRingEquiv z = z) (u : IdeleGroup₃ k) (x : F₀ˣ)
    (h : nmI k z = u * cjI g0.toRingEquiv u * principalIdele₂ k (Units.map (algebraMap F₀ k).toMonoidHom x)) :
    ∃ (w : IdeleGroup₃ K) (a : Fˣ), z = w * cjI g.toRingEquiv w * principalIdele₂ K (Units.map (algebraMap F K).toMonoidHom a) := by
  have hD : algebraMap k K d ≠ 0 := by simpa using hd
  have n0 : g0 d ≠ d := by rw [hg0]; exact neg_ne_self.2 hd
  have n1 : g (algebraMap k K d) ≠ algebraMap k K d := by rw [hg]; exact neg_ne_self.2 hD
  have gen0 : ∀ y, y ∈ Subgroup.zpowers g0 := fun y => by
    have hy : y d = d ∨ y d = -d := by
      refine eq_or_eq_neg_of_sq_eq_sq _ _ ?_
      obtain ⟨e, he⟩ := d2
      rw [← map_pow, ← he, AlgEquiv.commutes]
    rcases hy with hy | hy
    · rw [show y = 1 from AlgEquiv.ext fun t => by obtain ⟨p, q, rfl⟩ := genk t; simp [hy]]
      exact one_mem _
    · rw [show y = g0 from AlgEquiv.ext fun t => by obtain ⟨p, q, rfl⟩ := genk t; simp [hy, hg0]]
      exact Subgroup.mem_zpowers _
  have gen1 : ∀ y, y ∈ Subgroup.zpowers g := fun y => by
    have hy : y (algebraMap k K d) = algebraMap k K d ∨ y (algebraMap k K d) = -algebraMap k K d := by
      refine eq_or_eq_neg_of_sq_eq_sq _ _ ?_
      obtain ⟨e, he⟩ := d2
      rw [← map_pow, ← map_pow, ← he, ← sq, AlgEquiv.commutes]
    rcases hy with hy | hy
    · rw [show y = 1 from AlgEquiv.ext fun t => by obtain ⟨p, q, rfl⟩ := genK t; simp [hy]]
      exact one_mem _
    · rw [show y = g from AlgEquiv.ext fun t => by obtain ⟨p, q, rfl⟩ := genK t; simp [hy, hg]]
      exact Subgroup.mem_zpowers _
  have sq0 : g0 * g0 = 1 := AlgEquiv.ext fun t => by
    obtain ⟨p, q, rfl⟩ := genk t
    simp [AlgEquiv.mul_apply, hg0]
  have sq1 : g * g = 1 := AlgEquiv.ext fun t => by
    obtain ⟨p, q, rfl⟩ := genK t
    simp [AlgEquiv.mul_apply, hg]
  have ne0 : g0 ≠ 1 := fun e => n0 (by rw [e]; rfl)
  have ne1 : g ≠ 1 := fun e => n1 (by rw [e]; rfl)
  obtain ⟨y, rfl⟩ := NonSolubleDescent.CoboundaryLemmas.exists_iI_eq_of_cjI_fixed gen1 hz
  rw [ideleNorm_baseChange (norm_square sq d d2 genk genK g hg), ← inc_two gen0 sq0 ne0 u, ← iI_ratI_eq_ratI_map, ← map_mul] at h
  have h' := CyclicBaseChange.TemperedSphericalNoPole.iI_injective h
  rw [mul_comm] at h'
  have d0 : ∀ e : F₀, algebraMap F₀ k e ≠ d := fun e he => n0 (by rw [← he, AlgEquiv.commutes])
  have dF : ∀ e : F, algebraMap F K e ≠ algebraMap k K d := fun e he => n1 (by rw [← he, AlgEquiv.commutes])
  obtain ⟨a, b, rfl⟩ := pull sq d d2 d0 dF genk genK y x u h'
  exact ⟨b, a, by rw [map_mul, iI_ratI_eq_ratI_map, inc_two gen1 sq1 ne1, mul_comm]⟩

end ArtinGaloisProofs.CharacterNormComposite
