import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.MapToGaloisGroup
open NumberField Matrix Complex
open scoped Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter (W)
namespace GaloisRepInfinitePlaces
open WeilToGaloisMap
section
variable {F : Type} [Field F] {N : ℕ}
def rp {Γ G : Type} [Monoid Γ] [Group G] (m : Γ →* G) (r : G →* GL (Fin N) ℂ) : Representation ℂ Γ (Fin N → ℂ) where
  toFun x := (r (m x)).val.mulVecLin
  map_one' := by simp; rfl
  map_mul' x y := by simp [Matrix.mulVecLin_mul]; rfl
theorem matrixRepComp_apply {Γ G : Type} [Monoid Γ] [Group G] (m : Γ →* G) (r : G →* GL (Fin N) ℂ) (x : Γ) (z : Fin N → ℂ) :
    rp m r x z = (r (m x)).val *ᵥ z := rfl
theorem complexCharacter_zero_zero (z : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter 0 0 z = 1 := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
theorem cls0 (θ : AlgebraicClosure F →+* ℂ) (d : W (θ.comp (algebraMap F _)) →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hd : ∀ x, Rel θ x.1 (d x)) (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ) (c : ℍˣ → ℂ)
    (h1 : ∀ x : W (θ.comp (algebraMap F _)), InC x.1 → (N : ℂ) = c x.1)
    (h2 : ∀ x : W (θ.comp (algebraMap F _)), InJ x.1 → (r (d x)).val.trace = c x.1) : Cls (rp d r) c := by
  have one : ∀ x : W (θ.comp (algebraMap F _)), InC x.1 → d x = 1 := fun x hx => rel_uniq θ (hd x) (rel_one_of_inC θ hx)
  refine ⟨⟨Fin N, inferInstance, Pi.basisFun ℂ (Fin N), 0, 0, fun x z a e => ?_⟩, fun x => ?_⟩
  · have hx : InC x.1 := (WeilGroupStructure.inC_iff_exists_eq_coe _).2 ⟨z, e⟩
    rw [matrixRepComp_apply, one x hx, map_one, Units.val_one, one_mulVec, show ArchimedeanLanglandsParameter.complexQuasiCharacter ((0 : Fin N → ℤ) a) ((0 : Fin N → ℂ) a) z = 1 from complexCharacter_zero_zero z, one_smul]
  · have tr : LinearMap.trace ℂ (Fin N → ℂ) (rp d r x) = (r (d x)).val.trace := by
      show LinearMap.trace ℂ (Fin N → ℂ) (r (d x)).val.mulVecLin = _
      rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
    rw [tr]
    rcases WeilGroupStructure.cases _ x with hx | hx
    · rw [one x hx, ← h1 x hx]; simp
    · exact h2 x hx
theorem ofEquiv {Γ : Type} [Monoid Γ] (a b : Representation ℂ Γ (Fin N → ℂ)) (e : a.Equiv b) :
    ∃ X : GL (Fin N) ℂ, ∀ x z, b x (X.val *ᵥ z) = X.val *ᵥ a x z := by
  let l : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := e.toLinearEquiv
  refine ⟨⟨LinearMap.toMatrix' l.toLinearMap, LinearMap.toMatrix' l.symm.toLinearMap, ?_, ?_⟩, fun x z => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · simp only [LinearMap.toMatrix'_mulVec]
    exact (Representation.IntertwiningMap.isIntertwining a b e.toIntertwiningMap x z).symm
theorem re_iff {k K : Type} [Field k] [Field K] (σ : k ≃+* K) (τ : K →+* ℂ) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal ↔ IsRealEmbedding τ := by
  unfold IsRealEmbedding
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    refine RingHom.ext fun b => ?_
    obtain ⟨a, rfl⟩ := σ.surjective b
    exact RingHom.congr_fun h a
  · intro h
    exact RingHom.ext fun a => RingHom.congr_fun h (σ a)
end
theorem complexTrace_replicate_zero (N : ℕ) (x : ℍˣ) : trC (Multiset.replicate N 0) x = N := by
  simp [trC, Multiset.map_replicate, Multiset.sum_replicate, complexCharacter_zero_zero]
theorem conjParameter_replicate_zero (N : ℕ) : AdmissibleField.In.cjC (Multiset.replicate N (0 : ℤ × ℂ)) = Multiset.replicate N 0 := by
  simp [AdmissibleField.In.cjC, Multiset.map_replicate]
  rfl
theorem atEm_eq_replicate_zero_of_not_isReal {k : CharactersWithLocalConditions.Fld} [NumberField k] (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) (N : ℕ) (hr : ¬ (InfinitePlace.mk t).IsReal)
    (h : ∀ w, φ.co w = Multiset.replicate N 0) : AdmissibleField.In.atEm φ t = Multiset.replicate N 0 := by
  unfold AdmissibleField.In.atEm
  rw [dif_neg hr]
  split_ifs
  · exact h _
  · rw [h, conjParameter_replicate_zero]
theorem conj_at {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] {N : ℕ} (σ : k ≃+* F)
    (j : AlgebraicClosure F ≃+* CharactersWithLocalConditions.Qb) (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ)
    (ρ : CharactersWithLocalConditions.Gal k →* WeilDeligneTheory.Mat N ℂ) (hG : WeilDeligneDictionary.IsGaloisRepTransport σ j r ρ) (θ : AlgebraicClosure F →+* ℂ)
    (c : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (hc : ∀ y, θ (c y) = starRingEnd ℂ (θ y)) :
    ∃ g : CharactersWithLocalConditions.Gal k, WeilDeligneTheory.IsConjAt k (InfinitePlace.mk ((θ.comp (algebraMap F _)).comp σ.toRingHom)) g ∧ ρ g = (r c).val := by
  have hs : ∀ a : k, j.symm (a : CharactersWithLocalConditions.Qb) = algebraMap F _ (σ a) := fun a => by rw [← hG.1 a, j.symm_apply_apply]
  let g₀ : CharactersWithLocalConditions.G := ((j.symm.trans c.toRingEquiv).trans j).toRatAlgEquiv
  have ga : ∀ z, g₀ z = j (c (j.symm z)) := fun z => rfl
  have hg : g₀ ∈ CharactersWithLocalConditions.Gal k := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [ga, show x = ((⟨x, hx⟩ : k) : CharactersWithLocalConditions.Qb) from rfl, hs, c.commutes, hG.1]
  refine ⟨⟨g₀, hg⟩, ⟨θ.comp j.symm.toRingHom, ?_, fun z => ?_⟩, hG.2 _ c fun z => ?_⟩
  · congr 1
    exact RingHom.ext fun a => congrArg θ (hs a)
  · show θ (j.symm (g₀ z)) = starRingEnd ℂ (θ (j.symm z))
    rw [ga, j.symm_apply_apply, hc]
  · show j (c z) = g₀ (j z)
    rw [ga, j.symm_apply_apply]
end GaloisRepInfinitePlaces
open GaloisRepInfinitePlaces WeilToGaloisMap in
theorem iGal (h : ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.GaloisArchimedeanArtinCompat := by
  intro k _ F _ _ σ N r j ρ φ φ' hG hF hA θ
  obtain ⟨d, hd, -⟩ := exD θ
  have key : Nonempty ((rp d r).Equiv (φ.inf (θ.comp (algebraMap F _)))) := by
    have hP := hF.2 (θ.comp (algebraMap F _))
    by_cases hr : IsRealEmbedding (θ.comp (algebraMap F _))
    · have hm := (re_iff σ _).2 hr
      obtain ⟨c, hc⟩ := conj_ex θ hr
      obtain ⟨g, hg, hgc⟩ := conj_at σ j r ρ hG θ c hc
      obtain ⟨a, b, hab, htr, hre⟩ := hA.1 ⟨_, hm⟩ g hg
      have cl : Cls (φ.inf (θ.comp (algebraMap F _))) (trR (artinRealParameter₂ a b)) := by
        rw [artinRealParameter₂, ← hre]; exact hP.1 hm
      have hart := h.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a b
      refine h.w2 _ _ _ _ _ _ _ (cls0 θ d hd r _ (fun x hx => ?_) fun x hx => ?_) cl
      · rw [hart, if_pos hx, ← hab]; push_cast; rfl
      · rw [hart, if_neg fun e => WeilGroupStructure.not_both e hx, rel_uniq θ (hd x) (rel_conj_of_inJ θ hx hc), ← hgc, htr]
    · have hm : ¬ _ := fun e => hr ((re_iff σ _).1 e)
      have cl := hP.2 hm
      rw [atEm_eq_replicate_zero_of_not_isReal φ' _ N hm hA.2] at cl
      refine h.w2 _ _ _ _ _ _ _ (cls0 θ d hd r _ (fun x _ => (complexTrace_replicate_zero N _).symm) fun x hx => ?_) cl
      exact (WeilGroupStructure.not_both (WeilGroupStructure.inC_of_not_isRealEmbedding hr x) hx).elim
  obtain ⟨e⟩ := key
  obtain ⟨X, hX⟩ := ofEquiv _ _ e
  refine ⟨X, fun w g hg z => ?_⟩
  have : g = d w := rel_uniq θ hg (hd w)
  rw [hX, this]
  rfl
end ArchimedeanWeilGroup
end
