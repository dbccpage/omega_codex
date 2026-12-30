import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory InfinitePlace
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexPlaceConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ComplexPlaces

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

lemma inf_iff (w : InfinitePlace K) (τ : K →+* ℂ) (hτ : InfinitePlace.mk τ = w) (φ : G K n → ℂ) (l : Multiset ℂ) :
    HasInfinitesimalCharacter τ φ l ↔ (∀ e : w.Completion ≃+* ℝ, InfAt (infinitePlaceEmbedding w e) φ l) ∧
      ∀ e : w.Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) → InfAt (infinitePlaceEmbedding w e) φ l := by
  subst hτ; rfl

lemma no_real (w : InfinitePlace K) (hw : w.IsComplex) (e : w.Completion ≃+* ℝ) : False := by
  set f : ℂ ≃+* ℝ := (Completion.ringEquivComplexOfIsComplex hw).symm.trans e
  have h : f Complex.I * f Complex.I = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f Complex.I)]

lemma conjGL_involutive (h : GL (Fin n) ℂ) : cjG n (cjG n h) = h := by
  apply Units.ext; ext a b
  simp [cjG]

lemma jc (w : InfinitePlace K) (e : w.Completion ≃+* ℂ) :
    (infinitePlaceEmbedding w (e.trans (starRingAut : ℂ ≃+* ℂ)) : GL (Fin n) ℂ →* G K n) = (infinitePlaceEmbedding w e).comp (cjG n) := by
  ext h a b
  simp [infinitePlaceEmbedding, emb, cjG, Matrix.sub_apply, Matrix.one_apply]
  refine congrArg₂ _ rfl ?_
  split_ifs
  · show ((Pi.single (M := fun w : InfinitePlace K => w.Completion) w (e.symm (star (1 : ℂ))), 0) : Ad K) = (Pi.single (M := fun w : InfinitePlace K => w.Completion) w (e.symm 1), 0)
    rw [star_one]; rfl
  · show ((Pi.single (M := fun w : InfinitePlace K => w.Completion) w (e.symm (star (0 : ℂ))), 0) : Ad K) = (Pi.single (M := fun w : InfinitePlace K => w.Completion) w (e.symm 0), 0)
    rw [star_zero]; rfl

theorem main : InfinitesimalCharacterAlongConj → TotallyComplexInfinitesimalChars := by
  intro hA K _ _ _ A' hU n w φ l
  have hw : w.IsComplex := IsTotallyComplex.isComplex _
  set e₀ := Completion.ringEquivComplexOfIsComplex hw with he₀
  have c₀ : Continuous e₀ := (Completion.isometry_extensionEmbedding w).continuous
  have x₀ : ∀ x : K, e₀ (algebraMap K _ x) = w.embedding x := fun x => Completion.extensionEmbedding_coe w _
  have cc : Continuous (starRingAut : ℂ ≃+* ℂ) := continuous_star
  constructor
  · rw [inf_iff w _ (mk_embedding w)]
    constructor
    · intro h; rw [hU n w e₀ c₀ x₀]; exact h.2 e₀ c₀ x₀
    · intro h
      exact ⟨fun e => (no_real w hw e).elim, fun e ce xe => by rw [← hU n w e ce xe]; exact h⟩
  · rw [inf_iff w _ ((mk_conjugate_eq _).trans (mk_embedding w)), ← hA]
    have key : ∀ e : w.Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K _ x) = ComplexEmbedding.conjugate w.embedding x) →
        (infinitePlaceEmbedding w e : GL (Fin n) ℂ →* G K n) = (jA A' w).comp (cjG n) := by
      intro e ce xe
      rw [hU n w (e.trans starRingAut) (cc.comp ce) (fun x => by
        show star (e (algebraMap K _ x)) = _
        rw [xe]; exact star_star _), jc]
      ext1 h
      simp only [MonoidHom.comp_apply, conjGL_involutive]
    constructor
    · intro h
      rw [← key (e₀.trans starRingAut) (cc.comp c₀) (fun x => by
        show star (e₀ (algebraMap K _ x)) = _
        rw [x₀]; rfl)]
      exact h.2 _ (cc.comp c₀) (fun x => by
        show star (e₀ (algebraMap K _ x)) = _
        rw [x₀]; rfl)
    · intro h
      exact ⟨fun e => (no_real w hw e).elim, fun e ce xe => by rw [key e ce xe]; exact h⟩

end GeneralLinearForms.Proofs₂.ComplexPlaceConjugation
