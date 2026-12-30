import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.InducedRestriction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def cT (τ : F →+* ℂ) : EE F →+* ℝ := (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)

theorem ext_of_forall_embedding_component (x y : EE F) (h : ∀ τ, cT τ x = cT τ y) : x = y := by
  refine Prod.ext (funext ?_) (funext ?_)
  · rintro ⟨w, hw⟩
    obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨w.embedding, InfinitePlace.mk_embedding w⟩
    exact h τ
  · rintro ⟨w, hw⟩
    exact absurd (IsTotallyReal.isReal w) (InfinitePlace.not_isReal_iff_isComplex.2 hw)

theorem exists_equiv_component_symm (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) : ∃ ρ : (F →+* ℂ) ≃ (F →+* ℂ), ∀ τ y, cT τ (A.E.symm y) = y (ρ τ) := by
  have h1 : ∀ τ, ∃ j, ∀ y, cT τ (A.E.symm y) = y j := fun τ => ev_hom ((cT τ).comp A.E.symm.toRingHom)
  choose ρ hρ using h1
  have hi : Function.Injective ρ := by
    intro τ τ' h
    have h2 : ∀ x : EE F, cT τ x = cT τ' x := by
      intro x
      have := hρ τ (A.E x)
      rw [A.E.symm_apply_apply] at this
      rw [this, h, ← hρ τ' (A.E x), A.E.symm_apply_apply]
    have h3 := h2 (Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0)
    have h4 : (⟨InfinitePlace.mk τ', IsTotallyReal.isReal _⟩ : {w : InfinitePlace F // w.IsReal}) = ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
      by_contra hne
      have e1 : cT τ ((Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0) : EE F) = 1 := by
        show (Pi.single (M := fun _ : {w : InfinitePlace F // w.IsReal} => ℝ) _ (1 : ℝ)) _ = 1
        exact Pi.single_eq_same _ _
      have e2 : cT τ' ((Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0) : EE F) = 0 := by
        show (Pi.single (M := fun _ : {w : InfinitePlace F // w.IsReal} => ℝ) _ (1 : ℝ)) _ = 0
        exact Pi.single_eq_of_ne hne _
      rw [e1, e2] at h3
      exact one_ne_zero h3
    have h5 : InfinitePlace.mk τ' = InfinitePlace.mk τ := congrArg Subtype.val h4
    rcases InfinitePlace.mk_eq_iff.1 h5 with h6 | h6
    · exact h6.symm
    · rw [ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ')] at h6
      exact h6.symm
  exact ⟨Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hi), hρ⟩

theorem s_eq (A A₀ : UniformInfinitePlaces F ℝ (F →+* ℂ)) (ρ ρ₀ : (F →+* ℂ) ≃ (F →+* ℂ)) (h : ∀ τ y, cT τ (A.E.symm y) = y (ρ τ))
    (h₀ : ∀ τ y, cT τ (A₀.E.symm y) = y (ρ₀ τ)) (τ : F →+* ℂ) : A.s (ρ τ) = A₀.s (ρ₀ τ) := by
  refine DFunLike.ext _ _ fun x => ext_of_forall_embedding_component (F := F) _ _ fun τ' => ?_
  show cT τ' (A.E.symm (Pi.single (ρ τ) x)) = cT τ' (A₀.E.symm (Pi.single (ρ₀ τ) x))
  rw [h, h₀]
  by_cases e : τ' = τ
  · subst e; simp
  · rw [Pi.single_eq_of_ne (fun c => e (ρ.injective c)), Pi.single_eq_of_ne (fun c => e (ρ₀.injective c))]

theorem exists_equiv_place_embedding_eq (A A₀ : UniformInfinitePlaces F ℝ (F →+* ℂ)) : ∃ σ : (F →+* ℂ) ≃ (F →+* ℂ), ∀ (n : ℕ) i, (jA A i : GL (Fin n) ℝ →* G F n) = jA A₀ (σ i) := by
  obtain ⟨ρ, h⟩ := exists_equiv_component_symm A
  obtain ⟨ρ₀, h₀⟩ := exists_equiv_component_symm A₀
  refine ⟨ρ.symm.trans ρ₀, fun n i => ?_⟩
  have := s_eq A A₀ ρ ρ₀ h h₀ (ρ.symm i)
  rw [ρ.apply_symm_apply] at this
  show jE.comp (emb (A.s i)) = jE.comp (emb (A₀.s (ρ₀ (ρ.symm i))))
  rw [this]
end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {ι : Type} [Fintype ι]

theorem wd_eq (A A₀ : UniformInfinitePlaces k 𝕜 ι) (σ : ι ≃ ι) {n : ℕ} (h : ∀ i, (jA A i : GL (Fin n) 𝕜 →* G k n) = jA A₀ (σ i)) (v : G k n → ℂ)
    (w : List (ι × Fin n × Fin n × Bool)) : archVectorFieldWord A₀ w v = archVectorFieldWord A (w.map fun p => (σ.symm p.1, p.2)) v := by
  induction w with
  | nil => simp only [archVectorFieldWord, List.map_nil, List.foldr_nil]
  | cons p w ih =>
    have e1 : ∀ (B : UniformInfinitePlaces k 𝕜 ι) (q : ι × Fin n × Fin n × Bool) (l : List (ι × Fin n × Fin n × Bool)),
        archVectorFieldWord B (q :: l) v = lie (jA B q.1) (single q.2.1 q.2.2.1 (if q.2.2.2 then RCLike.I else 1)) (archVectorFieldWord B l v) := fun B q l => by
      simp only [archVectorFieldWord, List.foldr_cons]
    rw [List.map_cons, e1, e1, ih, h, σ.apply_symm_apply]

theorem local_parameter_comp_perm (μ : Measure 𝕜) (A A₀ : UniformInfinitePlaces k 𝕜 ι) (σ : ι ≃ ι) (h : ∀ (n : ℕ) i, (jA A i : GL (Fin n) 𝕜 →* G k n) = jA A₀ (σ i))
    (f : Form k) (L : ι → List CharacterEntry) (hL : IsArchimedeanParameterList μ A₀ f L) : IsArchimedeanParameterList μ A f fun i => L (σ i) := by
  refine ⟨fun i => hL.1 (σ i), fun v hv i => ?_⟩
  rw [h]
  refine ⟨(hL.2 v hv (σ i)).1, fun hs => (hL.2 v hv (σ i)).2 fun w => ?_⟩
  rw [wd_eq A A₀ σ (h _)]
  obtain ⟨c, b, s⟩ := hs (w.map fun p => (σ.symm p.1, p.2))
  refine ⟨c, b, fun j => ?_⟩
  have := s (σ.symm j)
  rwa [h, σ.apply_symm_apply] at this
end

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
