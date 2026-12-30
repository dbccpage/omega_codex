import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.EmbeddingCount
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
variable {p : ℕ} [Fact p.Prime]

theorem exists_b (K E : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {ζ : Qp p} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hN : 0 < N) (hp : ¬ p ∣ N) (hsp : Splits K E) :
    ∃ b : SgK K E × Fin (minpoly K ζ).natDegree ≃ SgK (adj K ζ) (adj E ζ),
      (∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion (le_adj K ζ)) =
        (IntermediateField.inclusion (le_adj E ζ)).comp τ) ∧
      (∀ τ (c c' : Fin (minpoly K ζ).natDegree), c ≠ c' →
        b (τ, c) ⟨ζ, self_mem_adj K ζ⟩ ≠ b (τ, c') ⟨ζ, self_mem_adj K ζ⟩) := by
  set d := (minpoly K ζ).natDegree with hd
  have hint : IsIntegral K ζ :=
    ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', by simp [hζ.pow_eq_one]⟩
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hc : ∀ τ : SgK K E, Nat.card {σ : SgK (adj K ζ) (adj E ζ) // restrictEmbeddingOfSplits K E ζ hsp σ = τ} = d :=
    fun τ => card_fibre K E hζ hN hp hsp τ
  have hfin : ∀ τ : SgK K E, Finite {σ : SgK (adj K ζ) (adj E ζ) // restrictEmbeddingOfSplits K E ζ hsp σ = τ} :=
    fun τ => Nat.finite_of_card_ne_zero (by rw [hc τ]; exact hd0.ne')
  let e : ∀ τ : SgK K E, {σ : SgK (adj K ζ) (adj E ζ) // restrictEmbeddingOfSplits K E ζ hsp σ = τ} ≃ Fin d :=
    fun τ => (Finite.equivFin _).trans (finCongr (hc τ))
  let b : SgK K E × Fin d ≃ SgK (adj K ζ) (adj E ζ) :=
    (Equiv.sigmaEquivProd (SgK K E) (Fin d)).symm.trans
      ((Equiv.sigmaCongrRight fun τ => (e τ).symm).trans (Equiv.sigmaFiberEquiv (restrictEmbeddingOfSplits K E ζ hsp)))
  have hb : ∀ τ c, b (τ, c) = ((e τ).symm c).1 := fun _ _ => rfl
  have hres : ∀ τ c (x : K), ((b (τ, c) ⟨x, le_adj K ζ x.2⟩ : adj E ζ) : Qp p) = ((τ x : E) : Qp p) :=
    fun τ c x => by
      rw [hb]
      have := congrArg (fun f : SgK K E => ((f x : E) : Qp p)) ((e τ).symm c).2
      simpa only [restrictEmbeddingOfSplits_apply] using this
  refine ⟨b, fun τ c => ?_, fun τ c c' hcc heq => hcc ?_⟩
  · ext x
    exact hres τ c x
  · have h1 : b (τ, c) = b (τ, c') := ext_adj K hN hp hζ.pow_eq_one _ _
      (fun a => Subtype.ext ((hres τ c a).trans (hres τ c' a).symm)) heq
    have h2 := b.injective h1
    exact (Prod.mk.inj h2).2

end ArtinAllFieldsProofs.RootOfUnityAdjunction
