import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.ResidueDegree
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
variable {p : ℕ} [Fact p.Prime]

theorem rep_adj (K : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) (y : adj K ζ) :
    ∃ a : ℕ → K, y = ∑ i ∈ Finset.range (minpoly K ζ).natDegree,
      (⟨a i, le_adj K ζ (a i).2⟩ : adj K ζ) * ⟨ζ, self_mem_adj K ζ⟩ ^ i := by
  obtain ⟨a, hya, -⟩ := ortho K hN hp hζ (mem_adj.1 y.2)
  refine ⟨a, Subtype.ext ?_⟩
  rw [hya]
  simp

theorem ext_adj (K : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) {L : Type}
    [Ring L] [Algebra ℚ_[p] L] (σ σ' : adj K ζ →ₐ[ℚ_[p]] L)
    (hK : ∀ a : K, σ ⟨a, le_adj K ζ a.2⟩ = σ' ⟨a, le_adj K ζ a.2⟩)
    (hz : σ ⟨ζ, self_mem_adj K ζ⟩ = σ' ⟨ζ, self_mem_adj K ζ⟩) : σ = σ' := by
  ext y
  obtain ⟨a, rfl⟩ := rep_adj K hN hp hζ y
  simp only [map_sum, map_mul, map_pow, hK, hz]

theorem map_mem_adj (K E : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hp : ¬ p ∣ N)
    (s : adj K ζ →ₐ[ℚ_[p]] Qp p) (hs : ∀ a : K, s ⟨a, le_adj K ζ a.2⟩ ∈ E) (y : adj K ζ) :
    s y ∈ adj E ζ := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a, rfl⟩ := rep_adj K hN hp hζ.pow_eq_one y
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow]
  refine mul_mem (le_adj E ζ (hs (a i))) (pow_mem ?_ _)
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := s ⟨ζ, self_mem_adj K ζ⟩)
    (by rw [← map_pow]; rw [show (⟨ζ, self_mem_adj K ζ⟩ : adj K ζ) ^ N = 1 from Subtype.ext hζ.pow_eq_one, map_one])
  rw [← hk]
  exact pow_mem (self_mem_adj E ζ) k

def restrictEmbeddingOfSplits (K E : PadicCoeffField p) (ζ : Qp p) (hsp : Splits K E) (σ : SgK (adj K ζ) (adj E ζ)) : SgK K E :=
  ((adj E ζ).val.comp (σ.comp (IntermediateField.inclusion (le_adj K ζ)))).codRestrict E.toSubalgebra
    fun x => hsp _ x

theorem restrictEmbeddingOfSplits_apply (K E : PadicCoeffField p) (ζ : Qp p) (hsp : Splits K E) (σ : SgK (adj K ζ) (adj E ζ)) (x : K) :
    ((restrictEmbeddingOfSplits K E ζ hsp σ x : E) : Qp p) = (σ ⟨x, le_adj K ζ x.2⟩ : Qp p) := rfl

theorem card_fibre (K E : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {ζ : Qp p} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hN : 0 < N) (hp : ¬ p ∣ N) (hsp : Splits K E) (τ : SgK K E) :
    Nat.card {σ : SgK (adj K ζ) (adj E ζ) // restrictEmbeddingOfSplits K E ζ hsp σ = τ} = (minpoly K ζ).natDegree := by
  have hint : IsIntegral K ζ :=
    ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', by simp [hζ.pow_eq_one]⟩
  have : FiniteDimensional K (IntermediateField.adjoin K {ζ}) := IntermediateField.adjoin.finiteDimensional hint
  rw [← IntermediateField.adjoin.finrank hint,
    ← PadicHodge.O.fib_card (F := ℚ_[p]) (C := IntermediateField.adjoin K {ζ}) (K := Qp p) (E.val.comp τ)]
  refine Nat.card_congr
    { toFun := fun σ => ⟨(adj E ζ).val.comp σ.1, fun b => ?_⟩
      invFun := fun τ' => ⟨τ'.1.codRestrict (adj E ζ).toSubalgebra
        (map_mem_adj K E hζ hN hp τ'.1 fun a => by
          have h1 := τ'.2 a
          have h2 : (E.val.comp τ) a ∈ E := (τ a).2
          rw [← h1] at h2
          exact h2), ?_⟩
      left_inv := fun σ => rfl
      right_inv := fun τ' => rfl }
  · have := congrArg (fun f : SgK K E => (f b : Qp p)) σ.2
    exact this
  · ext x
    have := τ'.2 x
    exact this

end ArtinAllFieldsProofs.RootOfUnityAdjunction
