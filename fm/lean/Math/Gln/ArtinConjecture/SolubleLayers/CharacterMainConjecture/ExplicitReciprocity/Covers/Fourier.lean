import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.NormalisedPairing
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype ν]

theorem FT.Pair.isFourier {z : P.Roots p} {A : FT.Side p K ι} {B : FT.Side p K κ} (E : FT.Pair z A B) (U : Unif p K)
    (hA : A.ω = A.G.per z A.v) (hB : B.ω = B.G.per z B.v) {F : M p ι →L[ℂ_[p]] M p κ} {C : ℂ_[p]} (hC : ‖C‖ * rootDisc p K = 1)
    (o : M.IsOver (CompletedUnramifiedIntegers p K) F) (hF : ∀ Ψ, IsSchwartz Ψ → F (A.S Ψ) = C • B.S (fourier z Ψ)) : A.G.IsFourier z U B.G A.I B.I A.v B.v F := by
  obtain ⟨G, I, v, _, _, _, _⟩ := A
  obtain ⟨G', I', v', _, _, _, _⟩ := B
  dsimp only at hA hB ⊢
  subst hA hB
  have h := E.bij
  refine ⟨o, by simpa only [zpow_one] using FT.FourierWeights.act_eq E U hF (zpow_one _).symm, (-1) ^ Fintype.card ι * C, by simpa using hC, fun Ψ k hΨ hk => ?_⟩
  choose n hn using fun i => Int.eq_succ_of_zero_lt ((hk (I i)).2 ⟨i, rfl⟩)
  choose l hl using fun j => Int.exists_eq_neg_ofNat (a := k (I' j))
    (le_of_not_gt fun e => ((hk _).1 e).elim fun i => h.1.ne (Sum.inl_ne_inr (a := i) (b := j)))
  have e := FT.FourierWeights.map_weightBracket E hF hΨ n l
  rw [FT.FourierWeights.weightBracket_eq_smul_frac E hΨ hn hl, FT.FourierWeights.weightBracket_eq_smul_frac E.symm hΨ.fourier (k := 1 - k) (by simp [hl, add_comm]) (by simp [hn])] at e
  refine e.trans (congrArg (· • G'.bracket z I' v' (fourier z Ψ) (1 - k)) ?_)
  rw [show ∑ i, k (I i) = (∑ i, n i + Fintype.card ι : ℕ) by simp [hn, Finset.sum_add_distrib], zpow_natCast, pow_add, mul_assoc, ← mul_assoc _ _ C, ← mul_pow]
  simp

theorem Mul.exists_fourier {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν} (m : Mul G G' H) {w c} (hH : H.IsMult w c)
    (z : P.Roots p) (U : Unif p K) {I I' v v'} (h : Function.Bijective (Sum.elim I I')) (hv : G.IsBase I v)
    (hv' : G'.IsBase I' v') : ∃ 𝔉, G.IsFourier z U G' I I' v v' 𝔉 := by
  have := Classical.decEq ν
  obtain ⟨_, _, _, _, ⟨E⟩⟩ := FT.FourierWeights.exists_pair m hH z h hv hv'
  obtain ⟨F, C, hC, -, o, hF⟩ := FT.FourierWeights.exists_normal E
  exact ⟨F, E.isFourier U rfl rfl hC o hF⟩

end ArtinSoluble.C.Rec
