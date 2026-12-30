import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FirstCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Residues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmPeriod
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {U : Unif p K} {N : ℕ}
  {C κ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : P.Boundary p C} {f : ℕ} [Field κ] [Fintype κ] [CharP κ p]

open Classical Zeta.Flip.LubinTateCoverComparison in
theorem Tower.exists_classical_vector_eq (T : Tower U N) (z : P.Roots p) (L : P.Cover B f κ) (c : ℂ_[p] →+* C) (hc : ∀ x, ‖c x‖ = ‖x‖)
    (j : WittVector p κ →+* K) (hj : Set.range j = {a | ‖a‖ ≤ 1}) (τ : ℕ → Emb p K) (hτ : ∀ r a, c (τ r (j a)) = B.type L.τ₀ r a)
    (hU : U.π = p) (hf : f = N + 1) (hd : ∀ r, U.d (τ r) = r % f) (r : ℕ) :
    ∃ (v : _) (h : C), (T.G 0 N.zero_le).IsBase (fun _ => τ r) v ∧ ‖h‖ = (p : ℝ)⁻¹ ^ (1 / (p - 1 : ℝ) - 1 / (p ^ f - 1 : ℝ)) ∧
      ∀ (d : Type) [Fintype d] [DecidableEq d] (s m : ℕ) (x : d → K) (e : d → Emb p K → ℕ), m ≠ 0 → (∀ a, ‖(p : K) ^ s * x a‖ ≤ 1) →
      ∀ (α : P.Phase.Idx p d) (β : d → Pole p (Fin 1)), (∀ a, ((β a).e 0 : ℚ) = p ^ (f * s) * α.1 a) →
        (∏ a, ((e a (τ r)).factorial : C) * (p ^ s / h) ^ (e a (τ r) + 1)) *
          L.tv r (fun y => ∏ a, if ‖j (y a) / p ^ s - x a‖ ≤ ‖(m : K)‖ then
            ∏ i : Fin (f - 1), (B.type L.τ₀ (r + 1 + i) (y a) / p ^ s) ^ e a (τ (r + 1 + i)) else 0)
            (Finsupp.equivFunOnFinite.symm fun a => e a (τ r)) α =
        ∏ a, c ((T.G 0 N.zero_le).bracket z (fun _ => τ r) v (Set.indicator {y | ‖y - x a‖ ≤ ‖(m : K)‖} 1)
          (fun σ => if σ = τ r then e a σ + 1 else -e a σ) (β a)) := by
  have := B.complete; have := B.ultraC
  obtain ⟨V, rfl, er⟩ := exists_unr L c j τ hτ (T.rank.trans hf.symm) U.d hd
  have std := T.isStd 0 T.pos
  generalize T.G 0 N.zero_le = G at std ⊢
  have p2 := (Fact.out : p.Prime).two_le
  have uf : f = U.f := by
    have := U.norm_pow
    rw [hU, LF.norm_p p, T.rank, ← hf, inv_pow] at this
    have := eq_of_inv_mul_eq_one this
    exact Nat.pow_right_injective p2 (show p ^ f = p ^ U.f from mod_cast this)
  have ind : (cover1 G).IsInd f V.r fun _ => 1 := by
    obtain ⟨b, hb⟩ := V.basis
    have e (σ : Emb p K) : σ V.t = V.e 0 V.t ^ p ^ V.r σ := by rw [← V.e_t, V.e_r]
    exact ⟨L.two_le, ⟨V.t, V.root, fun σ τ => by rw [e σ, e τ, pow_right_comm], b.reindex (Equiv.prodPUnit _).symm, by simp [hb]⟩,
      fun τ x => by simpa [hU, ← uf, er, disc1] using std τ x⟩
  obtain ⟨D, rfl, rfl⟩ := exists_bridge V ind L r c hc j hτ fun _ h => hj.ge h
  refine ⟨D.ξ, (D.c (p ^ (r / f) * G.per z D.ξ (V.e r)))⁻¹, isBase_of_firstCover D.base, ?_, fun d _ _ s m x e m0 hx α β E => ?_⟩
  · rw [norm_inv, hc, per_eq_firstCover_per]; exact inv_eq_of_mul_eq_one_right (D.norm_per ind z)
  rw [← map_prod, prod_bracket (isBase_of_firstCover D.base) z x (norm_pos_iff.2 (Nat.cast_ne_zero.2 m0)), map_mul D.c (Finset.prod ..),
    D.testVector_eq m0 x hx e α ⟨_, _⟩ E, ← mul_assoc, map_prod, ← Finset.prod_mul_distrib]
  exact congrArg (· * _) (Finset.prod_congr rfl fun a _ => by simp only [div_inv_eq_mul, map_mul, map_pow, map_natCast, mul_pow]; ring)

end ArtinSoluble.C.Rec
