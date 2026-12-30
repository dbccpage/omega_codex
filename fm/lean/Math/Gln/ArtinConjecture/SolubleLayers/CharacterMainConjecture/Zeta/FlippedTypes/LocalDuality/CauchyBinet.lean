import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.CoverIsomorphism
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
namespace ArtinSoluble.C.Rec
theorem exists_minors (R κ ν : Type) [CommRing R] [Fintype κ] [DecidableEq κ] [Fintype ν] : ∃ (n : ℕ) (l : Fin n → κ → ν),
    ∀ {V N : Type} [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N] (Y : V [⋀^κ]→ₗ[R] N) (e : ν → V) (x : κ → ν → R),
      ∑ s, (Matrix.of fun i j => x i (l s j)).det • Y (fun j => e (l s j)) = Y fun i => ∑ t, x i t • e t := by
  classical
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (Set.range (Set.range : (κ → ν) → Set ν) ∩ {S | S.ncard = Nat.card κ} : Set (Set ν))
  choose l hl using fun s => (q.symm s).2.1
  refine ⟨n, l, fun {V N} _ _ _ _ Y e x => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (ν → R) [⋀^κ]→ₗ[R] N, ∀ x, Z x = ∑ s, (Matrix.of fun i j => x i (l s j)).det • Y (fun j => e (l s j)) :=
    ⟨∑ s, (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R (l s))).smulRight (Y fun j => e (l s j)),
      fun x => map_sum (AddMonoidHom.mk' (fun Z : (ν → R) [⋀^κ]→ₗ[R] N => Z x) fun _ _ => rfl) _ _⟩
  suffices Z = Y.compLinearMap (Fintype.linearCombination R e) by rw [← hZ, this]; rfl
  refine (Pi.basisFun R ν).ext_alternating fun v hv => ?_
  obtain ⟨s, hs⟩ := q.symm.surjective ⟨_, ⟨v, rfl⟩, Set.ncard_range_of_injective hv⟩
  have perm (t) (h : Set.range v ⊆ Set.range (l t)) : ∃ σ : Equiv.Perm κ, v = l t ∘ σ := by
    obtain ⟨σ, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
    exact ⟨.ofBijective σ (Finite.injective_iff_bijective.1 hv.of_comp), rfl⟩
  rw [hZ, Fintype.sum_eq_single s fun t ne => ?_]
  · obtain ⟨σ, rfl⟩ := perm s (by rw [hl, hs])
    rw [show (Matrix.of fun i j => Pi.basisFun R ν ((l s ∘ σ) i) (l s j)) = (1 : Matrix κ κ R).submatrix σ id by
      ext; simp [Pi.single_apply, Matrix.one_apply, ((σ.injective_comp _).1 hv).eq_iff, eq_comm], Matrix.det_permute]
    simpa [Int.cast_smul_eq_zsmul, Units.smul_def, Function.comp_def] using (Y.map_perm (fun j => e (l s j)) σ).symm
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.not_subset.1 fun h => (perm t h).elim fun σ e => ne (q.symm.injective (Subtype.ext (by rw [hs, ← hl]; simp [e])))
  rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [show l t j ≠ v i from fun e => h ⟨j, e⟩], zero_smul]

namespace Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (q_ne)
theorem ind_index {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (U : Unif p K)
    {j f} {G : Cover p K (Fin j)} {r b} (hG : G.IsInd f r b) : f ∣ U.f ∧ ∃ δ : ZMod f, ∀ τ, r τ = U.d τ + δ := by
  classical
  obtain ⟨f2, ⟨t, ht, hr, B, hB⟩, hq⟩ := hG
  obtain ⟨σ⟩ := LF.nonempty_emb p K
  have := LF.ultra p K
  have f0 : 0 < f := by omega
  have tf : t ^ p ^ f = t := by rw [← pow_sub_one_mul q_ne, ht.pow_eq_one, one_mul]
  have inj {a b : ℕ} (h : t ^ p ^ a = t ^ p ^ b) : a ≡ b [MOD f] := by
    have lt (a : ℕ) : p ^ (a % f) < p ^ f - 1 := by
      have h1 : p ^ (a % f) * 2 ≤ p ^ f := (Nat.mul_le_mul_left _ hp.1.two_le).trans (Nat.pow_le_pow_right hp.1.pos (Nat.mod_lt a f0))
      have h2 := (Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos f2)
      omega
    exact Nat.pow_right_injective hp.1.two_le (ht.pow_inj (lt a) (lt b) (by rwa [pow_mod tf, pow_mod tf]))
  have tU : t ^ p ^ U.f = t := by
    have t1 := LF.norm_le_of_pow_eq (Nat.one_lt_pow f0.ne' hp.1.one_lt) tf
    obtain ⟨s, hs, -⟩ := LF.existsUnique_digit U t1
    obtain ⟨n, a, b⟩ := ((LF.eventually_pow_eq f0 tf).and (LF.eventually_pow_eq (LF.f_pos U) hs.1)).exists
    rw [LF.digit_unique (by simpa using pow_lt_one₀ (norm_nonneg _) (LF.norm_p_lt p K) n.factorial_ne_zero) t1 ⟨a, by simp⟩ ⟨b, hs.2⟩, hs.1]
  obtain ⟨z, zf, hz⟩ : ∃ z : ℂ_[p], z ^ p ^ f = z ∧ ∀ τ : Emb p K, τ t = z ^ p ^ U.d τ := by
    obtain ⟨ω, hω, e⟩ := exists_omega U tU
    refine ⟨sharp ω, ?_, fun τ => by simp [← e τ 0, frobeniusIterate_natCast]⟩
    rw [← map_pow, (frobeniusZPow p (U.d σ + U.f * 0)).injective (eq_of_mem_Fb_of_norm_sharp_sub_lt (frobenius_mem_Fb (pow_mem hω (p ^ f)) _) (frobenius_mem_Fb hω _) ?_)]
    rw [map_pow, map_pow, e, ← map_pow, tf]; simp
  choose m hm using fun τ => (@inj (U.d τ + r σ) (U.d σ + r τ) (σ.injective (by
    have := congrArg (· ^ p ^ U.d σ) (hr σ τ)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hz] at this ⊢
    linear_combination -this))).dvd
  refine ⟨Nat.modEq_zero_iff_dvd.1 (inj (by simpa using tU)), r σ - U.d σ, fun τ => ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod f) (hm τ)
  push_cast [ZMod.natCast_self] at this; linear_combination this
end Tower₄
end ArtinSoluble.C.Rec
