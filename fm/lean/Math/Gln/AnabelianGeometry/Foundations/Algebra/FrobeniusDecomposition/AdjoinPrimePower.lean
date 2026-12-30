import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AdjoinPowerMembership

open Polynomial TensorProduct

private lemma eps_zero {T : Type} [CommRing T] (p k : ℕ) (hp : p.Prime) (hpT : (p : T) = 0)
    (x z : T) (c : T) (hc : x - z = c * (x - z) ^ 2) (hq : x ^ (p ^ k) = z ^ (p ^ k)) :
    x = z := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨hp⟩
  have : CharP T p := (CharP.charP_iff_prime_eq_zero hp).mpr hpT
  have hj : ∀ j : ℕ, x - z = c ^ j * (x - z) ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc x - z = c ^ j * (x - z) ^ (j + 1) := ih
        _ = c ^ j * ((x - z) ^ j * (x - z)) := by ring
        _ = c ^ j * ((x - z) ^ j * (c * (x - z) ^ 2)) := by rw [← hc]
        _ = c ^ (j + 1) * (x - z) ^ (j + 1 + 1) := by ring
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
  have h0 : (x - z) ^ (p ^ k) = 0 := by rw [sub_pow_char_pow, hq, sub_self]
  have := hj (p ^ k - 1)
  rw [Nat.sub_add_cancel hpk, h0, mul_zero] at this
  exact sub_eq_zero.mp this


theorem mem_adjoin_pow {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (hp : p.Prime)
    (hpS : (p : S) = 0) (θ : S) (hgen : Algebra.adjoin R {θ} = ⊤) (F : R[X])
    (hF : aeval θ F = 0) (hu : IsUnit (aeval θ (derivative F))) (k : ℕ) :
    θ ∈ Algebra.adjoin R {θ ^ (p ^ k)} := by
  set B := Algebra.adjoin R {θ ^ (p ^ k)} with hB
  have hmemB : θ ^ (p ^ k) ∈ B := Algebra.subset_adjoin rfl
  have htopB : Algebra.adjoin B {θ} = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hs : s ∈ Algebra.adjoin R {θ} := by rw [hgen]; trivial
    have hle : Algebra.adjoin R {θ} ≤ (Algebra.adjoin B {θ}).restrictScalars R :=
      Algebra.adjoin_le (Algebra.subset_adjoin)
    exact hle hs
  have hint : IsIntegral B θ := by
    refine ⟨X ^ (p ^ k) - C ⟨θ ^ (p ^ k), hmemB⟩, monic_X_pow_sub_C _ ((pow_pos hp.pos k).ne'), ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have : Algebra.IsIntegral B S := by
    refine ⟨fun s => ?_⟩
    have hs : s ∈ Algebra.adjoin B {θ} := by rw [htopB]; trivial
    exact adjoin_le_integralClosure hint hs
  have : Algebra.FiniteType B S := ⟨⟨{θ}, by simpa using htopB⟩⟩
  have : Module.Finite B S := Algebra.IsIntegral.finite
  have key : (θ ⊗ₜ[B] (1 : S)) = (1 : S) ⊗ₜ[B] θ := by
    have hBsym : ∀ b : B, ((b : S) ⊗ₜ[B] (1 : S)) = (1 : S) ⊗ₜ[B] (b : S) := fun b => by
      have h1 : (b : S) = b • (1 : S) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [h1, TensorProduct.smul_tmul]
    let φL : S →+* S ⊗[B] S := Algebra.TensorProduct.includeLeftRingHom
    let φR : S →+* S ⊗[B] S := (Algebra.TensorProduct.includeRight : S →ₐ[B] S ⊗[B] S).toRingHom
    have hφL : ∀ s, φL s = s ⊗ₜ[B] (1 : S) := fun s => rfl
    have hφR : ∀ s, φR s = (1 : S) ⊗ₜ[B] s := fun s => rfl
    have hcomp : φL.comp (algebraMap R S) = φR.comp (algebraMap R S) := by
      ext r
      simp only [RingHom.comp_apply, hφL, hφR]
      exact hBsym (algebraMap R B r)
    set g := F.map (φL.comp (algebraMap R S)) with hg
    have hx : g.eval (φL θ) = 0 := by
      rw [hg, eval_map, ← hom_eval₂, ← aeval_def, hF, map_zero]
    have hz : g.eval (φR θ) = 0 := by
      rw [hg, eval_map, hcomp, ← hom_eval₂, ← aeval_def, hF, map_zero]
    have hu' : IsUnit (g.derivative.eval (φR θ)) := by
      rw [hg, derivative_map, eval_map, hcomp, ← hom_eval₂, ← aeval_def]
      exact hu.map φR
    obtain ⟨v, hv⟩ := hu'
    obtain ⟨kk, hkk⟩ := binomExpansion g (φR θ) (φL θ - φR θ)
    rw [add_sub_cancel, hx, hz, ← hv] at hkk
    have hvv : ((v⁻¹ : (S ⊗[B] S)ˣ) : S ⊗[B] S) * (v : S ⊗[B] S) = 1 := Units.inv_mul v
    have hc : φL θ - φR θ = (-(((v⁻¹ : (S ⊗[B] S)ˣ) : S ⊗[B] S) * kk)) * (φL θ - φR θ) ^ 2 := by
      linear_combination (-(((v⁻¹ : (S ⊗[B] S)ˣ) : S ⊗[B] S))) * hkk - (φL θ - φR θ) * hvv
    have hpT : ((p : ℕ) : S ⊗[B] S) = 0 := by
      rw [← map_natCast φL, hpS, map_zero]
    have hq : (φL θ) ^ (p ^ k) = (φR θ) ^ (p ^ k) := by
      rw [← map_pow, ← map_pow, hφL, hφR]
      exact hBsym ⟨θ ^ (p ^ k), hmemB⟩
    exact eps_zero p k hp hpT _ _ _ hc hq
  have hepi : Algebra.IsEpi B S := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro a
    have ha : a ∈ Algebra.adjoin B {θ} := by rw [htopB]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx; exact key.symm
    | algebraMap b =>
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y _ _ hx hy => rw [tmul_add, add_tmul, hx, hy]
    | mul x y _ _ hx hy =>
      calc (1 : S) ⊗ₜ[B] (x * y) = ((1 : S) ⊗ₜ[B] x) * ((1 : S) ⊗ₜ[B] y) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = (x ⊗ₜ[B] (1 : S)) * ((1 : S) ⊗ₜ[B] y) := by rw [hx]
        _ = (x ⊗ₜ[B] (1 : S)) * (y ⊗ₜ[B] (1 : S)) := by rw [hy]
        _ = (x * y) ⊗ₜ[B] (1 : S) := by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  obtain ⟨b, hb⟩ := (Algebra.isEpi_iff_surjective_algebraMap_of_finite).mp hepi θ
  rw [← hb]
  exact b.2

end AdjoinPowerMembership
end G
end PadicSections
