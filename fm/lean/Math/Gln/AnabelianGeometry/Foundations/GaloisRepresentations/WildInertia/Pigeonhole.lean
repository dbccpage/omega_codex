import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.KrullIntersection

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

theorem exists_ne_congr_mod_of_infinite (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] (S : Set (Matrix (Fin 2) (Fin 2) E))
    (hS : ∀ A ∈ S, ∀ i j, IsPadicIntIntegral l (A i j)) (hinf : S.Infinite) :
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ ∀ i j, IsPadicIntIntegral l ((A i j - B i j) / (l : E)) := by
  classical
  have := isScalarTower_padicInt_padic l E
  set O := integralClosure ℤ_[l] E
  have hfin : Module.Finite ℤ_[l] O := IsIntegralClosure.finite ℤ_[l] ℚ_[l] E O
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := O)
  have hc : ∀ x : O, ∃ c : Fin n → ℤ_[l], ∑ i, c i • s i = x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 (hs ▸ Submodule.mem_top)
  choose c hc using hc
  let code : E → (Fin n → ZMod l) := fun x =>
    if h : IsIntegral ℤ_[l] x then fun i => PadicInt.toZMod (c ⟨x, h⟩ i) else 0
  let F : Matrix (Fin 2) (Fin 2) E → (Fin 2 → Fin 2 → Fin n → ZMod l) :=
    fun A i j => code (A i j)
  obtain ⟨A, hA, B, hB, hne, hAB⟩ := hinf.exists_ne_map_eq_of_mapsTo (f := F)
    (Set.mapsTo_univ F S) Set.finite_univ
  refine ⟨A, hA, B, hB, hne, fun i j => ?_⟩
  have hx := (isPadicIntIntegral_iff_isIntegral l _).1 (hS A hA i j)
  have hy := (isPadicIntIntegral_iff_isIntegral l _).1 (hS B hB i j)
  have hcode : ∀ k, PadicInt.toZMod (c ⟨A i j, hx⟩ k) = PadicInt.toZMod (c ⟨B i j, hy⟩ k) := by
    intro k
    have := congrFun (congrFun (congrFun hAB i) j) k
    simpa [F, code, hx, hy] using this
  have hdiv : ∀ k, ∃ e : ℤ_[l], c ⟨A i j, hx⟩ k - c ⟨B i j, hy⟩ k = (l : ℤ_[l]) * e := by
    intro k
    have hk : c ⟨A i j, hx⟩ k - c ⟨B i j, hy⟩ k ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hcode k, sub_self]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
    obtain ⟨e, he⟩ := hk
    exact ⟨e, he⟩
  choose e he using hdiv
  have hO : (⟨A i j, hx⟩ : O) - ⟨B i j, hy⟩ = (l : ℤ_[l]) • ∑ k, e k • s k := by
    rw [← hc ⟨A i j, hx⟩, ← hc ⟨B i j, hy⟩, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, he k, mul_smul]
  have hE : A i j - B i j = (l : E) * ((∑ k, e k • s k : O) : E) := by
    have := congrArg (fun z : O => (z : E)) hO
    change A i j - B i j = ((l : ℤ_[l]) • ((∑ k, e k • s k : O) : E)) at this
    rw [this, Algebra.smul_def, map_natCast]
  have hl : (l : E) ≠ 0 := by
    have : (l : E) = algebraMap ℚ_[l] E (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (map_ne_zero _).2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  rw [isPadicIntIntegral_iff_isIntegral, hE, mul_div_cancel_left₀ _ hl]
  exact (∑ k, e k • s k : O).2

end G
end PadicSections
