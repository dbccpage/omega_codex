import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.LatticeNorm.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.LatticeNorm.NilpotentRank

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def vectorModPrime : (Fin n → ℤ_[p]) →ₛₗ[(PadicInt.toZMod : ℤ_[p] →+* ZMod p)] (Fin n → ZMod p) where
  toFun l j := PadicInt.toZMod (l j)
  map_add' a b := by funext j; simp
  map_smul' c a := by funext j; simp

theorem vectorModPrime_apply (l : Fin n → ℤ_[p]) (j : Fin n) : vectorModPrime l j = PadicInt.toZMod (l j) := rfl

theorem vectorModPrime_surjective : Function.Surjective (vectorModPrime : (Fin n → ℤ_[p]) → (Fin n → ZMod p)) := by
  intro v
  choose l hl using fun j => ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (v j)
  exact ⟨l, funext hl⟩

def endModPrime (x : Module.End ℤ_[p] (Fin n → ℤ_[p])) : Module.End (ZMod p) (Fin n → ZMod p) :=
  Matrix.toLin' ((LinearMap.toMatrix' x).map PadicInt.toZMod)

variable (x : Module.End ℤ_[p] (Fin n → ℤ_[p]))

theorem vectorModPrime_comm (l : Fin n → ℤ_[p]) : vectorModPrime (x l) = endModPrime x (vectorModPrime l) := by
  have hxl : x l = Matrix.mulVec (LinearMap.toMatrix' x) l := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  funext j
  rw [hxl, endModPrime, Matrix.toLin'_apply, vectorModPrime_apply]
  exact RingHom.map_mulVec _ _ _ _

theorem vectorModPrime_comm_pow (i : ℕ) (l : Fin n → ℤ_[p]) :
    vectorModPrime ((x ^ i) l) = (endModPrime x ^ i) (vectorModPrime l) := by
  induction i with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, vectorModPrime_comm, ih]

theorem vectorModPrime_comm_geom_sum (l : Fin n → ℤ_[p]) :
    vectorModPrime ((∑ i ∈ range p, x ^ i) l) = (∑ i ∈ range p, endModPrime x ^ i) (vectorModPrime l) := by
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl (fun i _ => vectorModPrime_comm_pow x i l)

theorem endModPrime_pow_prime_eq_one (hx : x ^ p = 1) : endModPrime x ^ p = 1 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨l, rfl⟩ := vectorModPrime_surjective v
  rw [← vectorModPrime_comm_pow, hx, Module.End.one_apply, Module.End.one_apply]

theorem geom_sum_X_eq_X_sub_one_pow : (∑ i ∈ range p, (X : (ZMod p)[X]) ^ i) = (X - 1) ^ (p - 1) := by
  have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod p)
  have h : (X - 1 : (ZMod p)[X]) * ∑ i ∈ range p, X ^ i = (X - 1) * (X - 1) ^ (p - 1) := by
    rw [mul_geom_sum, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char,
      one_pow]
  exact mul_left_cancel₀ hne h

theorem endModPrime_sub_one_pow_eq_zero (hx : x ^ p = 1) : (endModPrime x - 1) ^ p = 0 := by
  have h : (X - 1 : (ZMod p)[X]) ^ p = X ^ p - 1 := by rw [sub_pow_char, one_pow]
  have h2 := congrArg (aeval (endModPrime x)) h
  simp only [map_pow, map_sub, aeval_X, map_one] at h2
  rw [h2, endModPrime_pow_prime_eq_one x hx, sub_self]

theorem geom_sum_endModPrime_eq_sub_one_pow : (∑ i ∈ range p, endModPrime x ^ i) = (endModPrime x - 1) ^ (p - 1) := by
  have h2 := congrArg (aeval (endModPrime x)) (geom_sum_X_eq_X_sub_one_pow (p := p))
  simpa only [map_sum, map_pow, map_sub, aeval_X, map_one] using h2

theorem prime_mul_finrank_le_of_norm_surjective (hx : x ^ p = 1) (k : ℕ)
    (hK : Module.finrank ℤ_[p] (LinearMap.ker (x - 1)) = 2 + k)
    (hsurj : ∀ y ∈ LinearMap.ker (x - 1), ∃ y', (∑ i ∈ range p, x ^ i) y' = y) :
    p * (2 + k) ≤ n := by
  let b : Module.Basis (Fin (2 + k)) ℤ_[p] (LinearMap.ker (x - 1)) :=
    Module.finBasisOfFinrankEq _ _ hK
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv : ∀ i, vectorModPrime ((b i : Fin n → ℤ_[p])) ∈
      LinearMap.range (∑ i ∈ range p, endModPrime x ^ i) := by
    intro i
    obtain ⟨y', hy'⟩ := hsurj _ (b i).2
    exact ⟨vectorModPrime y', by rw [← hy', vectorModPrime_comm_geom_sum]⟩
  have hli : LinearIndependent (ZMod p) (fun i => vectorModPrime ((b i : Fin n → ℤ_[p]))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc using fun i =>
      ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (g i)
    have hz : vectorModPrime (∑ i, c i • (b i : Fin n → ℤ_[p])) = 0 := by
      rw [map_sum]
      simp only [LinearMap.map_smulₛₗ, hc]
      exact hg
    have hdiv : ∀ j, ∃ w, (∑ i, c i • (b i : Fin n → ℤ_[p])) j = (p : ℤ_[p]) * w := by
      intro j
      have h0 : (∑ i, c i • (b i : Fin n → ℤ_[p])) j ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact congrFun hz j
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
      exact h0
    choose w hw using hdiv
    have hzw : (∑ i, c i • (b i : Fin n → ℤ_[p])) = (p : ℤ_[p]) • w :=
      funext fun j => by rw [hw j, Pi.smul_apply, smul_eq_mul]
    have hwK : w ∈ LinearMap.ker (x - 1) := by
      have hzK : (∑ i, c i • (b i : Fin n → ℤ_[p])) ∈ LinearMap.ker (x - 1) :=
        Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (b i).2)
      rw [hzw, LinearMap.mem_ker, map_smul, smul_eq_zero] at hzK
      rw [LinearMap.mem_ker]
      exact hzK.resolve_left hp0
    have hKeq : (∑ i, c i • b i) = (p : ℤ_[p]) • (⟨w, hwK⟩ : LinearMap.ker (x - 1)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul] using hzw
    have h2 := congrArg (fun u => b.repr u i) hKeq
    simp only [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [← hc i, h2, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hli' : LinearIndependent (ZMod p)
      (fun i => (⟨_, hv i⟩ : LinearMap.range (∑ i ∈ range p, endModPrime x ^ i))) :=
    LinearIndependent.of_comp (LinearMap.range (∑ i ∈ range p, endModPrime x ^ i)).subtype hli
  have hcard := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h := nilp_rank (endModPrime x - 1) p (Fact.out : p.Prime).pos (endModPrime_sub_one_pow_eq_zero x hx)
  rw [← geom_sum_endModPrime_eq_sub_one_pow x, Module.finrank_fin_fun] at h
  exact le_trans (Nat.mul_le_mul_left p hcard) h

theorem lattice_norm_mem_prime_smul : NormMapsLatticeIntoPrimeMultiple p := by
  intro n k x ω δ ω' hx hn hK hωb hω _ hω'b hres
  by_cases hδ : IsUnit δ
  · exact geom_sum_apply_eq_prime_smul_of_isUnit x hx ω hω δ ω' hω'b hres hδ
  · exfalso
    have hpd : (p : ℤ_[p]) ∣ δ := by
      have h0 : δ ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
        (IsLocalRing.mem_maximalIdeal δ).mpr (mem_nonunits_iff.mpr hδ)
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
      exact h0
    have hb := prime_mul_finrank_le_of_norm_surjective x hx k hK
      (fun y hy => div_case x hx ω hωb hω δ ω' hres hpd y hy)
    have h2 := (Fact.out : p.Prime).two_le
    rw [hn] at hb
    nlinarith

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
