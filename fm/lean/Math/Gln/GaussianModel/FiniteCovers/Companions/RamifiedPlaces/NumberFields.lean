import Gln.GaussianModel.Foundations.Motives.Conductors.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors GaussianFoundations.Statement GaussianFoundations.HeckeCharacters₂ NumberField IsDedekindDomain MeasureTheory Module

theorem isUnramifiedAt_of_mangoldt {K : Type} [Field K] [NumberField K] {p j : ℕ} (hp : p.Prime)
    (h : (1 : Hecke K).mangoldt (p ^ j) = Real.log p * finrank ℚ K) (P : Ideal (𝓞 K)) [P.IsPrime] (m : (p : 𝓞 K) ∈ P) : Algebra.IsUnramifiedAt ℤ P := by
  classical
  have := Fact.mk hp
  let A := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
  have above {x : Power K} (k : x ∈ powers K (p ^ j)) : x.1.asIdeal ∈ A := ⟨x.1.2, Arithmetic.liesOver hp <| x.1.2.mem_of_pow_mem j <| by
    rw [← Nat.cast_pow, ← mem_powers.1 k, size, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.2⟩
  have pl : 0 < Real.log p := Real.log_pos (mod_cast hp.one_lt)
  have le : Real.log p * finrank ℚ K ≤ ∑ Q : A, Real.log p * Q.1.inertiaDeg ℤ := by
    rw [mangoldt_one] at h
    rw [show Real.log p * finrank ℚ K = ∑ x ∈ powers K (p ^ j), Real.log x.1.asIdeal.absNorm from mod_cast h.symm, ← Finset.sum_coe_sort]
    refine Finset.sum_le_sum_of_injOn (fun x => ⟨_, above x.2⟩) (fun x _ y _ e => ?_) (by simp) (fun x _ => ?_) fun _ _ _ => by positivity
    · have e : x.1.1 = y.1.1 := HeightOneSpectrum.ext congr($e.1)
      have := (mem_powers.1 x.2).trans (mem_powers.1 y.2).symm
      rw [size, size, e] at this
      exact Subtype.ext (Prod.ext e (PNat.eq (Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm _) this)))
    · have := (above x.2).2
      rw [← Ideal.pow_inertiaDeg p]; simp [mul_comm]
  rw [← Finset.mul_sum, mul_le_mul_iff_right₀ pl, ← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (.span {(p : ℤ)})] at le
  have all (Q : A) (_ : Q ∈ Finset.univ) : Q.1.inertiaDeg ℤ ≤ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ..)
  have := (Finset.sum_eq_sum_iff_of_le all).1 ((Finset.sum_le_sum all).antisymm (mod_cast le)) ⟨P, ‹_›, Arithmetic.liesOver hp m⟩ (by simp)
  exact Ideal.ramificationIdx_eq_one_iff.1 ((Nat.mul_eq_right (Ideal.inertiaDeg_pos ..).ne').1 this.symm)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}

theorem inertia_le_of_stab (h : Matches γ c) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] {p : Nat.Primes} {v}
    (l : Z.HasLength (c.stab v) (Real.log p)) (k : ∀ u ∈ c.stab v, Z.pos u = 0 → γ u ∈ E.fixingSubgroup) : inertia p ≤ E.fixingSubgroup := by
  have := Zeros.riemann Main.riemann
  obtain ⟨κ, _, solved, ae⟩ := GaloisCurveConstruction.exists_spectrum h.arithmetic
  obtain ⟨_, s⟩ := h.setting solved.crosses
  obtain ⟨θ, m, e⟩ := l.mem
  have index : E.fixingSubgroup.index = finrank ℚ E := E.finrank_eq_fixingSubgroup_index.symm
  have pos : 0 < E.fixingSubgroup.index := index ▸ finrank_pos
  refine (inertia_le_iff_isUnramifiedAt E p.2).2 fun P _ => isUnramifiedAt_of_mangoldt (j := E.fixingSubgroup.index) p.2 ?_ P
  rw [← s.terms (reciprocal_field E) (Hecke.primitive_of_top _ rfl) Hecke.one_t p.2 pos, integral_congr_ae (g := fun _ => (finrank ℚ E : ℂ)), integral_const, s.real_univ p.2 pos]; rfl
  filter_upwards [ae p v l _ pos] with z i
  have : γ z ∈ E.fixingSubgroup := by
    obtain ⟨g, u, a, b, rfl⟩ := i
    have := mul_mem (E.fixingSubgroup.pow_index_mem (γ θ)) (k _ (mul_mem (inv_mem (pow_mem m E.fixingSubgroup.index)) a) (by simp [b, e]))
    simpa using Subgroup.Normal.conj_mem inferInstance _ this (γ g)
  rw [Set.eq_univ_of_forall (s := MulAction.fixedBy _ _) (QuotientGroup.forall_mk.2 fun g => by simpa using this), Set.ncard_univ, ← index]; rfl

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
