import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.LevelMaps
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.AdicCompletion
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Polynomial
namespace ArtinGaloisProofs.eis178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyc_shape (m : ℕ) : ∃ H : ℤ[X], (cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1) =
    X ^ (p ^ m * (p - 1)) + C (p : ℤ) * (1 + X * H) := by
  have hp : p.Prime := Fact.out
  set F := (cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1) with hF
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p m
  have hmon : F.Monic := by simpa using (cyclotomic.monic (p ^ (m + 1)) ℤ).comp_X_add_C 1
  have hdeg : F.natDegree = p ^ m * (p - 1) := by
    have h1 : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
    rw [hF, natDegree_comp, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp, h1, mul_one]
  have hdvd : C (p : ℤ) ∣ F - X ^ (p ^ m * (p - 1)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy i (p ^ m * (p - 1)) with h | h | h
    · rw [if_neg (ne_of_lt h), sub_zero]
      have := hE.mem (n := i) (by rw [hdeg]; exact h)
      exact Ideal.mem_span_singleton.1 this
    · subst h
      rw [if_pos rfl, ← hdeg, ← leadingCoeff, hmon.leadingCoeff, sub_self]
      exact dvd_zero _
    · rw [if_neg (ne_of_gt h), sub_zero, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h)]
      exact dvd_zero _
  obtain ⟨G, hG⟩ := hdvd
  have h0 : G.eval 0 = 1 := by
    have e := congrArg (eval 0) hG
    have e1 : F.eval 0 = (p : ℤ) := by
      rw [hF, eval_comp]; simp
    have hpos : 0 < p ^ m * (p - 1) := Nat.mul_pos (pow_pos hp.pos m) (by have := hp.two_le; omega)
    rw [eval_sub, e1, eval_pow, eval_X, zero_pow (ne_of_gt hpos), sub_zero, eval_mul, eval_C] at e
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_right_eq_self₀.1 e.symm).resolve_right hp0
  have hX : X ∣ G - 1 := by
    rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_zero_eq_eval_zero, h0, sub_self]
  obtain ⟨H, hH⟩ := hX
  exact ⟨H, by linear_combination hG + C (p : ℤ) * hH⟩

section O
variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {f n : ℕ} {zr : Roots p} {ιO : O →+* Qp p}

theorem zeta_prim (zr : Roots p) (m : ℕ) : IsPrimitiveRoot (zr.ζ (m + 1)) (p ^ (m + 1)) := by
  have h := orderOf_eq_prime_pow (p := p) (n := m) (x := zr.ζ (m + 1))
    (by simpa using ArtinGaloisProofs.beta178.zeta_ne zr (m + 1) (by omega)) (ArtinGaloisProofs.beta178.zeta_pow zr (m + 1))
  rw [← h]; exact IsPrimitiveRoot.orderOf _

theorem eis_unit (hL : ArtinGalois.AinfAnnulus.IsLayer p O f n zr ιO) (hn : 1 ≤ n) :
    ∃ v : O, IsUnit v ∧ ArtinGalois.AinfAnnulus.PolynomialVariableImage p O ^ ((p - 1) * p ^ (n - 1)) = (p : O) * v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨H, hH⟩ := cyc_shape (p := p) m
  set x := ArtinGalois.AinfAnnulus.PolynomialVariableImage p O
  have hz : aeval x ((cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1)) = 0 := by
    apply hL.inj
    rw [map_zero]
    change ιO.toIntAlgHom (aeval x _) = 0
    rw [← aeval_algHom_apply, aeval_comp]
    simp only [RingHom.toIntAlgHom_coe, map_add, aeval_X, map_one]
    change aeval (ιO (ArtinGalois.AinfAnnulus.PolynomialVariableImage p O) + 1) _ = 0
    rw [hL.X_eq, sub_add_cancel, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (zeta_prim zr m).isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
  rw [hH] at hz
  simp only [map_add, map_pow, aeval_X, map_mul, map_one, map_natCast] at hz
  have hj : x ∈ (⊥ : Ideal O).jacobson := by
    have := hL.complete
    exact IsAdicComplete.le_jacobson_bot (Ideal.span {x}) (Ideal.mem_span_singleton_self x)
  have hu : IsUnit (x * aeval x H + 1) := Ideal.mem_jacobson_bot.1 hj _
  refine ⟨-(1 + x * aeval x H), by rw [IsUnit.neg_iff, add_comm]; exact hu, ?_⟩
  rw [show (p - 1) * p ^ (m + 1 - 1) = p ^ m * (p - 1) by simp [mul_comm]]
  linear_combination hz
end O
end
end ArtinGaloisProofs.eis178
