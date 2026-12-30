import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Approximation.PrimesDividingPolynomialValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoPlacesOverOnePrime
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k]

theorem der_ne (θ : 𝓞 k) : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := fun h => by
  have hi := Algebra.IsIntegral.isIntegral (R := ℤ) θ
  have h0 := minpoly.natDegree_pos hi
  have d := minpoly.isIntegrallyClosed_dvd hi h
  have z := eq_zero_of_dvd_of_natDegree_lt d (natDegree_derivative_lt h0.ne')
  exact h0.ne' (natDegree_eq_zero_of_derivative_eq_zero z)

theorem place (p : ℕ) (hp : p.Prime) (Q : Ideal (𝓞 k)) (hQ : Q.IsPrime) (h : (p : 𝓞 k) ∈ Q) :
    ∃ (u : Pl k) (f : ℕ), u.asIdeal = Q ∧ 0 < f ∧ q u = (p : ℝ) ^ f := by
  have nb : Q ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot] at h
    exact hp.ne_zero (by exact_mod_cast h)
  obtain ⟨f, f1, hf⟩ := GeneralLinearForms.Proofs₂.PlaceNormsFirst.norm_pow p hp (⟨Q, hQ, nb⟩ : Pl k) h
  exact ⟨⟨Q, hQ, nb⟩, f, rfl, f1, by
    show ((Ideal.absNorm Q : ℕ) : ℝ) = _
    rw [show Ideal.absNorm Q = p ^ f from hf]; push_cast; rfl⟩

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → EigenvectorFromZeros.St_two := by
  intro _ _ k _ _ hk N hN
  obtain ⟨θ, hθ⟩ := gen hk
  set g := minpoly ℤ θ with hg
  have gm : g.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  set D := Ideal.absNorm (Ideal.span {aeval θ (derivative g)}) with hD
  have D0 : D ≠ 0 := fun e => der_ne θ (by simpa using Ideal.absNorm_eq_zero_iff.1 e)
  have Dm : (D : 𝓞 k) ∈ Ideal.span {aeval θ (derivative g)} := Ideal.absNorm_mem _
  obtain ⟨p, a, hp, pn, pa⟩ := euclid g (by omega) ((N : ℤ) * D) (by positivity)
  have pN : ¬ p ∣ N := fun h => pn ((Int.natCast_dvd_natCast.2 h).mul_right _)
  have pD : ¬ p ∣ D := fun h => pn ((Int.natCast_dvd_natCast.2 h).mul_left _)
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have pK : ((p : ℤ) : K) = 0 := by
    have : ((p : ZMod p) : ZMod p) = 0 := ZMod.natCast_self p
    simpa using congrArg (algebraMap (ZMod p) K) this
  let ι := Int.castRingHom K
  have r1 : eval₂ ι (a : K) g = 0 := by
    obtain ⟨z, hz⟩ := pa
    rw [show (a : K) = ι a from rfl, eval₂_at_apply, hz]
    simp [ι, pK]
  have r1' : IsRoot (g.map ι) (a : K) := by rw [IsRoot.def, eval_map]; exact r1
  set h := g.map ι /ₘ (X - C (a : K)) with hh
  have eh : (X - C (a : K)) * h = g.map ι := mul_divByMonic_eq_iff_isRoot.2 r1'
  have dh : h.degree ≠ 0 := by
    have : h.natDegree = g.natDegree - 1 := by rw [hh, natDegree_divByMonic _ (monic_X_sub_C _), gm.natDegree_map, natDegree_X_sub_C]
    intro e
    have := natDegree_eq_zero_iff_degree_le_zero.2 e.le
    omega
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root h dh
  have r2 : eval₂ ι b g = 0 := by rw [← eval_map, ← eh, eval_mul, hb.eq_zero, mul_zero]
  obtain ⟨Q1, P1, e1⟩ := lo θ (a : K) r1
  obtain ⟨Q2, P2, e2⟩ := lo θ b r2
  have pQ : ∀ (Q : Ideal (𝓞 k)) (c : K), (∀ f : ℤ[X], aeval θ f ∈ Q ↔ eval₂ ι c f = 0) → (p : 𝓞 k) ∈ Q := fun Q c e => by
    have := (e (C (p : ℤ))).2 (by rw [eval₂_C]; exact pK)
    simpa using this
  have ne : b ≠ (a : K) := fun e => by
    have d0 : eval₂ ι (a : K) (derivative g) = 0 := by
      rw [← eval_map, ← derivative_map, ← eh, derivative_mul, eval_add, eval_mul, eval_mul, ← e, hb.eq_zero]
      simp
    have m1 : (D : 𝓞 k) ∈ Q1 := (Ideal.span_singleton_le_iff_mem _).2 ((e1 _).2 d0) Dm
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 pD)
    refine P1.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : ((x : 𝓞 k)) * (p : 𝓞 k) + (y : 𝓞 k) * (D : 𝓞 k) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hxy
    rw [← this]
    exact Q1.add_mem (Q1.mul_mem_left _ (pQ Q1 _ e1)) (Q1.mul_mem_left _ m1)
  obtain ⟨u2, f2, a1, a2, a3⟩ := place p hp Q1 P1 (pQ Q1 _ e1)
  obtain ⟨u3, f3, b1, b2, b3⟩ := place p hp Q2 P2 (pQ Q2 _ e2)
  refine ⟨p, u2, u3, f2, f3, hp, pN, fun e => ne ?_, a2, b2, a3, b3, a1 ▸ pQ Q1 _ e1, b1 ▸ pQ Q2 _ e2⟩
  have : Q1 = Q2 := by rw [← a1, ← b1, e]
  have m := (e2 (X - C a)).1 (this ▸ (e1 (X - C a)).2 (by rw [eval₂_sub, eval₂_X, eval₂_C]; exact sub_self _))
  rw [eval₂_sub, eval₂_X, eval₂_C] at m
  exact sub_eq_zero.1 m

end GeneralLinearForms.Proofs₂.TwoPlacesOverOnePrime
