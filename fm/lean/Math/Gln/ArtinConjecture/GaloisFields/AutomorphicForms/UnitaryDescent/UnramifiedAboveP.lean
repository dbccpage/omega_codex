import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.UnramifiedCMField
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem finrank_sqrtField_le_two (a : ℚ) : Module.finrank ℚ (sqrtF a) ≤ 2 := by
  have hi : IsIntegral ℚ (ArtinGalois.Data.sq a) := Algebra.IsIntegral.isIntegral _
  unfold sqrtF
  rw [IntermediateField.adjoin.finrank hi]
  have hne : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero two_pos a
  have hev : Polynomial.aeval (ArtinGalois.Data.sq a) (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sq_sq']; simp
  have h := minpoly.degree_le_of_ne_zero ℚ (ArtinGalois.Data.sq a) hne hev
  rw [Polynomial.degree_X_pow_sub_C two_pos] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem absNorm_p (K : Type) [Field K] [NumberField K] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
  simp

theorem finrank_k {d1 : I1} (d2 : I2 d1) : Module.finrank ℚ d2.k ≤ 8 := by
  unfold I2.k I2.E
  calc Module.finrank ℚ ↥(sqrtF (-(d2.q1 : ℚ)) ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2))
      ≤ Module.finrank ℚ ↥(sqrtF (-(d2.q1 : ℚ)) ⊔ sqrtF (-(d2.q2 : ℚ))) *
          Module.finrank ℚ ↥(sqrtF ((d2.l1 : ℚ) * d2.l2)) := IntermediateField.finrank_sup_le _ _
    _ ≤ (Module.finrank ℚ ↥(sqrtF (-(d2.q1 : ℚ))) * Module.finrank ℚ ↥(sqrtF (-(d2.q2 : ℚ)))) * 2 :=
        Nat.mul_le_mul (IntermediateField.finrank_sup_le _ _) (finrank_sqrtField_le_two _)
    _ ≤ (2 * 2) * 2 := Nat.mul_le_mul (Nat.mul_le_mul (finrank_sqrtField_le_two _) (finrank_sqrtField_le_two _)) le_rfl
    _ = 8 := by norm_num

theorem not_sq {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) (hK : Module.finrank ℚ K ≤ 8)
    (a b c d : RamanujanSelberg.Pl K) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (na : Ideal.absNorm a.asIdeal = p ^ 2) (nb : Ideal.absNorm b.asIdeal = p ^ 2)
    (nc : Ideal.absNorm c.asIdeal = p ^ 2) (nd : Ideal.absNorm d.asIdeal = p ^ 2)
    (mb : (p : 𝓞 K) ∈ b.asIdeal) (mc : (p : 𝓞 K) ∈ c.asIdeal) (md : (p : 𝓞 K) ∈ d.asIdeal) :
    (p : 𝓞 K) ∉ a.asIdeal ^ 2 := by
  intro h2
  have cop : ∀ x y : RamanujanSelberg.Pl K, x ≠ y → IsCoprime x.asIdeal y.asIdeal := fun x y h => by
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne x.isMaximal y.isMaximal
      (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e))
  have dv : ∀ (I : Ideal (𝓞 K)), (p : 𝓞 K) ∈ I → I ∣ Ideal.span {(p : 𝓞 K)} := fun I hI =>
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hI)
  have d1 : a.asIdeal ^ 2 * b.asIdeal * c.asIdeal * d.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
    refine IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ (dv _ h2) (dv _ mb)) (dv _ mc)) (dv _ md)
    · exact ((cop a d had).pow_left.mul_left (cop b d hbd)).mul_left (cop c d hcd)
    · exact (cop a c hac).pow_left.mul_left (cop b c hbc)
    · exact (cop a b hab).pow_left
  have := map_dvd Ideal.absNorm d1
  rw [map_mul, map_mul, map_mul, map_pow, na, nb, nc, nd, absNorm_p] at this
  have e : (p ^ 2) ^ 2 * p ^ 2 * p ^ 2 * p ^ 2 = p ^ 10 := by ring
  rw [e, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at this
  omega

theorem cPl_cPl {K : Type} [Field K] [NumberField K] [IsCMField K] (w : RamanujanSelberg.Pl K) :
    AutomorphyLiftingStatement.conjPlace K (AutomorphyLiftingStatement.conjPlace K w) = w := (eq_cPl (ArtinGaloisProofs.B3low.conj_symm (conjPl_cPl w))).symm

section ram
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem ram_gen (d3 : I3 p d1 d2) [IsCMField d2.k] (w w' : RamanujanSelberg.Pl d2.k) (v v' : Ideal Zb) (hv : Over p v)
    (hv' : Over p v') (hw : w.asIdeal = v.under (𝓞 d2.k)) (hw' : w'.asIdeal = v'.under (𝓞 d2.k))
    (hq : qN d2.k v = p ^ 2) (hq' : qN d2.k v' = p ^ 2) (hne : w ≠ w') (hnc : w ≠ AutomorphyLiftingStatement.conjPlace d2.k w') :
    (p : 𝓞 d2.k) ∉ w.asIdeal ^ 2 := by
  have hp : p.Prime := Fact.out
  have c1 : AutomorphyLiftingStatement.conjPlace d2.k w ≠ w := ArtinGaloisProofs.B3low.not_self_conj d3 (conjPl_cPl w) hv.1 hv.2 hw.symm
  have c2 : AutomorphyLiftingStatement.conjPlace d2.k w' ≠ w' := ArtinGaloisProofs.B3low.not_self_conj d3 (conjPl_cPl w') hv'.1 hv'.2 hw'.symm
  have nw : Ideal.absNorm w.asIdeal = p ^ 2 := (ArtinGaloisProofs.B3low.absNorm_eq_residueCard hw).trans hq
  have nw' : Ideal.absNorm w'.asIdeal = p ^ 2 := (ArtinGaloisProofs.B3low.absNorm_eq_residueCard hw').trans hq'
  have mw' := p_mem d3 hv' hw'
  have mw := p_mem d3 hv hw
  refine not_sq p hp (finrank_k d2) w (AutomorphyLiftingStatement.conjPlace d2.k w) w' (AutomorphyLiftingStatement.conjPlace d2.k w') (Ne.symm c1) hne hnc ?_ ?_ c2.symm
    nw ((ArtinGaloisProofs.B3low.absNorm_conj (conjPl_cPl w)).trans nw) nw' ((ArtinGaloisProofs.B3low.absNorm_conj (conjPl_cPl w')).trans nw')
    ((ArtinGaloisProofs.B3low.natCast_mem_conj (conjPl_cPl w) p).1 mw) mw' ((ArtinGaloisProofs.B3low.natCast_mem_conj (conjPl_cPl w') p).1 mw')
  · intro h; apply hnc; rw [← h, cPl_cPl]
  · intro h; apply hne
    have := congrArg (AutomorphyLiftingStatement.conjPlace d2.k) h
    rwa [cPl_cPl, cPl_cPl] at this

theorem prime_not_mem_sq_first_place (d3 : I3 p d1 d2) [IsCMField d2.k] (w : RamanujanSelberg.Pl d2.k) (hw : w.asIdeal = d3.v0.under (𝓞 d2.k)) :
    (p : 𝓞 d2.k) ∉ w.asIdeal ^ 2 := by
  obtain ⟨w', hw'⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_prime_mem (K := d2.k) p Fact.out d3.o1.1 d3.o1.2
  exact ram_gen d3 w w' d3.v0 d3.v1 d3.o0 d3.o1 hw hw' d3.deg0 d3.deg1 (w0_ne_w1 d3 hw hw')
    (ArtinGaloisProofs.B3low.ne_conj d3 hw hw' (conjPl_cPl w'))

theorem prime_not_mem_sq_second_place (d3 : I3 p d1 d2) [IsCMField d2.k] (w : RamanujanSelberg.Pl d2.k) (hw : w.asIdeal = d3.v1.under (𝓞 d2.k)) :
    (p : 𝓞 d2.k) ∉ w.asIdeal ^ 2 := by
  obtain ⟨w', hw'⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_prime_mem (K := d2.k) p Fact.out d3.o0.1 d3.o0.2
  refine ram_gen d3 w w' d3.v1 d3.v0 d3.o1 d3.o0 hw hw' d3.deg1 d3.deg0 (w0_ne_w1 d3 hw' hw).symm ?_
  intro h
  apply ArtinGaloisProofs.B3low.ne_conj d3 hw' hw (conjPl_cPl w)
  rw [h, cPl_cPl]

end ram

end ArtinGaloisProofs.UnitaryDescentSetup
