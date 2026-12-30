import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
section
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial
noncomputable section
namespace ModularityOverCMFields.ComplexAutTranscendental

def scale₃ {ι : Type} [DecidableEq ι] (i₀ : ι) (c : ℚ) : ι → MvPolynomial ι ℚ :=
  fun i => if i = i₀ then C c * X i else X i

lemma aeval_scaling_comp_eq_id {ι : Type} [DecidableEq ι] (i₀ : ι) (c d : ℚ) (h : c * d = 1) :
    (aeval (scale₃ i₀ c)).comp (aeval (scale₃ i₀ d)) = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp [scale₃, ← mul_assoc, ← C_mul, mul_comm d c, h]
  · simp [scale₃, hi]

def mvPolynomialScalingEquiv {ι : Type} [DecidableEq ι] (i₀ : ι) (c : ℚ) (h : c ≠ 0) : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval (scale₃ i₀ c)) (aeval (scale₃ i₀ c⁻¹)) (aeval_scaling_comp_eq_id _ _ _ (mul_inv_cancel₀ h))
    (aeval_scaling_comp_eq_id _ _ _ (inv_mul_cancel₀ h))

theorem aut_scale (A : ℂ) (hA : Transcendental ℚ A) (c : ℚ) (hc : c ≠ 0) :
    ∃ τ : ℂ ≃+* ℂ, τ A = c * A := by
  classical
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := {A})
    ((algebraicIndependent_unique_type_iff (ι := ({A} : Set ℂ))).2 hA)
  have hi := hb.1
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ := hb.isAlgebraic
  have : IsAlgClosure (Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ := ⟨inferInstance, inferInstance⟩
  let i₀ : t := ⟨A, ht rfl⟩
  let φ := ((hi.aevalEquiv.symm.trans (mvPolynomialScalingEquiv i₀ c hc)).trans hi.aevalEquiv).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ, ?_⟩
  have e : algebraMap _ ℂ (hi.aevalEquiv (X i₀)) = A := by
    rw [hi.algebraMap_aevalEquiv]; simp [i₀]
  conv_lhs => rw [← e]
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  have : φ (hi.aevalEquiv (X i₀)) = hi.aevalEquiv (C c * X i₀) := by
    simp [φ, mvPolynomialScalingEquiv, scale₃]
  rw [this, hi.algebraMap_aevalEquiv]
  simp [i₀]

end ModularityOverCMFields.ComplexAutTranscendental
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
noncomputable section
namespace ModularityOverCMFields.ComplexAutTranscendental

lemma rng (j : Qb →+* ℂ) (A : ℂ) (h : IsAlgebraic ℚ A) : A ∈ Set.range j := by
  have hi := h.isIntegral
  have hs : ((minpoly ℚ A).map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
  have hr : (((minpoly ℚ A).map (algebraMap ℚ Qb)).map j).IsRoot A := by
    rw [Polynomial.map_map, Subsingleton.elim (j.comp (algebraMap ℚ Qb)) (algebraMap ℚ ℂ)]
    simp [IsRoot, eval_map_algebraMap]
  exact hs.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hi)) hr

lemma nrm (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (h : ‖(p : Ql l)‖ < 1) : l = p := by
  have e : (p : Ql l) = ((p : ℚ_[l]) : PadicAlgCl l) := by simp
  rw [e, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at h
  exact (Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h

def toC (j : Qb →+* ℂ) : Zb →+* integralClosure ℤ ℂ :=
  RingHom.codRestrict (j.comp (algebraMap Zb Qb)) (integralClosure ℤ ℂ) fun z =>
    map_isIntegral_int j (RingOfIntegers.isIntegral_coe z)

lemma toC_bij (j : Qb →+* ℂ) : Function.Bijective (toC j) := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · exact RingOfIntegers.ext (j.injective (congrArg Subtype.val h))
  · have hy : IsIntegral ℤ (y : ℂ) := y.2
    obtain ⟨x, hx⟩ := rng j y (hy.tower_top (A := ℚ)).isAlgebraic
    have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by
      show IsIntegral ℤ (j x)
      rw [hx]; exact hy)
    exact ⟨⟨x, hxi⟩, Subtype.ext hx⟩

theorem part1 (p : ℕ) [Fact p.Prime] (𝔓 : Ideal Zb) (j : Qb →+* ℂ) (hm : 𝔓.IsMaximal) (hp : (p : Zb) ∈ 𝔓) :
    ∃ (ι : Ql p ≃+* ℂ) (e : Qb →+* Ql p), (∀ x, ι (e x) = j x) ∧ ∀ z : Zb, z ∈ 𝔓 ↔ ‖e z‖ < 1 := by
  let E := RingEquiv.ofBijective (toC j) (toC_bij j)
  have hl : (𝔓.comap E.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ E.symm.surjective
  obtain ⟨l, hF, ι, h⟩ := CellEstimates.HeckeCongruences.iotaInduces _ hl
  have key : ∀ z : Zb, z ∈ 𝔓 ↔ ‖ι.symm (j z)‖ < 1 := fun z => by
    have := h (E z)
    rw [Ideal.mem_comap, RingEquiv.symm_apply_apply] at this
    exact this
  have hlp : l = p := nrm l p Fact.out (by simpa using (key _).1 hp)
  subst hlp
  exact ⟨ι, ι.symm.toRingHom.comp j, fun x => by simp, key⟩

theorem part2 (p : ℕ) [Fact p.Prime] (A : ℂ) (h : ∀ ι : Ql p ≃+* ℂ, ‖ι.symm A‖ = 1) : IsAlgebraic ℚ A := by
  by_contra hn
  have pp : p.Prime := Fact.out
  obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨τ, hτ⟩ := aut_scale A hn p (by exact_mod_cast pp.ne_zero)
  have e : (ι₀.trans τ.symm).symm A = (p : Ql p) * ι₀.symm A := by
    simp [RingEquiv.symm_trans_apply, hτ]
  have h2 := h (ι₀.trans τ.symm)
  rw [e, norm_mul, h ι₀, mul_one] at h2
  have e2 : (p : Ql p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [e2, PadicAlgCl.norm_extends] at h2
  have := Padic.norm_natCast_lt_one_iff (p := p) (n := p)
  exact absurd (this.2 dvd_rfl) (by rw [h2]; exact lt_irrefl _)

theorem padicComplexIsoExists_holds : ModularityOverCMFields.Z.PadicComplexIsoExists :=
  ⟨fun p _ 𝔓 j hm hp => part1 p 𝔓 j hm hp, fun p _ A _ h => part2 p A h,
    (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom, fun A h => rng _ A h⟩

end ModularityOverCMFields.ComplexAutTranscendental
end
end
