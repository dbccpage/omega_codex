import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

section

variable {p : ℕ} [Fact p.Prime]

theorem exists_toZModPow_eq_of_compatible (c : ∀ r : ℕ, ZMod (p ^ r))
    (hc : ∀ r, ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) (c (r + 1)) = c r) :
    ∃ z : ℤ_[p], ∀ r, PadicInt.toZModPow r z = c r := by
  have hi : ∀ i, (p : ℤ) ^ i ∣ ((c (i + 1)).val : ℤ) - ((c i).val : ℤ) := by
    intro i
    have h := hc i
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
    have h2 : (((c i).val : ℤ) : ZMod (p ^ i)) = (((c (i + 1)).val : ℤ) : ZMod (p ^ i)) := by
      rw [Int.cast_natCast, Int.cast_natCast, h, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    exact_mod_cast h2
  refine ⟨PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => ((c i).val : ℤ)) p hi), fun r => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p hi, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem cont_of_mod {X : Type*} [TopologicalSpace X] (f : X → ℤ_[p])
    (hf : ∀ r : ℕ, IsLocallyConstant fun x => PadicInt.toZModPow r (f x)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε hp1
  filter_upwards [(hf r).eventually_eq x] with y hy
  have hmem : f y - f x ∈ Ideal.span {(p : ℤ_[p]) ^ r} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hy, sub_self]
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hmem
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hmem ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hr

variable {μ : Type*} [Monoid μ]

theorem monoidAlgebra_ext_of_toZModPow {X Y : MonoidAlgebra ℤ_[p] μ}
    (h : ∀ r : ℕ, MonoidAlgebra.mapRingHom μ (PadicInt.toZModPow r) X =
      MonoidAlgebra.mapRingHom μ (PadicInt.toZModPow r) Y) : X = Y := by
  apply MonoidAlgebra.ext
  ext ζ
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  have := congrArg (fun W => W.coeff ζ) (h r)
  simpa only [MonoidAlgebra.coeff_mapRingHom] using this

theorem exists_lim_alg [Finite μ] (c : ∀ r : ℕ, MonoidAlgebra (ZMod (p ^ r)) μ)
    (hc : ∀ r, MonoidAlgebra.mapRingHom μ
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))) (c (r + 1)) = c r) :
    ∃ X : MonoidAlgebra ℤ_[p] μ, ∀ r,
      MonoidAlgebra.mapRingHom μ (PadicInt.toZModPow r) X = c r := by
  have hz : ∀ ζ : μ, ∃ z : ℤ_[p], ∀ r, PadicInt.toZModPow r z = (c r).coeff ζ := fun ζ =>
    exists_toZModPow_eq_of_compatible (fun r => (c r).coeff ζ) (fun r => by
      have := congrArg (fun W => W.coeff ζ) (hc r)
      simpa only [MonoidAlgebra.coeff_mapRingHom] using this)
  choose z hz using hz
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm z), fun r => ?_⟩
  apply MonoidAlgebra.ext
  ext ζ
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_ofCoeff]
  change PadicInt.toZModPow r (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm z) ζ) = _
  rw [Equiv.apply_symm_apply, hz]

theorem liftNCRingHom_eq_sum_coeff [Fintype μ] {K : Type*} [CommRing K] (ι : ℤ_[p] →+* K) (χ : μ →* K)
    (hc : ∀ x y, Commute (ι x) (χ y)) (X : MonoidAlgebra ℤ_[p] μ) :
    MonoidAlgebra.liftNCRingHom ι χ hc X = ∑ ζ, ι (X.coeff ζ) * χ ζ := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single X]
  rw [map_finsuppSum]
  simp only [MonoidAlgebra.liftNCRingHom_single]
  rw [Finsupp.sum_fintype]
  intro ζ
  simp

theorem continuous_liftNCRingHom_of_continuous_coeff [Fintype μ] {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (ι : ℤ_[p] →+* K) (hι : Continuous ι) (χ : μ →* K)
    (hc : ∀ x y, Commute (ι x) (χ y)) {X : Type*} [TopologicalSpace X]
    (f : X → MonoidAlgebra ℤ_[p] μ) (hf : ∀ ζ, Continuous fun x => (f x).coeff ζ) :
    Continuous fun x => MonoidAlgebra.liftNCRingHom ι χ hc (f x) := by
  simp only [liftNCRingHom_eq_sum_coeff]
  exact continuous_finsetSum _ fun ζ _ => (hι.comp (hf ζ)).mul continuous_const

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
