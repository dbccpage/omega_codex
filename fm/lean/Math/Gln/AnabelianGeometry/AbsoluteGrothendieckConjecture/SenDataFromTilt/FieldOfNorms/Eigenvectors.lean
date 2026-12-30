import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Roots

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem smul_eq_of_pow_eq_one_of_not_dvd {m : ℕ} (hm0 : 0 < m) (hpm : ¬ p ∣ m) {ζ : ℂ_[p]} (hζ : ζ ^ m = 1)
    (σ : baseGaloisGroup p) : σ • ζ = ζ := by
  have hint : IsIntegral (PadicAlgCl p) ζ :=
    IsIntegral.of_pow hm0 (by rw [hζ]; exact isIntegral_one)
  obtain ⟨a, rfl⟩ := exists_padicAlgCl_coe_eq_of_isIntegral ζ hint
  have ha : a ^ m = 1 := by
    apply UniformSpace.Completion.coe_injective
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hζ]
    exact (map_one (algebraMap (PadicAlgCl p) ℂ_[p])).symm
  have hU : a ∈ maxUnramified p := IntermediateField.subset_adjoin _ _ ⟨m, hm0, hpm, ha⟩
  show (σ : padicAbsGaloisGroup p) • ((a : PadicAlgCl p) : ℂ_[p]) = _
  rw [padicAbsGalois_smul_coe, padicInertiaSubgroup_fix_K0 σ a hU]

theorem smul_eq_of_pow_prime_eq_one_of_mem_ker {ζ : ℂ_[p]} (hζ : ζ ^ p = 1) {σ : baseGaloisGroup p} (hσ : σ ∈ cyclotomicCharKer p) :
    σ • ζ = ζ := by
  have h1 : inertiaCyclotomicChar p σ = 1 := MonoidHom.mem_ker.1 hσ
  have h := inertiaCyclotomicChar_cyc 1 ζ (by rw [pow_one]; exact hζ) σ
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
  rw [h, h1, Units.val_one, map_one, ZMod.val_one, pow_one]

theorem padicComplex_norm_natCast_of_not_dvd {m : ℕ} (hpm : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  have e : (m : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (m : ℚ_[p]) := (map_natCast _ _).symm
  rw [e, padicComplex_norm_algebraMap, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm

theorem charP_norm_natCast_of_not_dvd {Cb : Type} [NontriviallyNormedField Cb] [CharP Cb p] {m : ℕ}
    (hpm : ¬ p ∣ m) : ‖(m : Cb)‖ = 1 := by
  have hz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz
  have h2 : (m : Cb) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) Cb) h1
    rwa [map_pow, map_natCast, map_one] at this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.out.two_le; omega)).1 h3

theorem padicComplex_exists_isPrimitiveRoot {m : ℕ} (hm : 0 < m) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ m := by
  have : NeZero (m : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  exact HasEnoughRootsOfUnity.prim

theorem normedField_norm_eq_one_of_pow_eq_one {F : Type} [NormedField F] {m : ℕ} (hm : 0 < m) {ζ : F}
    (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have h := congrArg norm hζ
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h

def eigenComponent {X : Type} [Field X] [MulSemiringAction (baseGaloisGroup p) X] (σ : baseGaloisGroup p) (ζ : X)
    (m i : ℕ) (y : X) : X :=
  (m : X)⁻¹ * ∑ j ∈ Finset.range m, ζ ^ (i * (m - j)) * ((σ ^ j) • y)

variable {X : Type} [NormedField X] [MulSemiringAction (baseGaloisGroup p) X]
variable {σ : baseGaloisGroup p} {ζ : X} {m : ℕ}

theorem baseGaloisGroup_smul_natCast_inv (g : baseGaloisGroup p) (n : ℕ) : g • (n : X)⁻¹ = (n : X)⁻¹ := by
  have h : g • (n : X) = n := map_natCast (MulSemiringAction.toRingHom (baseGaloisGroup p) X g) n
  rw [smul_inv'', h]

theorem eigenComponent_eigen (hζ : ζ ^ m = 1) (hσζ : σ • ζ = ζ) {y : X} (hy : (σ ^ m) • y = y)
    (i : ℕ) : σ • eigenComponent σ ζ m i y = ζ ^ i * eigenComponent σ ζ m i y := by
  set f : ℕ → X := fun j => ζ ^ (i * (m - j)) * ((σ ^ j) • y) with hf
  have hsm : ∀ j ∈ Finset.range m, σ • (ζ ^ (i * (m - j)) * ((σ ^ j) • y)) = ζ ^ i * f (j + 1) := by
    intro j hj
    have hj' : j < m := Finset.mem_range.1 hj
    rw [smul_mul', smul_pow', hσζ, ← mul_smul, ← pow_succ', hf]
    simp only
    have e : i * (m - j) = i + i * (m - (j + 1)) := by
      have e' : m - j = (m - (j + 1)) + 1 := by omega
      rw [e']; ring
    rw [e, pow_add]; ring
  have hsum : ∑ j ∈ Finset.range m, f (j + 1) = ∑ j ∈ Finset.range m, f j := by
    have h1 := Finset.sum_range_succ f m
    have h2 := Finset.sum_range_succ' f m
    have hfm : f m = f 0 := by
      simp only [hf, Nat.sub_self, Nat.mul_zero, pow_zero, Nat.sub_zero, one_mul, one_smul]
      rw [hy, mul_comm i m, pow_mul, hζ, one_pow, one_mul]
    rw [hfm] at h1
    exact add_right_cancel (h2.symm.trans h1)
  unfold eigenComponent
  rw [smul_mul', Finset.smul_sum, Finset.sum_congr rfl hsm, ← Finset.mul_sum, hsum,
    baseGaloisGroup_smul_natCast_inv]
  ring

theorem eigenComponent_sum (hm : 0 < m) (hm0 : (m : X) ≠ 0) (hζ : IsPrimitiveRoot ζ m) (y : X) :
    ∑ i ∈ Finset.range m, eigenComponent σ ζ m i y = y := by
  unfold eigenComponent
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hin : ∀ j ∈ Finset.range m, ∑ i ∈ Finset.range m, ζ ^ (i * (m - j)) * ((σ ^ j) • y) =
      (if j = 0 then (m : X) else 0) * ((σ ^ j) • y) := by
    intro j hj
    rw [← Finset.sum_mul]
    congr 1
    have e : ∀ i, ζ ^ (i * (m - j)) = (ζ ^ (m - j)) ^ i := fun i => by rw [← pow_mul, mul_comm]
    simp only [e]
    split_ifs with h0
    · rw [h0, Nat.sub_zero, hζ.pow_eq_one]; simp
    · have hne : ζ ^ (m - j) ≠ 1 := by
        rw [Ne, hζ.pow_eq_one_iff_dvd]
        intro hd
        have := Nat.le_of_dvd (by have := Finset.mem_range.1 hj; omega) hd
        have := Finset.mem_range.1 hj
        omega
      have hg := geom_sum_mul (ζ ^ (m - j)) m
      have hx : (ζ ^ (m - j)) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hx, sub_self] at hg
      rcases mul_eq_zero.1 hg with h | h
      · first | exact absurd (sub_eq_zero.1 h) hne | exact h
      · first | exact absurd (sub_eq_zero.1 h) hne | exact h
  rw [Finset.sum_congr rfl hin, Finset.sum_eq_single 0]
  · simp only [if_true, pow_zero, one_smul]
    rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  · intro j _ hj; rw [if_neg hj, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hm) h

theorem eigenComponent_fix {H H' : Subgroup (baseGaloisGroup p)} (hσ : σ ∈ H)
    (hn : ∀ g ∈ H, ∀ h ∈ H', g * h * g⁻¹ ∈ H') (hζ : ∀ h ∈ H', h • ζ = ζ) {y : X}
    (hy : isFixedBySubgroup p H' y) (i : ℕ) : isFixedBySubgroup p H' (eigenComponent σ ζ m i y) := by
  intro h hh
  unfold eigenComponent
  rw [smul_mul', Finset.smul_sum, baseGaloisGroup_smul_natCast_inv]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_mul', smul_pow', hζ h hh]
  congr 1
  have hc : (σ ^ j)⁻¹ * h * ((σ ^ j)⁻¹)⁻¹ ∈ H' :=
    hn _ (H.inv_mem (H.pow_mem hσ j)) h hh
  rw [inv_inv] at hc
  have e : h * σ ^ j = σ ^ j * ((σ ^ j)⁻¹ * h * σ ^ j) := by group
  rw [← mul_smul, e, mul_smul, hy _ hc]

theorem eigenComponent_norm [IsUltrametricDist X] (hiso : ∀ (g : baseGaloisGroup p) (x : X), ‖g • x‖ = ‖x‖)
    (hm : 0 < m) (hζ : ζ ^ m = 1) (y : X) (i : ℕ) :
    ‖eigenComponent σ ζ m i y‖ ≤ ‖(m : X)⁻¹‖ * ‖y‖ := by
  unfold eigenComponent
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun j _ => ?_)
  rw [norm_mul, norm_pow, normedField_norm_eq_one_of_pow_eq_one hm hζ, one_pow, one_mul, hiso]

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
