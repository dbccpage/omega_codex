import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.LatticeBoundUnfolded

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)

def basisImageVector (σ : padicInertiaSubgroup p) : Fin r → ℂ_[p] := fun i => σ • ((b i : M) : ℂ_[p])

def basisImageVectorSet (m : ℕ) : Set (Fin r → ℂ_[p]) :=
  {v | ∃ σ : padicInertiaSubgroup p, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ basisImageVector b σ = v}

theorem basisImageVectorSet_anti : Antitone (basisImageVectorSet b) := by
  intro m m' hmm' v ⟨σ, hσ, hv⟩
  refine ⟨σ, hσ.trans ?_, hv⟩
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem basisImageVectorSet_finite [FiniteDimensional (completedMaxUnramified p) M] : (basisImageVectorSet b 0).Finite := by
  refine (Set.Finite.pi (t := fun i => (minpoly (completedMaxUnramified p) ((b i : M) : ℂ_[p])).rootSet ℂ_[p])
    fun i => rootSet_finite _ _).subset ?_
  rintro v ⟨σ, -, rfl⟩ i -
  have hi : IsIntegral (completedMaxUnramified p) ((b i : M) : ℂ_[p]) :=
    IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral _)
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero hi, ?_⟩
  show aeval (inertiaAlgHom σ ((b i : M) : ℂ_[p])) _ = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

theorem basisImageVectorSet_stab [FiniteDimensional (completedMaxUnramified p) M] :
    ∃ n1, ∀ m, n1 ≤ m → basisImageVectorSet b m = basisImageVectorSet b n1 :=
  antitone_finite_eventually_const _ (basisImageVectorSet_anti b) (basisImageVectorSet_finite b)

theorem exists_fixes_basis_norm_char_sub_one_eq (hon : AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p) {n1 : ℕ}
    (hn1 : ∀ m, n1 ≤ m → basisImageVectorSet b m = basisImageVectorSet b n1) {n : ℕ} (hn : n1 ≤ n) (h1n : 1 ≤ n) :
    ∃ γ : padicInertiaSubgroup p, (∀ i, γ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) ∧
      ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(n : ℤ)) :=
    zpow_lt_zpow_right₀ hp1 (by omega)
  have hpn : ‖(p : ℤ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := PadicInt.norm_p_pow n
  have hpn1 : ‖(p : ℤ_[p]) ^ n‖ < 1 := by
    rw [hpn]; exact zpow_lt_one_of_neg₀ hp1 (by omega) |>.trans_le' le_rfl
  have hu : IsUnit (1 + (p : ℤ_[p]) ^ n) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hpn1.ne'),
      norm_one, max_eq_left hpn1.le]
  obtain ⟨σ, hσ⟩ := hon (n + 1) hu.unit
  rw [IsUnit.unit_spec] at hσ
  have hσ1 : ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - (1 + (p : ℤ_[p]) ^ n)‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      hσ, sub_self]
  have hσn : ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    have e : (inertiaCyclotomicChar p σ : ℤ_[p]) - 1 =
        ((inertiaCyclotomicChar p σ : ℤ_[p]) - (1 + (p : ℤ_[p]) ^ n)) + (p : ℤ_[p]) ^ n := by ring
    rw [e, PadicInt.norm_add_eq_max_of_ne (by rw [hpn]; exact (hσ1.trans_lt hlt).ne), hpn,
      max_eq_right (hσ1.trans hlt.le)]
  have hmem : basisImageVector b σ ∈ basisImageVectorSet b (n + 1) := by
    rw [hn1 (n + 1) (by omega), ← hn1 n hn]
    exact ⟨σ, hσn.le, rfl⟩
  obtain ⟨τ, hτ, hτv⟩ := hmem
  refine ⟨τ⁻¹ * σ, fun i => ?_, ?_⟩
  · have := congrFun hτv i
    simp only [basisImageVector] at this
    calc (τ⁻¹ * σ) • ((b i : M) : ℂ_[p]) = τ⁻¹ • σ • ((b i : M) : ℂ_[p]) := mul_smul _ _ _
      _ = τ⁻¹ • τ • ((b i : M) : ℂ_[p]) := by rw [this]
      _ = ((b i : M) : ℂ_[p]) := inv_smul_smul _ _
  · have e : (inertiaCyclotomicChar p (τ⁻¹ * σ) : ℤ_[p]) - 1 = ((inertiaCyclotomicChar p τ)⁻¹ : ℤ_[p]ˣ) *
        (((inertiaCyclotomicChar p σ : ℤ_[p]) - 1) + -((inertiaCyclotomicChar p τ : ℤ_[p]) - 1)) := by
      rw [map_mul, map_inv, Units.val_mul]
      linear_combination Units.inv_mul (inertiaCyclotomicChar p τ)
    rw [e, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_add_eq_max_of_ne, norm_neg,
      hσn, max_eq_left (hτ.trans hlt.le)]
    rw [norm_neg, hσn]
    exact (hτ.trans_lt hlt).ne'

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
