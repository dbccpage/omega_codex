import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_one_add_p_padicInt : IsUnit (1 + (p : ℤ_[p])) := by
  have h : -(p : ℤ_[p]) ∈ nonunits ℤ_[p] := by
    rw [PadicInt.mem_nonunits, norm_neg]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
  simpa [sub_neg_eq_add] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h

theorem exists_cyclotomic_eq_one_add_p : ∃ σ : padicInertiaSubgroup p, ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 + p := by
  have hon := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod_of_galoisAut p (AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia_holds p)
  have hcl : IsClosed (Set.range fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) :=
    (isCompact_range inertiaCyclotomicChar_cont).isClosed
  have hmem : (1 + (p : ℤ_[p])) ∈ closure
      (Set.range fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨σ, hσ⟩ := hon m isUnit_one_add_p_padicInt.unit
    refine ⟨_, ⟨σ, rfl⟩, ?_⟩
    have hk : (1 + (p : ℤ_[p])) - ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) ∈
        Ideal.span {(p : ℤ_[p]) ^ m} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hσ.symm
    have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 hk
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hm
    calc ‖(1 + (p : ℤ_[p])) - ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := hn
      _ = ((p : ℝ)⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hcl.closure_eq] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, hσ⟩

theorem one_add_p_pow_ne_one (k : ℕ) (hk : 0 < k) : (1 + (p : ℤ_[p])) ^ k ≠ 1 := by
  intro h
  have h' : (((1 + p) ^ k : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by push_cast; exact h
  have h2 := Nat.cast_injective h'
  have hp := (Fact.out : p.Prime).pos
  have : 1 < (1 + p) ^ k := Nat.one_lt_pow hk.ne' (by omega)
  omega

theorem one_add_p_pow_injective {a b : ℕ} (h : (1 + (p : ℤ_[p])) ^ a = (1 + (p : ℤ_[p])) ^ b) : a = b := by
  have h' : (((1 + p) ^ a : ℕ) : ℤ_[p]) = (((1 + p) ^ b : ℕ) : ℤ_[p]) := by push_cast; exact h
  have hp := (Fact.out : p.Prime).two_le
  exact Nat.pow_right_injective (by omega) (Nat.cast_injective h')

theorem exists_cyclotomicCharRestrict_eq_one_add_p_pow (H0 : Subgroup (padicInertiaSubgroup p)) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) :
    ∃ (d : ℕ) (τ : H0), 0 < d ∧ (((cyclotomicCharRestrict p H0 τ : ℤ_[p]ˣ) : ℤ_[p])) = (1 + (p : ℤ_[p])) ^ d := by
  obtain ⟨σ, hσ⟩ := exists_cyclotomic_eq_one_add_p (p := p)
  have : Finite (padicInertiaSubgroup p ⧸ H0) := Subgroup.quotient_finite_of_isOpen H0 hH0
  have hd : H0.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hmem : σ ^ (H0.index).factorial ∈ H0 :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hd σ (fun m hm hle => Nat.dvd_factorial hm hle)
  refine ⟨(H0.index).factorial, ⟨_, hmem⟩, Nat.factorial_pos _, ?_⟩
  simp only [cyclotomicCharRestrict, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, map_pow,
    Units.val_pow_eq_pow_val, hσ]

theorem cyclotomic_infinite_image_finiteIndex : cyclotomicInfiniteImage p := by
  intro H0 hH0
  obtain ⟨d, τ, hd, hτ⟩ := exists_cyclotomicCharRestrict_eq_one_add_p_pow H0 hH0
  have hp := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · intro K hK
    have he : K.index ≠ 0 := hK.index_ne_zero
    have hmem : ∀ j : ℕ, τ ^ ((K.index).factorial * (j + 1)) ∈ K := fun j =>
      Subgroup.pow_mem_of_index_ne_zero_of_dvd he τ
        (fun m hm hle => (Nat.dvd_factorial hm hle).mul_right _)
    have hval : ∀ j : ℕ, (((cyclotomicCharRestrict p H0 (τ ^ ((K.index).factorial * (j + 1))) : ℤ_[p]ˣ) : ℤ_[p]))
        = (1 + (p : ℤ_[p])) ^ (d * ((K.index).factorial * (j + 1))) := by
      intro j
      rw [map_pow, Units.val_pow_eq_pow_val, hτ, ← pow_mul]
    refine Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ => cyclotomicCharRestrict p H0 (τ ^ ((K.index).factorial * (j + 1)))) ?_
      (fun j => ⟨_, hmem j, rfl⟩)
    intro a b hab
    have h1 := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) hab
    simp only at h1
    rw [hval, hval] at h1
    have h2 := one_add_p_pow_injective h1
    have hf := Nat.factorial_pos K.index
    have h3 : (K.index).factorial * (a + 1) = (K.index).factorial * (b + 1) :=
      Nat.eq_of_mul_eq_mul_left hd h2
    have h4 := Nat.eq_of_mul_eq_mul_left hf h3
    omega
  · refine ⟨⟨τ, ?_, ?_⟩, fun _ _ => Subgroup.mem_top _, ⟨1, one_pos, fun s => ⟨s, Subgroup.mem_top _, by simp⟩⟩⟩
    · rw [hτ]
      have h := sub_dvd_pow_sub_pow (1 + (p : ℤ_[p])) 1 d
      rw [add_sub_cancel_left, one_pow] at h
      have := (PadicInt.norm_lt_one_iff_dvd _).2 h
      rw [show ((((1 + (p : ℤ_[p])) ^ d : ℤ_[p]) : ℚ_[p]) - 1) = (((1 + (p : ℤ_[p])) ^ d - 1 : ℤ_[p]) : ℚ_[p]) by
        push_cast; ring]
      rwa [PadicInt.padic_norm_e_of_padicInt]
    · intro n hn h
      have h1 := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) h
      simp only [Units.val_pow_eq_pow_val, hτ, Units.val_one, ← pow_mul] at h1
      exact one_add_p_pow_ne_one (d * n) (Nat.mul_pos hd hn) h1

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
