import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.OpenKernel
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterLocal
variable {k : Type} [Field k] [NumberField k] {ψ : AddChar (AdeleRing (𝓞 k) k) Circle}

theorem int_away {v : AdelicSymplecticBasics.Pl k} {m : ℕ} {a : k} (ha : a ∈ ((QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal v m).1 : FractionalIdeal (𝓞 k)⁰ k))
    (u : AdelicSymplecticBasics.Pl k) (hu : u ≠ v) : ‖AdelicSymplecticBasics.toV u a‖ ≤ 1 := by
  have hle : ¬ v.asIdeal ^ m ≤ u.asIdeal := fun h => hu <| HeightOneSpectrum.ext
    ((v.isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le h)).symm)
  obtain ⟨c, hc, hcu⟩ := SetLike.not_le_iff_exists.1 hle
  have n1 : ‖AdelicSymplecticBasics.toV u (c : k)‖ = 1 :=
    le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one c) (not_lt.1 fun h => hcu ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ c).1 h))
  have h4 : a * (c : k) ∈ (1 : FractionalIdeal (𝓞 k)⁰ k) := by
    have hI : ((v.asIdeal ^ m : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)
    have : a ∈ ((v.asIdeal ^ m : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)⁻¹ := by simpa [QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal] using ha
    exact (FractionalIdeal.mem_inv_iff hI).1 this _ (FractionalIdeal.mem_coeIdeal_of_mem _ hc)
  obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff _).1 h4
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) d
  rw [show (d : k) = a * (c : k) from hd, map_mul, norm_mul, n1, mul_one] at this
  exact this

theorem le_q {v : AdelicSymplecticBasics.Pl k} {a : k} (ha : a ∈ ((QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal v 1).1 : FractionalIdeal (𝓞 k)⁰ k)) :
    ‖AdelicSymplecticBasics.toV v a‖ ≤ SymplecticTransfer.qv v := by
  classical
  have hq := SymplecticTransfer.residueCard_pos₃ v
  have hqi : 0 < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 hq
  obtain ⟨t, h1, h3⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => AdelicSymplecticBasics.Fv k v) v (SymplecticTransfer.unif v).val)
    ((Set.finite_singleton v).subset fun w hw => by
      by_contra e
      exact hw (by
        show ‖Pi.single (M := fun v => AdelicSymplecticBasics.Fv k v) v (SymplecticTransfer.unif v).val w‖ ≤ 1
        rw [Pi.single_eq_of_ne (by simpa using e)]; simp)) {v} (ε := (SymplecticTransfer.qv v)⁻¹ / 2) (by positivity)
  have hv := h1 v (Finset.mem_singleton_self v)
  rw [Pi.single_eq_same] at hv
  have hu : ∀ u, u ≠ v → ‖AdelicSymplecticBasics.toV u t‖ ≤ 1 := fun u hu => by
    have := h3 u (by simpa using hu)
    rwa [Pi.single_eq_of_ne hu, zero_sub, norm_neg] at this
  have hlt : ‖(SymplecticTransfer.unif v).val - AdelicSymplecticBasics.toV v t‖ < (SymplecticTransfer.qv v)⁻¹ := lt_of_le_of_lt hv (by linarith)
  have tle : ‖AdelicSymplecticBasics.toV v t‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
    have := SymplecticTransfer.norm_sub_le_of_le_local (SymplecticTransfer.norm_unif v).le hlt.le
    rwa [sub_sub_cancel] at this
  have tge : (SymplecticTransfer.qv v)⁻¹ ≤ ‖AdelicSymplecticBasics.toV v t‖ := by
    by_contra hc
    push Not at hc
    have := SymplecticTransfer.norm_add_lt_of_lt_local hc hlt
    rw [add_sub_cancel, SymplecticTransfer.norm_unif] at this
    exact lt_irrefl _ this
  have tint : ∀ u, ‖AdelicSymplecticBasics.toV u t‖ ≤ 1 := fun u => by
    by_cases h : u = v
    · subst h; exact tle.trans (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ u).le)
    · exact hu u h
  obtain ⟨T, hT⟩ := LocalHarmonicAnalysis.Red.int_of tint
  have Tmem : T ∈ v.asIdeal := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ T).1 (by
    rw [hT]; exact lt_of_le_of_lt tle (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)))
  have h4 : a * (T : k) ∈ (1 : FractionalIdeal (𝓞 k)⁰ k) := by
    have hI : ((v.asIdeal ^ 1 : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)
    have : a ∈ ((v.asIdeal ^ 1 : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)⁻¹ := by simpa [QuaternionJacquetLanglands.QuaternionWeakApproximation.InversePrimePowerIdeal] using ha
    exact (FractionalIdeal.mem_inv_iff hI).1 this _ (FractionalIdeal.mem_coeIdeal_of_mem _ (by simpa using Tmem))
  obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff _).1 h4
  have hd1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) d
  rw [show (d : k) = a * (T : k) from hd, map_mul, norm_mul, hT] at hd1
  have tpos : 0 < ‖AdelicSymplecticBasics.toV v t‖ := lt_of_lt_of_le hqi tge
  rw [← le_div_iff₀ tpos] at hd1
  refine hd1.trans ?_
  rw [div_le_iff₀ tpos]
  calc (1 : ℝ) = SymplecticTransfer.qv v * (SymplecticTransfer.qv v)⁻¹ := (mul_inv_cancel₀ hq.ne').symm
    _ ≤ SymplecticTransfer.qv v * ‖AdelicSymplecticBasics.toV v t‖ := mul_le_mul_of_nonneg_left tge hq.le

end ArtinGaloisProofs.AdditiveCharacterLocal
