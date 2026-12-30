import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem ev_hom {ι : Type} [Fintype ι] (ψ : (ι → ℝ) →+* ℝ) : ∃ j, ∀ x, ψ x = x j := by
  have h1 : ∑ j, ψ (Pi.single j 1) = 1 := by
    rw [← map_sum]
    have : ∑ j, Pi.single (M := fun _ : ι => ℝ) j 1 = 1 := Finset.univ_sum_single (1 : ι → ℝ)
    rw [this, map_one]
  obtain ⟨j, hj⟩ : ∃ j, ψ (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at h1
  have hid : ψ (Pi.single j 1) * ψ (Pi.single j 1) = ψ (Pi.single j 1) := by
    rw [← map_mul, ← Pi.single_mul, one_mul]
  have he : ψ (Pi.single j 1) = 1 := by
    have := mul_right_cancel₀ hj (hid.trans (one_mul _).symm)
    exact this
  let ρ : ℝ →+* ℝ :=
    { toFun := fun t => ψ (Pi.single j t)
      map_one' := he
      map_mul' := fun a b => by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by rw [← map_add, ← Pi.single_add] }
  have hρ : ρ = RingHom.id ℝ := Subsingleton.elim _ _
  refine ⟨j, fun x => ?_⟩
  have h2 : x * Pi.single j 1 = Pi.single j (x j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  calc ψ x = ψ x * ψ (Pi.single j 1) := by rw [he, mul_one]
    _ = ρ (x j) := by rw [← map_mul, h2]; rfl
    _ = x j := by rw [hρ]; rfl

theorem rA_complex (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by
  simp [rA, dd, Complex.finrank_real_complex]; norm_num
theorem rB_complex (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by
  simp [rB, dd, Complex.finrank_real_complex]; norm_num

theorem ms {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → ℝ) (x : κ → CharacterEntry)
    (h : ∑ τ, (({I * (s τ : ℂ)} : Multiset ℂ) + {I * (s τ : ℂ)}) = ∑ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)})) :
    (∀ w, (x w).1 = 0) ∧ ∑ τ, ({I * (s τ : ℂ)} : Multiset ℂ) = ∑ w, {(x w).2} := by
  have key : ∀ c, c ∈ ∑ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)}) → c.re = 0 := by
    intro c hc
    rw [← h, Multiset.mem_sum] at hc
    obtain ⟨τ, -, hτ⟩ := hc
    have : c = I * (s τ : ℂ) := by simpa using hτ
    rw [this]; simp
  have h0 : ∀ w, (x w).1 = 0 := by
    intro w
    have ha := key (rA ℂ (x w)) (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩)
    have hb := key (rB ℂ (x w)) (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩)
    rw [rA_complex] at ha
    rw [rB_complex] at hb
    have h3 : (((x w).1 : ℂ) / 2).re = ((x w).1 : ℝ) / 2 := by
      rw [show ((x w).1 : ℂ) / 2 = (((x w).1 : ℝ) / 2 : ℝ) by push_cast; rfl, ofReal_re]
    rw [add_re, h3] at ha
    rw [sub_re, h3] at hb
    have : ((x w).1 : ℝ) = 0 := by linarith
    exact_mod_cast this
  refine ⟨h0, ?_⟩
  have h4 : ∀ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)}) = {(x w).2} + {(x w).2} := by
    intro w; rw [rA_complex, rB_complex, h0 w]; simp
  simp_rw [h4] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  ext c
  have := congrArg (Multiset.count c) h
  rw [Multiset.count_add, Multiset.count_add] at this
  omega

theorem bij {ι κ : Type} [Fintype ι] [Fintype κ] (t : ι → ℝ) (ht : Function.Injective t) (z : κ → ℂ)
    (h : ∑ τ, ({I * (t τ : ℂ)} : Multiset ℂ) = ∑ w, {z w}) : ∃ π : ι ≃ κ, ∀ w, z w = I * (t (π.symm w) : ℂ) := by
  have h1 : ∀ w, ∃ τ, z w = I * (t τ : ℂ) := by
    intro w
    have : z w ∈ ∑ w, ({z w} : Multiset ℂ) := Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩
    rw [← h, Multiset.mem_sum] at this
    obtain ⟨τ, -, hτ⟩ := this
    exact ⟨τ, by simpa using hτ⟩
  choose ρ hρ using h1
  have hs : Function.Surjective ρ := by
    intro τ
    have : I * (t τ : ℂ) ∈ ∑ τ, ({I * (t τ : ℂ)} : Multiset ℂ) := Multiset.mem_sum.2 ⟨τ, Finset.mem_univ _, by simp⟩
    rw [h, Multiset.mem_sum] at this
    obtain ⟨w, -, hw⟩ := this
    refine ⟨w, ?_⟩
    have h2 : I * (t τ : ℂ) = I * (t (ρ w) : ℂ) := by rw [← hρ]; simpa using hw
    have h3 := mul_left_cancel₀ I_ne_zero h2
    exact (ht (by exact_mod_cast h3)).symm
  have hc : Fintype.card κ = Fintype.card ι := by
    have := congrArg Multiset.card h
    simp at this
    exact this.symm
  have hb : Function.Bijective ρ := (Fintype.bijective_iff_surjective_and_card ρ).2 ⟨hs, hc⟩
  exact ⟨(Equiv.ofBijective ρ hb).symm, fun w => by simpa using hρ w⟩

theorem nthRoots_one_eq_singleton₂ (a : ℂ) : Polynomial.nthRoots 1 a = {a} := by
  simp [Polynomial.nthRoots]

theorem nthRoots_two_sq (a : ℂ) : Polynomial.nthRoots 2 (a ^ 2) = {a} + {-1 * a} := by
  have h1 : Polynomial.nthRoots 2 (1 : ℂ) = {1} + {-1} := by
    have : (Polynomial.X ^ 2 - Polynomial.C (1 : ℂ)) = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
      simp only [map_neg, map_one]; ring
    rw [Polynomial.nthRoots, this, Polynomial.roots_mul, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have := GeneralLinearForms.Proofs₂.ParameterBaseChange.nth_mul 2 a 1
  rw [mul_one] at this
  rw [this, h1]; simp

theorem ind_q {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (κ e : Pl F → ℂ) (T : Finset (Pl F))
    (hQ : QuadLaw K e T) (v : Pl F) (hv : v ∉ T) : WhittakerExponentBound.ind K (fun w => ({characterBaseChange K κ w} : Multiset ℂ)) v = {κ v} + {e v * κ v} := by
  rcases hQ v hv with ⟨h1, w, w', hne, hf, hi, hi'⟩ | ⟨h1, w, hf, hi⟩
  · rw [GeneralLinearForms.Proofs₂.ParameterBaseChange.ind_eq _ v {w, w'} (fun x => by rw [hf x]; simp), Finset.sum_pair hne]
    have hw : w.under (𝓞 F) = v := (hf w).2 (Or.inl rfl)
    have hw' : w'.under (𝓞 F) = v := (hf w').2 (Or.inr rfl)
    simp [characterBaseChange, hi, hi', hw, hw', nthRoots_one_eq_singleton₂, h1]
  · rw [GeneralLinearForms.Proofs₂.ParameterBaseChange.ind_eq _ v {w} (fun x => by rw [hf x]; simp), Finset.sum_singleton]
    have hw : w.under (𝓞 F) = v := (hf w).2 rfl
    simp only [characterBaseChange, hi, hw, Multiset.singleton_bind, nthRoots_two_sq, h1]

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
