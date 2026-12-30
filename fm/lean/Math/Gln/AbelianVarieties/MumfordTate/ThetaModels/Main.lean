import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaAlgebraicDependence
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TateRationalStatement
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.Rational

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix Complex

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgNumberField} {e : AlgNumbers →+* ℂ}
  {A : Variety K}

theorem exists_field (K : AlgNumberField) [NumberField K] (e : AlgNumbers →+* ℂ) {s : Set ℂ}
    (hs : s.Finite) (h : ∀ x ∈ s, x ∈ ComplexAlgebraicNumbers) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), (∀ z ∈ K, e z ∈ F) ∧ ∀ x ∈ s, x ∈ F := by
  have := hs.to_subtype
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ s) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (mem_complexAlgebraicNumbers_iff.1 (h x hx)).isIntegral
  have h2 : FiniteDimensional ℚ (K.map e.toRatAlgHom) :=
    (K.equivMap e.toRatAlgHom).toLinearEquiv.finiteDimensional
  exact ⟨K.map e.toRatAlgHom ⊔ IntermediateField.adjoin ℚ s, ⟨⟩,
    fun z hz => le_sup_left (a := K.map e.toRatAlgHom) ⟨z, hz, rfl⟩,
    fun x hx => le_sup_right (b := IntermediateField.adjoin ℚ s)
      (IntermediateField.subset_adjoin _ _ hx)⟩

theorem exists_klein [NumberField K] {j : RealVector (Fin g) →+ ComplexPoints A e}
    (t : IsUniformization A Ω j) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      Nonempty (Klein F (g + g) g (ThetaIndexType g) fun σ N U => ∃ h : ∀ z ∈ K, σ (e z) = e z,
        ∀ m : Fin (g + g) → ℤ, conjugation A h (j (sp fun a => (m a : ℝ) / N))
          = j (sp fun a => ((U *ᵥ m) a : ℝ) / N)) := by
  classical
  have h := t.sg
  obtain ⟨o, ho⟩ := th_nz h 0
  have c0 : T Ω o 0 ≠ 0 := T_zero h o ▸ ho
  obtain ⟨S, lw⟩ := law t c0
  generalize T Ω o 0 = c at c0 lw
  choose p q κ k1 k2 k3 k4 using exists_riemann_theta_relation h
  choose ν ι n1 n2 using exists_theta_pow_four_eq_sum_thetaNull_mul h
  choose ng u u1 _ u2 using even h
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨F, nf, f1, f2⟩ := exists_field K e (s := e '' S ∪
      Set.range (fun x : _ × _ × _ => κ x.1 x.2.1 x.2.2) ∪
      Set.range (fun x : _ × _ => ν x.1 x.2) ∪ Set.range u)
    ((((S.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)) (by
      rintro x (((⟨z, -, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩)
      exacts [mem_complexAlgebraicNumbers_iff.2 ((Algebra.IsAlgebraic.isAlgebraic z).algHom e.toRatAlgHom), k1 _ _ _,
        n1 _ _, u1 _])
  have lw' := fun (σ : ℂ ≃+* ℂ) (hσ : ∀ z ∈ F, σ z = z) => lw σ (fun z hz => hσ _ (f1 z hz))
    fun z hz => hσ _ (f2 _ (.inl (.inl (.inl ⟨z, hz, rfl⟩))))
  have z0 : ∀ β, th Ω β 0 / c ∈ F := fun β => fixed_mem_int F fun σ hσ => by
    obtain ⟨U, -, hU⟩ := lw' σ hσ 1 one_ne_zero
    have := (hU 0 (by simp)).2.1 β
    rwa [map_zero, T_zero h] at this
  refine ⟨F, nf, ⟨{
    o := o
    θ := fun β z => th Ω β z / c
    an := fun β => (function_is_analytic h β).div_const
    P := PP Ω
    η := et g
    onto := fun z => ?_
    E := IntegralFormMatrix g
    unit := isUnit_integralFormMatrix
    leg := fun x y => ?_
    per := fun β l => ?_
    riemannTheta₂ := fun a b => ⟨p a b, q a b, fun r s t u => ⟨κ a b (r, s, t, u),
      f2 _ (.inl (.inl (.inr ⟨(a, b, _), rfl⟩)))⟩, div_ne_zero (k2 a b) c0,
      div_ne_zero (k3 a b) c0, fun z w x => ?_⟩
    even := fun β => ⟨ng β, ⟨u β, f2 _ (.inr ⟨β, rfl⟩)⟩, fun z => by rw [u2, mul_div_assoc]⟩
    null := fun β => ⟨fun r => ⟨∑ b, if ι β b 0 = r then ν β b * (th Ω (ι β b 1) 0 / c *
      (th Ω (ι β b 2) 0 / c) * (th Ω (ι β b 3) 0 / c)) else 0, sum_mem fun b _ => by
        split_ifs
        exacts [mul_mem (f2 _ (.inl (.inr ⟨(β, b), rfl⟩)))
          (mul_mem (mul_mem (z0 _) (z0 _)) (z0 _)), zero_mem _]⟩, fun z => ?_⟩
    nz := fun z => (th_nz h z).imp fun _ k => div_ne_zero k c0
    ne := ⟨0, div_ne_zero ho c0⟩
    inj := fun x y d k => split_mem_realLattice_iff.1 (th_inj h (c := d) (x := sp x) (y := sp y) fun β => ?_)
    imm := fun z v d k => theta_map_immersion h (z := z) (c := d) fun β => ?_
    dep := fun t => ?_
    law := fun σ hσ N N0 => ?_ }⟩⟩
  · obtain ⟨x, rfl⟩ := onto h z
    exact ⟨(spL g).symm x, (periodMatrix_mulVec_ofReal_eq_periodPoint _).trans (congrArg _ ((spL g).apply_symm_apply x))⟩
  · rw [standardForm_eq_dotProduct_sub_dotProduct, et_mul, et_mul, periodMatrix_mulVec_eq_add, periodMatrix_mulVec_eq_add, dotProduct_comm (sp x).2]
    simp only [smul_dotProduct, dotProduct_add, smul_eq_mul]
    rw [dotProduct_mulVec_comm_of_isSymm h.1 (sp y).1]
    ring
  · refine ⟨expPiI ((2 * realSymplectic (realCharacteristic β) (latticeVector (sp l)) +
        (latticeVector (sp l)).1 ⬝ᵥ (latticeVector (sp l)).2 : ℝ) : ℂ), ?_, fun k => ?_,
        fun z => ?_⟩
    · rw [norm_expPiI, ofReal_im]; simp
    · choose m hm using k
      have : sp l = 8 • sp m := by ext i <;> simp [sp, hm]
      obtain ⟨w, hw⟩ := symp_char β (sp m)
      rw [this, lattice_smul, realSymplectic_smul_right,
        ← expPiI_two_mul_intCast (2 * w + 32 * ((sp m).1 ⬝ᵥ (sp m).2))]
      congr 1
      have e2 : (latticeVector (sp m)).1 ⬝ᵥ (latticeVector (sp m)).2 =
        (((sp m).1 ⬝ᵥ (sp m).2 : ℤ) : ℝ) := by simp [latticeVector, dotProduct]
      rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, e2, smul_eq_mul,
        smul_eq_mul, show 2 * (8 * realSymplectic (realCharacteristic β) (latticeVector (sp m))) =
          4 * (w : ℝ) by linarith]
      generalize (sp m).1 ⬝ᵥ (sp m).2 = r
      push_cast
      ring
    · have e1 : PP Ω *ᵥ zc l = periodPoint Ω (latticeVector (sp l)) := by
        rw [intVecToComplex_eq_realVecToComplex, periodMatrix_mulVec_ofReal_eq_periodPoint]; rfl
      have e2 : (sp (zc l)).1 = complexOfReal (latticeVector (sp l)).1 := by
        rw [intVecToComplex_eq_realVecToComplex]; rfl
      rw [e1, th_per h, et_mul, e2, mul_div_assoc]
      congr 2
      rw [expPiI]
      congr 1
      simp only [smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
  · calc _ = th Ω a (z + w) * th Ω b (z - w) * (th Ω (p a b) x * th Ω (q a b) x) / c ^ 4 := by
          field_simp
      _ = _ := by
          rw [k4]
          simp only [Finset.sum_div]
          iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
          field_simp
  · refine Eq.trans ?_ (fib (fun b => ι β b 0) _ fun r => th Ω r (z + z) / c).symm
    rw [div_pow, n2, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  · have := k β
    rw [periodMatrix_mulVec_ofReal_eq_periodPoint, periodMatrix_mulVec_ofReal_eq_periodPoint, ← mul_div_assoc] at this
    exact (div_left_inj' c0).1 this
  · have := k β
    simp only [div_eq_mul_inv] at this
    rw [fderiv_mul_const (function_is_analytic h β z trivial).differentiableAt, ← mul_assoc,
      ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] at this
    exact mul_right_cancel₀ (inv_ne_zero c0) this
  · obtain ⟨Q, q0, q1⟩ := th_dep h o t
    refine ⟨Q, q0, fun z hz => ?_⟩
    simp only [div_div_div_cancel_right₀ c0]
    exact q1 z fun k => hz (by rw [k, zero_div])
  · obtain ⟨U, a1, a2⟩ := lw' σ hσ N N0
    obtain ⟨M, hM⟩ := exists_matrix a1
    have mem : ∀ m : Fin (g + g) → ℤ, N • (sp fun a => (m a : ℝ) / N) ∈ realLattice g := fun m =>
      (split_mem_realLattice_iff (x := N • fun a => (m a : ℝ) / N)).2 fun a => ⟨m a, by
        have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N0
        simp only [Pi.smul_apply, nsmul_eq_mul]
        field_simp⟩
    refine ⟨M, ⟨_, fun m => hM m N ▸ (a2 _ (mem m)).1⟩, fun m β => ?_, fun m m' => ?_⟩
    · rw [rq_eq, rq_eq, y_eq h, y_eq h, ← hM]
      exact (a2 _ (mem m)).2.1 β
    · have := (a2 _ (mem m)).2.2 (sp fun a => (m' a : ℝ) / 1) (split_mem_realLattice_iff.2 fun a => ⟨m' a, by simp⟩)
      rw [hM, hM] at this
      simp only [div_one] at this
      have sq : ∀ x : ℂ, exp (2 * Real.pi * I * x) = expPiI x * expPiI x := fun x => by
        rw [expPiI, ← exp_add]; congr 1; ring
      rw [rq_eq, rq_eq, intVecToComplex_eq_realVecToComplex, intVecToComplex_eq_realVecToComplex, standardForm_ofReal_eq_realSymplectic, standardForm_ofReal_eq_realSymplectic, sq, sq, map_mul, this]

end MumfordTateTateForms.Bridge

namespace MumfordTateTateForms

open Bridge

theorem tateRational (core : CoreStatement) : TateRational := by
  intro K _ e A g hg
  subst hg
  obtain ⟨Ω, j, t⟩ := exists_isUniformization A e rfl
  obtain ⟨U₀, t₀, u₀, N, hu₀, N0, hj⟩ := t.exp
  refine ⟨⟨U₀, t₀, u₀, hu₀⟩, fun U s u hu => ?_⟩
  obtain ⟨k₁, d, d0, k₂⟩ := t.ker
  have H := holomorphic_of_isExp hu₀
  have mem := hu.mem
  rw [map_zero, ← map_zero u₀] at mem
  obtain ⟨M, hM⟩ : DifferentiableAt ℂ (fun z i => sectionValue (u₀ z).toSchemeHom U (s i)) 0 :=
    differentiableAt_pi.2 fun i => (H.hol U (s i) mem).2
  have fac := (isExp_lattice_conjugate_factor hu).2.2 _ u₀ M H hM
  obtain ⟨P, hP⟩ := t.sg.exists_continuousLinearEquiv_periodMap
  let L₀ := (M.toLinearMap.restrictScalars ℝ) ∘ₗ (N.mulVecLin.restrictScalars ℝ) ∘ₗ
    P.toLinearEquiv.toLinearMap ∘ₗ (spL _).toLinearMap
  have hL : ∀ x, u (L₀ x) = j (sp x) := fun x => by
    rw [hj, fac, ← hP]; rfl
  have h₁ : ∀ x, u (L₀ x) = 0 → ∀ a, ∃ m : ℤ, x a = m := fun x hx =>
    split_mem_realLattice_iff.1 (k₁ ((hL x).symm.trans hx))
  have inj : Function.Injective L₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    ext a
    by_contra n
    obtain ⟨m, hm⟩ := h₁ ((1 / (2 * x a)) • x) (by rw [map_smul, hx, smul_zero, map_zero]) a
    have n' : x a ≠ 0 := n
    have : (2 * m : ℤ) = 1 := by
      rw [Pi.smul_apply, smul_eq_mul] at hm
      field_simp at hm
      exact_mod_cast hm.symm
    omega
  let L := L₀.linearEquivOfInjective inj (by
    rw [← P.toLinearEquiv.finrank_eq, (spL _).finrank_eq])
  refine ⟨ker_basis u L h₁ d0 fun m => (hL _).trans ?_, fun b => ⟨fun l _ σ h =>
    existsUnique_tateMatrix u hu.surj b l _, fun k => ?_⟩⟩
  · convert k₂ _ (split_mem_realLattice_iff.2 fun a => ⟨m a, rfl⟩) using 2
    ext <;> simp [sp]
  · obtain ⟨F, nf, ⟨Θ⟩⟩ := exists_klein t
    simp only [← hL] at Θ
    exact tateForms_rational core u hu.surj b L h₁ _ Θ k

end MumfordTateTateForms
