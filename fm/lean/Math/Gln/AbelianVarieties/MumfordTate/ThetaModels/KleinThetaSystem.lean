import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Abc.ThetaFunction Abc.ComplexTorus
open Matrix Complex

namespace MumfordTateTateForms.Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem klein_of_law (h : IsPeriodMatrix Ω) {c : ℂ} (c0 : c ≠ 0) (F₀ : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F₀] {Rel : (ℂ ≃+* ℂ) → ℕ → Mat ℤ (g + g) → Prop}
    (lw : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F₀, σ z = z) → ∀ N : ℕ, N ≠ 0 → ∃ U, Rel σ N U ∧
      (∀ m β, σ (T Ω β (sp (rr N m)) / c) = T Ω β (sp (rr N (U *ᵥ m))) / c) ∧
      ∀ m m', σ (exp (2 * Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) (rq N m) (zc m')))
        = exp (2 * Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) (rq N (U *ᵥ m)) (zc (U *ᵥ m')))) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (Θ : Klein F (g + g) g (ThetaIndexType g) Rel),
      F₀ ≤ F ∧ (Θ.θ = fun β z => th Ω β z / c) ∧ Θ.P = PP Ω ∧ Θ.η = et g ∧ Θ.E = IntegralFormMatrix g ∧
        th Ω Θ.o 0 ≠ 0 := by
  classical
  obtain ⟨o, ho⟩ := th_nz h 0
  choose p q κ k1 k2 k3 k4 using exists_riemann_theta_relation h
  choose ν ι n1 n2 using exists_theta_pow_four_eq_sum_thetaNull_mul h
  choose ng u u1 _ u2 using even h
  obtain ⟨F, nf, f1, f2⟩ : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), F₀ ≤ F ∧
      ∀ x ∈ ∅ ∪ Set.range (fun x : _ × _ × _ => κ x.1 x.2.1 x.2.2) ∪
        Set.range (fun x : _ × _ => ν x.1 x.2) ∪ Set.range u, x ∈ F := by
    set s := ∅ ∪ Set.range (fun x : _ × _ × _ => κ x.1 x.2.1 x.2.2) ∪
        Set.range (fun x : _ × _ => ν x.1 x.2) ∪ Set.range u
    have hs : s.Finite := ((Set.finite_empty.union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
    have := hs.to_subtype
    have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ s) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => (mem_complexAlgebraicNumbers_iff.1 (by
        rcases hx with ((hx | ⟨z, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩
        exacts [hx.elim, k1 _ _ _, n1 _ _, u1 _])).isIntegral
    exact ⟨F₀ ⊔ IntermediateField.adjoin ℚ s, ⟨⟩, le_sup_left,
      fun x hx => le_sup_right (b := IntermediateField.adjoin ℚ s)
        (IntermediateField.subset_adjoin _ _ hx)⟩
  have lw' := fun (σ : ℂ ≃+* ℂ) (hσ : ∀ z ∈ F, σ z = z) => lw σ fun z hz => hσ _ (f1 hz)
  have z0 : ∀ β, th Ω β 0 / c ∈ F := fun β => fixed_mem_int F fun σ hσ => by
    obtain ⟨U, -, hU, -⟩ := lw' σ hσ 1 one_ne_zero
    have := hU 0 β
    have e0 : sp (rr 1 (0 : Fin (g + g) → ℤ)) = 0 := by ext <;> simp [sp, rr]
    rwa [mulVec_zero, e0, T_zero h] at this
  refine ⟨F, nf, {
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
    law := fun σ hσ N N0 => ?_ }, f1, rfl, rfl, rfl, rfl, ho⟩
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
  · obtain ⟨U, a1, a2, a3⟩ := lw' σ hσ N N0
    refine ⟨U, a1, fun m β => ?_, a3⟩
    rw [rq_eq, rq_eq, y_eq h, y_eq h]
    exact a2 m β

theorem translate_theta_eq_levelTranslate_realTheta (h : Sieg Ω) (b x) :
    tr b (thetaConstantWithChar Ω) x = levelTranslate 1 (sp b) (realTheta Ω) (sp x) := by
  rw [tr, theta_eq_realTheta_split h, levelTranslate, realSymplecticForm_eq_dotProduct_sub]
  congr 1
  rw [ee, expPiI]
  congr 1
  simp only [realSymplectic, sp]
  unfold fs sn
  push_cast
  ring

def iv (β : ThetaIndexType g) : Fin (g + g) → ℤ :=
  Fin.append (fun i => ((β.1 i : ℕ) : ℤ)) fun i => ((β.2 i : ℕ) : ℤ)

theorem translate_characteristic_add_lattice_theta (h : Sieg Ω) (β : ThetaIndexType g) (l : Fin (g + g) → ℤ) {N : ℕ} (hN : N ≠ 0) (x) :
    tr (rr (4 * N) ((N : ℤ) • (iv β + (32 : ℤ) • l))) (thetaConstantWithChar Ω) x = T Ω β (sp x) := by
  rw [translate_theta_eq_levelTranslate_realTheta h, ← T_shift h β (sp l)]
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  congr 1
  ext i <;> simp [sp, rr, iv, realCharacteristic, latticeVector, -Fin.natAdd_eq_addNat] <;> field_simp <;> ring

theorem conj_T (h : Sieg Ω) {c : ℂ} {σ : ℂ ≃+* ℂ} {N : ℕ} (hN : N ≠ 0) {U : Mat ℤ (g + g)} {χ : ℤ}
    (k : Conj σ (4 * N) (c • thetaConstantWithChar Ω) (c • thetaConstantWithChar Ω) U χ) (hU : ∀ i j, (32 : ℤ) ∣ (U - 1) i j) (m β) :
    σ (c * T Ω β (sp (rr N m))) = c * T Ω β (sp (rr N (U *ᵥ m))) := by
  have N4 : 4 * N ≠ 0 := by omega
  choose V hV using hU
  have e1 : U = 1 + (32 : ℤ) • (of V : Mat ℤ (g + g)) := by
    ext i j
    have := hV i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    linarith
  have e2 : U *ᵥ ((N : ℤ) • (iv β + (32 : ℤ) • 0)) = (N : ℤ) • (iv β + (32 : ℤ) • (of V *ᵥ iv β)) := by
    rw [mulVec_smul, smul_zero, add_zero]
    conv_lhs => rw [e1, add_mulVec, one_mulVec, smul_mulVec]
  have := ((k.tr N4 ((N : ℤ) • (iv β + (32 : ℤ) • 0))).of_dvd N4 (Dvd.intro_left 4 rfl)).1 m
  have sm : ∀ b x, tr b (c • thetaConstantWithChar Ω) x = c * tr b (thetaConstantWithChar Ω) x := fun b x => by
    simp only [tr, Pi.smul_apply, smul_eq_mul]; ring
  rwa [e2, sm, sm, translate_characteristic_add_lattice_theta h _ _ hN, translate_characteristic_add_lattice_theta h _ _ hN] at this

theorem conj_pair {σ : ℂ ≃+* ℂ} {N : ℕ} (hN : N ≠ 0) {F F'} {U : Mat ℤ (g + g)} {χ : ℤ}
    (k : Conj σ N F F' U χ) (m m') : σ (exp (2 * Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) (rq N m) (zc m')))
      = exp (2 * Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) (rq N (U *ᵥ m)) (zc (U *ᵥ m'))) := by
  have k1 : Conj σ N (fun _ => 1) (fun _ => 1) U χ := ⟨fun _ => map_one σ, k.2⟩
  have := (k1.tr hN m).1 ((2 * N : ℤ) • m')
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : ∀ m m' : Fin (g + g) → ℤ, tr (rr N m) (fun _ => 1) (rr N ((2 * N : ℤ) • m'))
      = exp (2 * Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) (rq N m) (zc m')) := fun m m' => by
    have : rr N ((2 * N : ℤ) • m') = (2 : ℝ) • zr m' := by
      ext i; simp [rr, zr]; field_simp
    rw [tr, mul_one, ee, rq_eq, intVecToComplex_eq_realVecToComplex, standardForm_ofReal_eq_realSymplectic, this, RealAlternatingForm, mulVec_smul, dotProduct_smul, ← RealAlternatingForm, realSymplecticForm_eq_dotProduct_sub,
      smul_eq_mul, mul_div_cancel_left₀ _ two_ne_zero]
    rfl
  rwa [mulVec_smul, e, e] at this

theorem klein_of_conj (h : Sieg Ω) {c : ℂ} (c0 : c ≠ 0) (F₀ : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F₀] {Rel : (ℂ ≃+* ℂ) → ℕ → Mat ℤ (g + g) → Prop}
    (lw : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F₀, σ z = z) → ∀ N : ℕ, N ≠ 0 → ∃ U χ,
      Conj σ (4 * N) (c • thetaConstantWithChar Ω) (c • thetaConstantWithChar Ω) U χ ∧ (∀ i j, (32 : ℤ) ∣ (U - 1) i j) ∧ Rel σ N U) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (Θ : Klein F (g + g) g (ThetaIndexType g) Rel),
      F₀ ≤ F ∧ (Θ.θ = fun β z => th Ω β z / c⁻¹) ∧ Θ.P = PP Ω ∧ Θ.η = et g ∧ Θ.E = IntegralFormMatrix g ∧
        th Ω Θ.o 0 ≠ 0 := by
  refine klein_of_law h (inv_ne_zero c0) F₀ fun σ hσ N hN => ?_
  obtain ⟨U, χ, k, hU, r⟩ := lw σ hσ N hN
  refine ⟨U, r, fun m β => ?_, conj_pair hN (k.of_dvd (by omega) (Dvd.intro_left 4 rfl))⟩
  rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm _ c, mul_comm _ c]
  exact conj_T h hN k hU m β

end MumfordTateTateForms.Bridge

namespace MumfordTateTateForms
open Bridge
variable {g : ℕ}

theorem Pt.sieg (P : Pt g) : Sieg (per (cx P.k)) := InU.sieg ⟨P.k, P.sp, Sim.refl _⟩

theorem Pt.klein (P : Pt g) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
    (Θ : Klein F (g + g) g (ThetaIndexType g) fun σ N U => ∀ γ : ℂ ≃ₐ[P.K] ℂ, γ.toRingEquiv = σ →
      U.map (Int.cast : ℤ → ZMod N) = P.X.r N γ),
    P.K ≤ F ∧ (Θ.θ = fun β z => Bridge.th (per (cx P.k)) β z / P.c⁻¹) ∧
      Θ.P = PP (per (cx P.k)) ∧
      Θ.η = et g ∧ Θ.E = IntegralFormMatrix g ∧ Bridge.th (per (cx P.k)) Θ.o 0 ≠ 0 := by
  have := P.fin
  refine klein_of_conj P.sieg P.c_ne P.K fun σ hσ N hN => ?_
  let γ : ℂ ≃ₐ[P.K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun z => hσ z z.2
  obtain ⟨U, χ, k, hU, r, -⟩ := P.law γ (4 * N) (by omega)
  refine ⟨U, χ, k, hU, fun γ' e => ?_⟩
  obtain rfl : γ' = γ := AlgEquiv.ext fun z => congrArg (fun f : ℂ ≃+* ℂ => f z) e
  rw [← P.X.rep_castHom_compatible (Dvd.intro_left 4 rfl) (by omega), ← r]
  ext i j
  simp

end MumfordTateTateForms
