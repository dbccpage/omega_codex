import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.CountableOrbitPairing

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

open Abc.ThetaFunction Bridge

theorem exists_integerMatrix_of_preserves_lattice {U : RatVector (Fin g) →ₗ[ℚ] RatVector (Fin g)}
    (h : ∀ l ∈ integralLattice _, U l ∈ integralLattice _) :
    ∃ M : Mat ℤ (g + g), ∀ (m : Fin (g + g) → ℤ) (N : ℕ),
      toRealVector (U (sp fun a => (m a : ℚ) / N)) = sp (rr N (M *ᵥ m)) := by
  obtain ⟨V, hV, -⟩ := exists_real_extension_rationalPart U
  obtain ⟨M, hM⟩ := exists_matrix (U := V) fun l hl => by
    obtain ⟨x, rfl⟩ := splitVector_surjective l
    choose m hm using split_mem_realLattice_iff.1 hl
    have e : sp x = toRealVector (sp fun a => (m a : ℚ)) := by
      ext i <;> simp [sp, toRealVector, hm]
    rw [e, hV, Abc.ComplexTorus.ratCast_mem_realLattice_iff]
    exact h _ (Abc.ComplexTorus.ratCast_mem_realLattice_iff.1 (e ▸ hl))
  refine ⟨M, fun m N => ?_⟩
  rw [← hV]
  refine Eq.trans (congrArg V ?_) (hM m N)
  ext i <;> simp [sp, toRealVector]

theorem exists_conjugate_siegelPoint_signedSection {Ω : Mat ℂ g} (h : Sieg Ω) (σ : ℂ ≃+* ℂ) : ∃ Ω' F, Sieg Ω' ∧ SignSec Ω' F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N (thetaConstantWithChar Ω) F U χ := by
  obtain ⟨Ω', F, s, hF, k⟩ := Conjugate.exists_section_conjugate_theta (Ω := Ω) h σ
  refine ⟨Ω', pairFunctionOnSingleVector F, s, ⟨isSection_pairFunctionOnSingleVector_iff.2 hF.1, fun l => ?_⟩, fun N hN => ?_⟩
  · have e : sp (zr l) = toRealVector (sp fun a => (l a : ℚ)) := by
      ext i <;> simp [sp, toRealVector, zr]
    obtain ⟨ε, e1, e2⟩ := hF.2 (sp fun a => (l a : ℚ))
      (Abc.ComplexTorus.ratCast_mem_realLattice_iff.1 (e ▸ split_mem_realLattice_iff.2 fun a => ⟨l a, rfl⟩))
    exact ⟨ε, e1, by rw [translate_pairFunctionOnSingleVector, e, e2]; rfl⟩
  · obtain ⟨U, hU, k⟩ := k N hN
    obtain ⟨M, hM⟩ := exists_integerMatrix_of_preserves_lattice hU
    have e : ∀ m : Fin (g + g) → ℤ, toRealVector (sp fun a => (m a : ℚ) / N) = sp (rr N m) :=
      fun m => by ext i <;> simp [sp, toRealVector, rr]
    have N0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have mem : ∀ m : Fin (g + g) → ℤ, N • (sp fun a => (m a : ℚ) / N) ∈ integralLattice (Fin g) :=
      fun m => by
        have : toRealVector (N • (sp fun a => (m a : ℚ) / N)) = sp (zr m) := by
          ext i <;> simp [sp, toRealVector, zr, mul_div_cancel₀ _ N0]
        exact Abc.ComplexTorus.ratCast_mem_realLattice_iff.1 (this ▸ split_mem_realLattice_iff.2 fun a => ⟨m a, rfl⟩)
    have ee_eq : ∀ a b : RatVector (Fin g), expPiI (ratSymplectic a b : ℚ) =
        ee (realSymplectic (toRealVector a) (toRealVector b) / 2) := fun a b => by
      rw [symplectic_realVector, ee, expPiI]
      congr 1
      push_cast
      ring
    refine ⟨M, conj_of_pairing hN (fun m => ?_) fun m m' => ?_⟩
    · have := (k _ (mem m)).1
      rw [e, hM] at this
      rw [theta_eq_realTheta_split h]
      exact this
    · have := (k _ (mem m)).2 _ (mem m')
      rw [ee_eq, ee_eq, e, e, hM, hM] at this
      rw [symplecticForm_eq_realSymplectic_splitVector, symplecticForm_eq_realSymplectic_splitVector]
      exact this

theorem exists_eq_sum_translate_theta_of_periodic {Ω : Mat ℂ g} (h : Sieg Ω) {m : ℕ} (hm : Even m) (h0 : m ≠ 0) {F}
    (hF : IsSec Ω F) (hp : ∀ l, tr (zr (m • l)) F = F) :
    ∃ c : (Fin (g + g) → Fin m) → ℂ,
      ∀ x, F x = ∑ b, c b * tr (rr m fun i => ((b i : ℕ) : ℤ)) (thetaConstantWithChar Ω) x := by
  obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
  obtain ⟨c, hc⟩ := IsPeriodMatrix.exists_eq_sum_levelTranslate (Ω := Ω) h hm h0 (isSection_pairFunctionOnSingleVector_iff.1 hF)
    fun l => by
      obtain ⟨l, rfl⟩ := splitVector_surjective l
      have := hp l
      rw [translate_pairFunctionOnSingleVector] at this
      have e : sp (zr (m • l)) = (m : ℝ) • latticeVector (sp l) := by
        ext i <;> simp [sp, zr, latticeVector]
      exact e ▸ pairFunctionOnSingleVector_injective this
  have bij : Function.Bijective (sp : (Fin (g + g) → Fin m) → LevelIndex (Fin g) m) :=
    ⟨fun a b e => funext fun i => by
      induction i using Fin.addCases with
      | left i => exact congrFun (congrArg Prod.fst e) i
      | right i => exact congrFun (congrArg Prod.snd e) i, splitVector_surjective⟩
  refine ⟨fun b => c (sp b), fun x => ?_⟩
  have := congrFun hc (sp x)
  rw [Finset.sum_apply, ← bij.sum_comp] at this
  refine this.trans (Finset.sum_congr rfl fun b _ => ?_)
  have e : sp (rr m fun i => ((b i : ℕ) : ℤ)) = realCharacteristic (m := m) (sp b) := by
    ext i <;> simp [sp, rr, realCharacteristic]
  rw [theta_eq_pairFunctionOnSingleVector_realTheta h, translate_pairFunctionOnSingleVector, e]
  rfl

theorem hasDerivAt_section_ray_zero {Ω : Mat ℂ g} {F : (Fin (g + g) → ℝ) → ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ x, F x = exp (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix Ω *ᵥ rc x)) * f (NormalizedPeriodMatrix Ω *ᵥ rc x)) (x) :
    HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℂ f 0 (NormalizedPeriodMatrix Ω *ᵥ rc x)) 0 := by
  set z := NormalizedPeriodMatrix Ω *ᵥ rc x
  set q := Real.pi * I * (rc (fs x) ⬝ᵥ z)
  have e : (fun t : ℝ => F (t • x)) = fun t : ℝ => exp ((t : ℂ) * t * q) * f ((t : ℂ) • z) := by
    funext t
    have e1 : rc (t • x) = (t : ℂ) • rc x := by ext; simp [rc]
    have e2 : rc (fs (t • x)) = (t : ℂ) • rc (fs x) := by ext; simp [rc, fs]
    rw [h, e1, e2, mulVec_smul, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [q, z, smul_eq_mul]
    ring
  have d1 : HasDerivAt (fun s : ℂ => exp (s * s * q)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul (hasDerivAt_id 0)).mul_const q).cexp
  have d2 : HasDerivAt (fun s : ℂ => f (s • z)) (fderiv ℂ f 0 z) 0 := by
    have := (hf ((0 : ℂ) • z)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).smul_const z)
    simpa [Function.comp_def] using this
  have d3 : HasDerivAt (fun s : ℂ => exp (s * s * q) * f (s • z)) (fderiv ℂ f 0 z) ((0 : ℝ) : ℂ) := by
    simpa using d1.fun_mul d2
  rw [e]
  exact d3.comp_ofReal

theorem exists_injective_deriv_thetaCoordinate_zero {Ω : Mat ℂ g} (h : Sieg Ω) : ∃ L : CharacteristicVector₂ (g + g) → (Fin g → ℂ) →L[ℂ] ℂ,
    (∀ v, (∀ β, L β v = 0) → v = 0) ∧
      ∀ β x, HasDerivAt (fun t : ℝ => X0 Ω β (t • x)) (L β (NormalizedPeriodMatrix Ω *ᵥ rc x)) 0 := by
  refine ⟨fun β => fderiv ℂ (Bridge.th Ω (sp β)) 0, fun v hv => theta_map_immersion (Ω := Ω) h (z := 0) (c := 0)
    fun β => ?_, fun β x => hasDerivAt_section_ray_zero (fun z => (function_is_analytic (Ω := Ω) h _ z trivial).differentiableAt)
      (fun x => ?_) x⟩
  · obtain ⟨β, rfl⟩ := splitVector_surjective β
    rw [zero_mul]
    exact hv β
  · rw [X0, translate_characteristic_theta_apply h, T_eq (Ω := Ω) h, periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint]
    rfl

theorem commute_complexStructure_of_pullback_section {k A : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) (D : ℝ)
    (h : ∀ β, ∃ G, IsSec (per (cx k)) G ∧ ∀ x, X0 (per (cx k)) β (A *ᵥ x) = G (D • x)) :
    A * FrameComplexStructure₅ k = FrameComplexStructure₅ k * A := by
  have s : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  obtain ⟨L, L0, hL⟩ := exists_injective_deriv_thetaCoordinate_zero s
  have J : ∀ x, NormalizedPeriodMatrix (per (cx k)) *ᵥ rc (FrameComplexStructure₅ k *ᵥ x) = I • NormalizedPeriodMatrix (per (cx k)) *ᵥ rc x := fun x => by
    rw [ofReal_mulVec_eq_complexify_mulVec, mulVec_mulVec, periodMatrix_mul_complexStructure hk, smul_mulVec]
  refine Matrix.ext_iff_mulVec.2 fun x => s.mulVec_bijective.1 ?_
  refine sub_eq_zero.1 (L0 _ fun β => ?_)
  obtain ⟨G, ⟨f, hf, e⟩, hG⟩ := h β
  have key : ∀ x, L β (NormalizedPeriodMatrix (per (cx k)) *ᵥ rc (A *ᵥ x)) =
      fderiv ℂ f 0 (NormalizedPeriodMatrix (per (cx k)) *ᵥ rc (D • x)) := fun x => by
    refine (hL β _).unique ?_
    convert hasDerivAt_section_ray_zero hf e (D • x) using 2 with t
    rw [← mulVec_smul, hG, smul_comm]
  simp only [← mulVec_mulVec]
  rw [map_sub, J, map_smul, key, key, ← mulVec_smul, J, map_smul, sub_self]

end MumfordTateTateForms
