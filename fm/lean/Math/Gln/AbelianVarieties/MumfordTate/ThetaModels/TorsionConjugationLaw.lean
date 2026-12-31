import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TateRationalUniform

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix CategoryTheory

namespace MumfordTateTateForms

open Bridge

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgNumberField} {e : AlgNumbers →+* ℂ}
  {A : Variety K}

theorem exists_finset_conjugation_fixes_torsion [NumberField K] {n : ℕ} (z : n ≠ 0) {y : ComplexPoints A e} (q : n • y = 0) :
    ∃ S : Finset AlgNumbers, ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z),
      (∀ z ∈ S, σ (e z) = e z) → conjugation A hσ y = y := by
  let io := ValuedPoint.mapRing A (i := algebraMap K AlgNumbers) e rfl
  obtain ⟨P, rfl⟩ : ∃ P, io P = y := exists_geometricPoint_of_torsion
      (torsionCount_of_multiplicationIsogeny multiplication_surjective_card_ker) rfl z q
  obtain ⟨S, hS⟩ := exists_finset_fixing_point P
  refine ⟨S, fun σ hσ k => ?_⟩
  obtain ⟨ν, hν⟩ := exists_absGalois_restrict e hσ
  have gl : conjugation A hσ (io P) = io (ν • P) := ValuedPoint.ext (by
    change specMorphism (σ : ℂ →+* ℂ) ≫ specMorphism e ≫ _ =
      specMorphism e ≫ specMorphism (ν.1 : AlgNumbers →+* AlgNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, specMap_comp_specMap, specMap_comp_specMap]
    congr 2
    exact RingHom.ext hν)
  rw [gl, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))]

theorem expTwoPiI_div_natCast_eq_zpow (M : ℕ) (z : ℤ) : ee (z / M) = ee (1 / M) ^ z := by
  rw [ee, ee, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem pairing_expPiI_realSymplectic_eq_rootOfUnity_zpow (N : ℕ) (m m' : Fin (g + g) → ℤ) :
    expPiI (realSymplectic (sp fun a => (m a : ℝ) / (N : ℝ) ^ 2) (sp fun a => (m' a : ℝ) / 1))
      = ee (1 / (2 * N ^ 2 : ℕ)) ^ (m ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m') := by
  rw [← expTwoPiI_div_natCast_eq_zpow, ← standardForm_ofReal_eq_realSymplectic, ee, expPiI]
  congr 1
  change _ * IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) _ _ = _
  simp only [IntMatrixBilinearForm, rc, dotProduct, mulVec, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem conjugation_torsionPoint_eq_mulVec [NumberField K] {j : RealVector (Fin g) →+ ComplexPoints A e}
    (t : IsUniformization A Ω j) : ThetaGaloisLaw Ω fun σ N U => ∃ h : ∀ z ∈ K, σ (e z) = e z,
      ∀ m : Fin (g + g) → ℤ, conjugation A h (j (sp fun a => (m a : ℝ) / N))
        = j (sp fun a => ((U *ᵥ m) a : ℝ) / N) := by
  classical
  have h := t.sg
  obtain ⟨k₁, d, d0, k₂⟩ := t.ker
  obtain ⟨β₀, h₀⟩ := th_nz h 0
  rw [← T_zero h] at h₀
  obtain ⟨S₀, lw⟩ := law t h₀
  have mem : ∀ (c r : ℕ) (x : ℝ) (m : Fin (g + g) → ℤ), x ≠ 0 → (c : ℝ) = r * x →
      c • (sp fun a => (m a : ℝ) / x) ∈ realLattice g := fun c r x m x0 hc =>
    (split_mem_realLattice_iff (x := c • fun a => (m a : ℝ) / x)).2 fun a => ⟨r * m a, by
      simp only [Pi.smul_apply, nsmul_eq_mul, hc]
      push_cast
      field_simp⟩
  choose S hS using fun i : Fin (g + g) => exists_finset_conjugation_fixes_torsion (A := A) (e := e) (n := d * 32) (by positivity)
    (y := j (sp fun a => ((Pi.single i 1 : Fin (g + g) → ℤ) a : ℝ) / 32))
    (by rw [← map_nsmul, mul_smul]; exact k₂ _ (mem 32 1 32 _ (by norm_num) (by norm_num)))
  obtain ⟨F, nf, f1, f2⟩ := exists_field K e (s := e '' ↑(S₀ ∪ Finset.univ.biUnion S))
    ((Finset.finite_toSet _).image _) (by
      rintro x ⟨z, -, rfl⟩
      exact mem_complexAlgebraicNumbers_iff.2 ((Algebra.IsAlgebraic.isAlgebraic z).algHom e.toRatAlgHom))
  refine ⟨F, (T Ω β₀ 0)⁻¹, inferInstance, inv_ne_zero h₀, fun σ hσ N N0 => ?_⟩
  have hK : ∀ z ∈ K, σ (e z) = e z := fun z hz => hσ _ (f1 z hz)
  have N1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N0
  obtain ⟨U, a1, a2⟩ := lw σ hK (fun z hz => hσ _ (f2 _ ⟨z, by simp [hz], rfl⟩)) (32 * N ^ 2)
    (by positivity)
  obtain ⟨M, hM⟩ := exists_matrix a1
  have M0 : 2 * N ^ 2 ≠ 0 := by positivity
  have pr := isPrimitiveRoot_exp_one_div_level M0
  have : NeZero (2 * N ^ 2) := ⟨M0⟩
  obtain ⟨χ, -, hχ⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ee (1 / (2 * N ^ 2 : ℕ))))
    (by rw [← map_pow, pr.pow_eq_one, map_one])
  have mN := fun m => mem (32 * N ^ 2) (32 * N) N m N1 (by push_cast; ring)
  refine ⟨M, χ, ⟨fun m => ?_, ?_, fun a b => ?_⟩, fun a b => ?_,
    hK, fun m => hM m N ▸ (a2 _ (mN m)).1⟩
  · have := (a2 _ (mN m)).2.1 0
    have T0 : T Ω 0 = realTheta Ω := by
      have : realCharacteristic (0 : ThetaIndexType g) = 0 := by ext <;> simp [realCharacteristic]
      rw [← levelTranslate_one_zero (realTheta Ω), ← this]
      rfl
    rw [T0, hM] at this
    simp only [Pi.smul_apply, smul_eq_mul, theta_eq_realTheta_split h, ← div_eq_inv_mul]
    exact this
  · have := expTwoPiI_div_natCast_eq_zpow (2 * N ^ 2) χ
    rw [zpow_natCast, hχ] at this
    push_cast at this ⊢
    exact this.symm
  · have := (a2 _ (mem (32 * N ^ 2) 32 ((N : ℝ) ^ 2) (Pi.single a 1) (by positivity)
      (by push_cast; ring))).2.2 (sp fun c => ((Pi.single b 1 : Fin (g + g) → ℤ) c : ℝ) / 1)
      (split_mem_realLattice_iff.2 fun c => ⟨_, div_one _⟩)
    rw [hM, hM, pairing_expPiI_realSymplectic_eq_rootOfUnity_zpow, pairing_expPiI_realSymplectic_eq_rootOfUnity_zpow, map_zpow₀, ← hχ, ← zpow_natCast, ← _root_.zpow_mul, eq_comm,
      ← div_eq_one_iff_eq (zpow_ne_zero _ (pr.ne_zero M0)), ← zpow_sub₀ (pr.ne_zero M0),
      pr.zpow_eq_one_iff_dvd] at this
    convert this using 1
    · simp
    rw [mulVec_mulVec, ← vecMul_transpose M, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      mulVec_single_one, mulVec_single_one, single_one_dotProduct, single_one_dotProduct]
    rfl
  · have h1 := (a2 _ (mem (32 * N ^ 2) (N ^ 2) 32 (Pi.single b 1) (by norm_num)
      (by push_cast; ring))).1
    rw [hS b σ hK fun z hz => hσ _ (f2 _ ⟨z, by
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
      exact .inr ⟨b, Finset.mem_univ _, hz⟩, rfl⟩), hM] at h1
    obtain ⟨r, hr⟩ := (split_mem_realLattice_iff (x := (fun c => ((M *ᵥ Pi.single b 1) c : ℝ) / 32) -
      fun c => ((Pi.single b 1 : Fin (g + g) → ℤ) c : ℝ) / 32)).1 (k₁ (AddMonoidHom.mem_ker.2
      ((map_sub j _ _).trans (sub_eq_zero.2 h1.symm)))) a
    refine ⟨r, Int.cast_injective (α := ℝ) ?_⟩
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at hr
    rw [Matrix.sub_apply, one_apply, ← Pi.single_apply b (1 : ℤ) a]
    push_cast
    linarith

end MumfordTateTateForms
