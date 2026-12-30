import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt}
theorem norm_q (z : ℂ) : ‖((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)‖ = SymplecticTransfer.qv x.v ^ (-z.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ x.v)]; simp
theorem re_of_norm {z : ℂ} (h : ‖((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)‖ = 1) : z.re = 0 := by
  rw [norm_q] at h
  have h1 := LocalCoefficients.Loc.q1 x
  have := congrArg Real.log h
  rw [Real.log_rpow (SymplecticTransfer.residueCard_pos₃ x.v), Real.log_one] at this
  have hl : Real.log (SymplecticTransfer.qv x.v) ≠ 0 := (Real.log_pos h1).ne'
  have : -z.re = 0 := (mul_eq_zero.1 this).resolve_right hl
  linarith
theorem norm_nu {z : ℂ} (hz : z.re = 0) (a : x.Kˣ) : ‖(nu x z a : ℂ)‖ = 1 := by
  rw [nu_apply, norm_zpow, norm_q, hz, neg_zero, Real.rpow_zero, one_zpow]
theorem irr_unit {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {D : Multiset (Cl x)}
    (h : ∀ a ∈ D, ∃ φ : Chr x, Continuous φ ∧ (∀ u, ‖(φ u : ℂ)‖ = 1) ∧ a = ch φ) : IrrM ψ D := by
  set M := D.map fun a => (a, 0)
  have cu : ∀ p ∈ M, Cu p.1 := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨φ, hφ, -, rfl⟩ := h a ha; exact cuspidal_charClass hφ
  have hq : M.map qs = D := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id D]
    exact Multiset.map_congr rfl fun a ha => by
      obtain ⟨φ, hφ, -, rfl⟩ := h a ha; exact segmentClass_zero (cuspidal_charClass hφ)
  rw [← hq]
  refine (irrM_map_qs_iff_unlinked G cu).2 (Sm.unl fun p hp => ⟨cu p hp, 0, fun u => ?_, by norm_num⟩)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨φ, hφ, h1, rfl⟩ := h a ha
  simp [centralChar_charClass hφ, h1]

variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem φN_form (P : AutomorphicTensorProduct.Places) {v : AutomorphicTensorProduct.Pl k} (hv : ¬ SplitIn C.le v) (hb : ¬ Bad C χ v) {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) : ∃ (z : ℂ) (i : ℕ), lch χ w = nu _ z ∧ φN C χ v = lch η v ^ i * nu _ z := by
  have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
  have hu : Unr (lch χ w) := by by_contra h; exact hb ⟨hv, w, wm, h⟩
  obtain ⟨z, hz⟩ := hu
  obtain ⟨hφc, hφN⟩ := φN_spec (χ := χ) P hv hb
  obtain ⟨-, hker, hnu, -⟩ := quadratic_place_above_properties P C (mem_placesOver₆.1 wm)
  obtain ⟨i, hi0⟩ := (hker (φN C χ v * nu _ (-z)) (cont_mul hφc (nu_cont _))).1 (by
    rw [compNorm_mul₂, hφN w wm, hz, hnu, ← nu_add, add_neg_cancel, nu_zero])
  have hi : φN C χ v * nu _ (-z) = lch η v ^ i := hi0
  refine ⟨z, i, hz, ?_⟩
  rw [← hi, mul_assoc (φN C χ v) (nu _ (-z)) (nu _ z), ← nu_add, neg_add_cancel, nu_zero, mul_one (φN C χ v)]
theorem dat_unit (P : AutomorphicTensorProduct.Places) (uχ : UH χ) {v : AutomorphicTensorProduct.Pl k} (hb : ¬ Bad C χ v) :
    ∀ a ∈ Dat C χ v, ∃ φ : Chr (ptV k v), Continuous φ ∧ (∀ u, ‖(φ u : ℂ)‖ = 1) ∧ a = ch φ := by
  have uη : ∀ u, ‖((lch η v u : ℂˣ) : ℂ)‖ = 1 := norm_localCharacter_eq_one (isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two) v
  intro a ha
  unfold Dat at ha
  split_ifs at ha with hv
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
    exact ⟨_, cont_comp e he.1 (continuous_heckeChar_localChar χ w), fun u => norm_localCharacter_eq_one uχ w _, h⟩
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
    obtain ⟨z, i, hz, hφ⟩ := φN_form P hv hb hw
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    have zr : z.re = 0 := re_of_norm (x := ptV k' w) (by
      rw [← nu_unif, ← hz]; exact norm_localCharacter_eq_one uχ w _)
    have u1 : ∀ u, ‖((φN C χ v u : ℂˣ) : ℂ)‖ = 1 := fun u => by
      rw [hφ, MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow,
        uη, one_pow, one_mul, norm_nu zr]
    obtain ⟨hφc, -⟩ := φN_spec (χ := χ) P hv hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, hφc, u1, rfl⟩
    · refine ⟨_, cont_mul hφc (Hecke.loc_cont η v), fun u => ?_, rfl⟩
      rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, u1, one_mul]; exact uη u
theorem bad_finite : {v | Bad C χ v}.Finite := by
  have hf := Filter.eventually_cofinite.1 (eta_unr_ae χ)
  refine (hf.image (und C.le)).subset fun v hv => ?_
  obtain ⟨-, w, hw, hu⟩ := hv
  exact ⟨w, fun h => hu (unr_of_hecke h), mem_placesOver₆.1 hw⟩
end BaseChangeAndInduction.QuadraticCharacterInduction
