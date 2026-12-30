import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem compactSpace_integralGL₃ : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact

def IntegralCosetCell (t x : GL (Fin n) (Fv F v)) : Set (IntegralGLSubgroup v (Fin n)) := {k | x⁻¹ * (k.1 * t) ∈ IntegralGLSubgroup v (Fin n)}

theorem isOpen_XC (t x : GL (Fin n) (Fv F v)) : IsOpen (IntegralCosetCell t x) :=
  integralGLSubgroup_open.preimage (continuous_const.mul (continuous_subtype_val.mul continuous_const))

theorem dec_int {t : GL (Fin n) (Fv F v)} {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) t J) (ψ : GL (Fin n) (Fv F v) → ℂ)
    (hψ : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * k) = ψ g) :
    ∫ k : IntegralGLSubgroup v (Fin n), ψ (k * t) ∂normalizedHaar _ Set.univ =
      ∑ x ∈ J, ψ x * ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x) : ℂ) := by
  have := compactSpace_integralGL₃ (v := v) (n := n)
  have e : (fun k : IntegralGLSubgroup v (Fin n) => ψ (k * t)) = fun k => ∑ x ∈ J, (IntegralCosetCell t x).indicator (fun _ => ψ x) k := by
    funext k
    obtain ⟨x, ⟨hx, h1⟩, h2⟩ := hJ.2 k.1 k.2 1 (one_mem _)
    rw [mul_one] at h1
    rw [sum_eq_single x (fun y hy ne => Set.indicator_of_notMem (fun (h : _ ∈ _) => ne
      (h2 y ⟨hy, by simpa [IntegralCosetCell] using h⟩)) _) (fun h => (h hx).elim), Set.indicator_of_mem (show k ∈ IntegralCosetCell t x from h1)]
    rw [show (k : GL (Fin n) (Fv F v)) * t = x * (x⁻¹ * (k * t)) by group, hψ _ _ h1]
  rw [e, integral_finsetSum _ fun x _ => (integrable_const _).indicator (isOpen_XC t x).measurableSet]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (isOpen_XC t x).measurableSet]
  simp [mul_comm]

theorem haar_measure_XC_eq {t : GL (Fin n) (Fv F v)} {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) t J) {x y} (hx : x ∈ J) (hy : y ∈ J) :
    (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x) = (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t y) := by
  have := compactSpace_integralGL₃ (v := v) (n := n)
  obtain ⟨a, ha, a', ha', ex⟩ := hJ.1 x hx
  obtain ⟨b, hb, b', hb', ey⟩ := hJ.1 y hy
  let c : IntegralGLSubgroup v (Fin n) := ⟨b * a⁻¹, mul_mem hb (inv_mem ha)⟩
  have key : ∀ (a a' b b' x y : GL (Fin n) (Fv F v)), a ∈ IntegralGLSubgroup v (Fin n) → a' ∈ IntegralGLSubgroup v (Fin n) →
      b' ∈ IntegralGLSubgroup v (Fin n) → x = a * t * a' → y = b * t * b' →
      ∀ k, x⁻¹ * (k * t) ∈ IntegralGLSubgroup v (Fin n) → y⁻¹ * (b * a⁻¹ * k * t) ∈ IntegralGLSubgroup v (Fin n) := by
    intro a a' b b' x y ha ha' hb' ex ey k hk
    have : y⁻¹ * (b * a⁻¹ * k * t) = b'⁻¹ * a' * (x⁻¹ * (k * t)) := by rw [ex, ey]; group
    rw [this]; exact mul_mem (mul_mem (inv_mem hb') ha') hk
  have e : IntegralCosetCell t x = (fun k => c * k) ⁻¹' IntegralCosetCell t y := by
    ext k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · simpa [IntegralCosetCell, c, mul_assoc] using key a a' b b' x y ha ha' hb' ex ey k hk
    · have := key b b' a a' y x hb hb' ha' ey ex _ hk
      simpa [IntegralCosetCell, c, mul_assoc] using this
  rw [e, Measure.real, Measure.real, measure_preimage_mul]

theorem fib {t : GL (Fin n) (Fv F v)} {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) t J) (ψ : GL (Fin n) (Fv F v) → ℂ)
    (hψ : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * k) = ψ g) :
    ∑ x ∈ J, ψ x = (J.card : ℂ) * ∫ k : IntegralGLSubgroup v (Fin n), ψ (k * t) ∂normalizedHaar _ Set.univ := by
  have := compactSpace_integralGL₃ (v := v) (n := n)
  have h1 := dec_int hJ (fun _ => 1) fun _ _ _ => rfl
  simp only [integral_const, one_mul] at h1
  rw [dec_int hJ ψ hψ]
  rcases J.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp at h1
  have e : ∀ x ∈ J, ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x) : ℂ) =
      (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x0) := fun x hx => by rw [haar_measure_XC_eq hJ hx hx0]
  have h2 : ∑ x ∈ J, ψ x * ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x) : ℂ) =
      (∑ x ∈ J, ψ x) * (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x0) := by
    rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [e x hx]
  have h3 : (1 : ℂ) = J.card * (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).real (IntegralCosetCell t x0) := by
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, probReal_univ, one_smul] at h1; exact h1
  rw [h2]; linear_combination (∑ x ∈ J, ψ x) * h3
end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

def Lj (n j : ℕ) : Finset (Fin n) := univ.filter fun i => n - j ≤ i.val

theorem card_Lj {n j : ℕ} (hj : j ≤ n) : (Lj n j).card = j := by
  rw [← card_map Fin.valEmbedding, show (Lj n j).map Fin.valEmbedding = Ico (n - j) n by
    ext x; simp only [Lj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨h, a.2⟩, fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩, Nat.card_Ico]
  omega

theorem indicator_lastIndices_mono {n j : ℕ} {a b : Fin n} (h : a ≤ b) : ind (Lj n j) a ≤ ind (Lj n j) b := by
  simp only [ind, Lj, mem_filter, mem_univ, true_and]
  split_ifs with h1 h2 <;> omega

theorem tμ_val (μ : Fin n → ℤ) (i : Fin n) : (tμ n v μ).val i i = (unif v ^ μ i).val := by
  simp [tμ, diagonalGL_val]

theorem cp1 (w : ℂ) : (((qv v ^ (-1 : ℤ) : ℝ)) : ℂ) ^ w = ((qv v : ℂ) ^ w)⁻¹ := by
  rw [_root_.zpow_neg_one, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (residueCard_pos₃ v).le]; exact Real.pi_ne_zero.symm)]

theorem fac (z ρ : ℂ) (k : ℤ) (hk : k = 0 ∨ k = 1) (hρ : ρ.im = 0) :
    ((qv v ^ (-k) : ℝ) : ℂ) ^ (z + ρ) = ((qv v ^ (-ρ.re * k) : ℝ) : ℂ) * ((qv v : ℂ) ^ (-z)) ^ k := by
  have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  rcases hk with rfl | rfl
  · simp
  · rw [cp1, Complex.ofReal_cpow (residueCard_pos₃ v).le, Complex.cpow_add _ _ q0, mul_inv, zpow_one,
      Complex.cpow_neg, mul_comm]
    congr 1
    rw [← Complex.cpow_neg]; congr 1; apply Complex.ext <;> simp [hρ]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

def IsBorelLeftEquivariant (z : Fin n → ℂ) (ψ : GL (Fin n) (Fv F v) → ℂ) : Prop :=
  ∀ p : GL (Fin n) (Fv F v), (∀ a b, b < a → p.val a b = 0) →
    ψ p = (∏ i, (‖p.val i i‖ : ℂ) ^ (z i + ((((n : ℝ) - 1) / 2 - i : ℝ) : ℂ))) * ψ 1

theorem unitriangular_one : UniT (1 : GL (Fin n) (Fv F v)) := fun _ _ _ => rfl

theorem unitriangular_mul_torus_apply_of_lt {u : GL (Fin n) (Fv F v)} (hu : UniT u) (μ : Fin n → ℤ) :
    ∀ a b, b < a → (u * tμ n v μ).val a b = 0 := fun a b h => by
  rw [mul_t, hu a b h.le, one_apply_ne h.ne', zero_mul]

theorem unitriangular_mul_torus_diag {u : GL (Fin n) (Fv F v)} (hu : UniT u) (μ : Fin n → ℤ) (a : Fin n) :
    (u * tμ n v μ).val a a = (unif v ^ μ a).val := by
  rw [mul_t, hu a a le_rfl, one_apply_eq, one_mul]

theorem IsBorelLeftEquivariant.ut {z : Fin n → ℂ} {ψ : GL (Fin n) (Fv F v) → ℂ} (h : IsBorelLeftEquivariant z ψ) {u} (hu : UniT u)
    (μ : Fin n → ℤ) : ψ (u * tμ n v μ) = ψ (tμ n v μ) := by
  conv_rhs => rw [← one_mul (tμ n v μ)]
  rw [h _ (unitriangular_mul_torus_apply_of_lt hu μ), h _ (unitriangular_mul_torus_apply_of_lt unitriangular_one μ)]
  simp only [unitriangular_mul_torus_diag hu, unitriangular_mul_torus_diag unitriangular_one]

theorem IsBorelLeftEquivariant.t {z : Fin n → ℂ} {ψ : GL (Fin n) (Fv F v) → ℂ} (h : IsBorelLeftEquivariant z ψ) (S : Finset (Fin n)) :
    ψ (tμ n v (ind S)) = (δnh v (ind S) : ℂ) * (∏ i ∈ S, (qv v : ℂ) ^ (-z i)) * ψ 1 := by
  rw [← one_mul (tμ n v (ind S)), h _ (unitriangular_mul_torus_apply_of_lt unitriangular_one _)]
  simp only [unitriangular_mul_torus_diag unitriangular_one, norm_unif_zpow]
  congr 1
  rw [prod_congr rfl fun i _ => fac (v := v) (z i) _ (ind S i) (by simp only [ind]; split_ifs <;> simp)
    (Complex.ofReal_im _), prod_mul_distrib, δnh, Complex.ofReal_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
  · simp only [Complex.ofReal_re]
  · simp only [ind]
    rw [prod_congr rfl fun i _ => (show _ = if i ∈ S then (qv v : ℂ) ^ (-z i) else 1 by split_ifs <;> simp),
      prod_ite_mem, univ_inter]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

def integralCosetIndicator (t g : GL (Fin n) (Fv F v)) : ℂ := if t⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) then 1 else 0

theorem torus_lastIndices_conj_mem_integralGL {j : ℕ} {u : GL (Fin n) (Fv F v)} (hu : u ∈ SphericalWhittakerSubgroup n v) :
    (tμ n v (ind (Lj n j)))⁻¹ * (u * tμ n v (ind (Lj n j))) ∈ IntegralGLSubgroup v (Fin n) := by
  have e : (tμ n v (ind (Lj n j)))⁻¹ * (u * tμ n v (ind (Lj n j))) =
      tμ n v (-ind (Lj n j)) * u * (tμ n v (-ind (Lj n j)))⁻¹ := by rw [tμ_neg, inv_inv]; group
  have hU : UniT u := hu.1
  rw [e, mem_integralGL_iff_norm_det]
  constructor
  · intro a b
    rw [norm_tμ_conj]
    rcases lt_trichotomy a b with h | rfl | h
    · have := indicator_lastIndices_mono (n := n) (j := j) h.le
      have hk : ‖u.val a b‖ ≤ 1 := (mem_integralGLSubgroup.1 hu.2).1 a b
      calc _ ≤ 1 * 1 := mul_le_mul (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by simp only [Pi.neg_apply]; omega))
            hk (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp [hU a a le_rfl]
    · rw [hU a b h.le, one_apply_ne h.ne', norm_zero, mul_zero]; exact zero_le_one
  · rw [Units.val_mul, Units.val_mul, det_units_conj, UniT.det hU, norm_one]

theorem eq_lastIndices_of_mem_integralGL {j : ℕ} {u : GL (Fin n) (Fv F v)} (hu : UniT u) {S : Finset (Fin n)}
    (h : (tμ n v (ind (Lj n j)))⁻¹ * (u * tμ n v (ind S)) ∈ IntegralGLSubgroup v (Fin n)) : S = Lj n j :=
  ind_inj (iwasawa_unique hu unitriangular_one (one_mem _) h (by group))

theorem integralCosetIndicator_mul_right (t g : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : integralCosetIndicator t (g * k) = integralCosetIndicator t g := by
  simp only [integralCosetIndicator, ← mul_assoc]; rw [mul_mem_cancel_right hk]

theorem integralCosetIndicator_unipotent_mul {j : ℕ} {u : GL (Fin n) (Fv F v)} (hu : u ∈ SphericalWhittakerSubgroup n v) (S : Finset (Fin n)) :
    integralCosetIndicator (tμ n v (ind (Lj n j))) (u * tμ n v (ind S)) = integralCosetIndicator (tμ n v (ind (Lj n j))) (tμ n v (ind S)) := by
  by_cases hS : S = Lj n j
  · subst hS
    simp only [integralCosetIndicator, torus_lastIndices_conj_mem_integralGL hu, inv_mul_cancel, one_mem, if_true]
  · have h1 := fun h => hS (eq_lastIndices_of_mem_integralGL hu.1 h)
    have h2 := fun h => hS (eq_lastIndices_of_mem_integralGL (v := v) (u := 1) unitriangular_one (by simpa using h))
    simp only [integralCosetIndicator]; rw [if_neg h1, if_neg h2]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem sum_integralCosetIndicator {t : GL (Fin n) (Fv F v)} {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) t J) : ∑ x ∈ J, integralCosetIndicator t x = 1 := by
  obtain ⟨x, ⟨hx, h1⟩, hu⟩ := hJ.2 1 (one_mem _) 1 (one_mem _)
  simp only [one_mul, mul_one] at h1 hu
  simp only [integralCosetIndicator]
  rw [sum_eq_single x (fun y hy ne => if_neg fun h => ne (hu y ⟨hy, by simpa using inv_mem h⟩))
    (fun h => (h hx).elim)]
  exact if_pos (by simpa using inv_mem h1)

theorem sat_sc (z : Fin n → ℂ) {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) (ψ : GL (Fin n) (Fv F v) → ℂ)
    (h1 : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), ψ (g * k) = ψ g) (h2 : IsBorelLeftEquivariant z ψ) :
    ∑ x ∈ J, ψ x = (δnh v (ind (Lj n j)) : ℂ) *
      (∑ S ∈ powersetCard j univ, ∏ i ∈ S, (qv v : ℂ) ^ (-z i)) * ψ 1 := by
  obtain ⟨C, C0, hC⟩ := hecke (v := v) (n := n) (Lj n j)
  rw [card_Lj hj] at hC
  have a := hC ψ (fun k hk g => h1 g k hk) (fun u hu S => h2.ut hu.1 _)
  have b := hC (integralCosetIndicator (tμ n v (ind (Lj n j)))) (fun k hk g => integralCosetIndicator_mul_right _ g hk) (fun u hu S => integralCosetIndicator_unipotent_mul hu S)
  have fa := fib hJ ψ h1
  have fb := fib hJ _ fun g k hk => integralCosetIndicator_mul_right (tμ n v (ind (Lj n j))) g hk
  rw [sum_integralCosetIndicator hJ, b, sum_eq_single (Lj n j) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := v) (u := 1) unitriangular_one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at fb
  simp only [integralCosetIndicator, inv_mul_cancel, one_mem, if_true, mul_one] at fb
  rw [fa, a, sum_congr rfl fun S _ => by rw [h2.t S]]
  have d0 : (δnh v (ind (Lj n j)) : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
  have e : ∀ S : Finset (Fin n), ((δnh v (ind S))⁻¹ : ℝ) * ((δnh v (ind S) : ℂ) * (∏ i ∈ S, (qv v : ℂ) ^ (-z i)) * ψ 1) =
      (∏ i ∈ S, (qv v : ℂ) ^ (-z i)) * ψ 1 := fun S => by
    have : (δnh v (ind S) : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
    push_cast; field_simp
  simp only [e, ← sum_mul]
  push_cast at fb
  field_simp at fb
  linear_combination (-(∑ S ∈ powersetCard j univ, ∏ i ∈ S, (qv v : ℂ) ^ (-z i)) * ψ 1) * fb

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

abbrev PS (v : Pl F) (n : ℕ) (z : Fin n → ℂ) := AutomorphicComparison.ParabolicInducedSpace (v := v) (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) z

theorem rho_borel (i : Fin n) : (AutomorphicRepresentationsGL.borel n).rho i = ((((n : ℝ) - 1) / 2 - (i : ℕ) : ℝ) : ℂ) := by
  have h := congrArg (Nat.cast (R := ℂ)) (DefiniteUnitaryGroup.sat_card i)
  have e : ((univ.filter fun a : Fin n => a < i).card : ℂ) = (i : ℕ) := by
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  push_cast at h
  change (((univ.filter fun a : Fin n => i < a).card : ℂ) - (univ.filter fun a : Fin n => a < i).card) / 2 = _
  push_cast
  linear_combination (1 / 2 : ℂ) * h - e

theorem ps_up {z : Fin n → ℂ} {f} (hf : f ∈ PS v n z) (p g : GL (Fin n) (Fv F v))
    (hp : ∀ a b, b < a → p.val a b = 0) :
    f (p * g) = (∏ i, (‖p.val i i‖ : ℂ) ^ (z i + ((((n : ℝ) - 1) / 2 - (i : ℕ) : ℝ) : ℂ))) • f g := by
  have h0 : ∀ i, p.val i i ≠ 0 := fun i hi => p.det_ne_zero (by
    rw [det_of_isUpperTriangular hp]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let d : Fin n → (Fv F v)ˣ := fun i => Units.mk0 _ (h0 i)
  have hl : (AutomorphicRepresentationsGL.borel n).HasLeviComponent (fun i => GeneralLinearGroup.scalar _ (d i)) p := ⟨hp, fun i a b => by
      obtain ⟨a, rfl⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain rfl : b = a := hb
      simp [d]; rfl⟩
  rw [(AutomorphicComparison.mem_parabolicInducedSpace.1 hf).2 _ p g hl]
  have e1 : ∀ x, (PiTensorProduct.map fun i : Fin (AutomorphicRepresentationsGL.borel n).r =>
      (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv ((AutomorphicRepresentationsGL.borel n).B i) v)).π (GeneralLinearGroup.scalar _ (d i))) x = x := fun x => by
    rw [show (fun i : Fin (AutomorphicRepresentationsGL.borel n).r => (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv ((AutomorphicRepresentationsGL.borel n).B i) v)).π
      (GeneralLinearGroup.scalar _ (d i))) = fun i => 1 from funext fun i => MonoidHom.one_apply _,
      PiTensorProduct.map_one]; rfl
  dsimp only
  rw [e1]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [DefiniteUnitaryGroup.blk_det hl i]
  congr 2
  exact rho_borel (n := n) i

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

def ev (v : Pl F) (n j : ℕ) (z : Fin n → ℂ) : ℂ :=
  (δnh v (ind (Lj n j)) : ℂ) * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, (qv v : ℂ) ^ (-z i)

theorem ps_one {z : Fin n → ℂ} {φ} (hφ : φ ∈ PS v n z) (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), φ (g * k) = φ g)
    {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) : ∑ x ∈ J, φ x = ev v n j z • φ 1 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have := sat_sc z hj hJ (fun g => l (φ g)) (fun g k hk => by rw [hK g k hk]) fun p hp => by
    simp only
    rw [show φ p = φ (p * 1) by rw [mul_one], ps_up hφ p 1 hp, map_smul, smul_eq_mul]
  rw [map_sub, map_sum, this, map_smul, smul_eq_mul, ev, sub_eq_zero, mul_assoc]

theorem ps_hecke {z : Fin n → ℂ} {φ} (hφ : φ ∈ PS v n z) (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), φ (g * k) = φ g)
    {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) (g : GL (Fin n) (Fv F v)) :
    ∑ x ∈ J, φ (g * x) = ev v n j z • φ g := by
  obtain ⟨k, hk, H⟩ := exists_upper g n
  have up : ∀ a b, b < a → (g * k).val a b = 0 := fun a b h => H a b h (by omega)
  have e1 : ∀ x, φ (g * x) = (∏ i, (‖(g * k).val i i‖ : ℂ) ^ (z i + ((((n : ℝ) - 1) / 2 - (i : ℕ) : ℝ) : ℂ))) •
      φ (k⁻¹ * x) := fun x => by rw [← ps_up hφ _ _ up]; congr 1; group
  have e2 := (hJ.isIndexedDoubleCosetReps_mul_left (inv_mem hk)).sum (hJ.isIndexedDoubleCosetReps_mul_left (one_mem _)) φ hK
  simp only [one_mul] at e2
  have e3 : φ g = (∏ i, (‖(g * k).val i i‖ : ℂ) ^ (z i + ((((n : ℝ) - 1) / 2 - (i : ℕ) : ℝ) : ℂ))) • φ 1 := by
    rw [show φ g = φ ((g * k) * k⁻¹) by rw [mul_inv_cancel_right], ps_up hφ _ _ up,
      show φ k⁻¹ = φ (1 * k⁻¹) by rw [one_mul], hK 1 _ (inv_mem hk)]
  rw [sum_congr rfl fun x _ => e1 x, ← smul_sum, e2, ps_one hφ hK hj hJ, smul_comm, e3]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem sat_rep {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {α : Fin n → ℂ} (hσ : AutomorphicRepresentationsGL.HeckeM σ α) {j : ℕ} (hj : j ≤ n)
    {J : Finset (GL (Fin n) (Fv F v))} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J)
    (y : σ.Y) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), σ.π k y = y) :
    ∑ x ∈ J, σ.π x y = ((δnh v (ind (Lj n j)) : ℂ) * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, α i) • y := by
  obtain ⟨-, z, ⟨A, hA, inv, T, hT, hT'⟩, hα⟩ := hσ
  have ev_eq : ev v n j z = (δnh v (ind (Lj n j)) : ℂ) * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, α i := by
    simp only [ev, hα]
  rw [← ev_eq]
  obtain ⟨f, hf, rfl⟩ : y ∈ Submodule.map T A := hT ▸ Submodule.mem_top
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := compactSpace_integralGL₃
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avg (inv.rep.comp (IntegralGLSubgroup v (Fin n)).subtype) {⟨f, hf⟩} fun y _ => by
    have := (AutomorphicComparison.smooth_of_mem_parabolicInducedSpace _ (hA y.2)).preimage (continuous_subtype_val (p := (· ∈ IntegralGLSubgroup v (Fin n))))
    convert this using 1
    exact Set.ext fun k => Subtype.ext_iff
  replace hq := hq _ (Finset.mem_singleton_self _)
  have e : T (∑ c, (inv.rep.comp (IntegralGLSubgroup v (Fin n)).subtype) (q c) ⟨f, hf⟩).1 = (Fintype.card Q : ℂ) • T f := by
    rw [Submodule.coe_sum, map_sum]
    refine (Finset.sum_congr rfl fun c _ => (hT' (q c) f hf).trans (hy _ (q c).2)).trans ?_
    simp [Nat.cast_smul_eq_nsmul]
  generalize (∑ c, (inv.rep.comp (IntegralGLSubgroup v (Fin n)).subtype) (q c) ⟨f, hf⟩) = φ at hq e
  obtain ⟨φ, hφ⟩ := φ
  have key : ∑ x ∈ J, SymplecticTransfer.rt x φ = ev v n j z • φ := by
    funext g
    rw [Finset.sum_apply]
    exact ps_hecke (hA hφ) (fun y k hk => congrFun (congrArg Subtype.val (hq ⟨k, hk⟩)) y) hj hJ g
  have := congrArg T key
  rw [map_sum, map_smul, Finset.sum_congr rfl fun x _ => hT' x φ hφ, e] at this
  simp only [map_smul] at this
  rw [← Finset.smul_sum, smul_comm _ (Fintype.card Q : ℂ) (T f)] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) this

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
