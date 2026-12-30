import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Norm
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.LeibnizRule
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem regular_apply_mem_field (h : Std Φ K l) (z : Φ.T) (hz : Φ.fld z ≤ K) {f} (hf : f ∈ RegK Φ K) : f z ∈ K := by
  have hyK : ∀ i, Φ.y z i ∈ K := fun i => hz (show Φ.y z i ∈ Φ.fld z from
    le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have haK : Φ.a z ∈ K := hz (show Φ.a z ∈ Φ.fld z from
    le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)))
  have hdK : ∀ P : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b), MvPolynomial.aeval (Φ.y z) P ∈ K := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact h.le (mem_field_of_mem_localizedIntegers₂ c.2)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hyK i)
  unfold RegK at hf
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · unfold Pol at hx
      induction hx using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
        · exact (mem_localizedIntegers_one_iff.mp hc).1
        · exact hyK i
      | zero => exact zero_mem _
      | one => exact one_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | neg x _ hx => exact neg_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · rcases hx with rfl | rfl | rfl
      · exact haK
      · show (bd Φ z)⁻¹ ∈ K
        exact inv_mem (mul_mem (pow_mem (natCast_mem _ _) _) (hdK _))
      · exact inv_mem (natCast_mem _ _)
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_conjugate_series_hom (h : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) (σ : X.G) : ∃ T : TowerJetSubring X →+* MvPowerSeries (Fin n) ℂ,
    (∀ (f : X.S) (f' : TowerJetSubring X), f'.1 = f.1 → T f' = Φ.ser z (ext Φ (σ.1 f).1)) ∧ ∀ (r : K) (f' : TowerJetSubring X), f'.1 = (fun _ => (r : ℂ)) → T f' = .C (r : ℂ) := by
  classical
  have hS : X.S ≤ AnalyticFunctionRing h.fam := fun f hf => X.an f hf
  let ψ : X.S →+* MvPowerSeries (Fin n) ℂ := (serHom h.fam z).comp ((Subring.inclusion hS).comp σ.1.toRingHom)
  have hψ : ∀ f : X.S, ψ f = Φ.ser z (ext Φ (σ.1 f).1) := fun f => rfl
  have hψn : ∀ (k : ℕ) (f : X.S), ψ ((k : X.S) * f) = (k : ℂ) • ψ f := by
    intro k f; rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hd : ∀ f' : TowerJetSubring X, ∃ m : ℕ, m ≠ 0 ∧ (m : BaseFunction Φ) * f'.1 ∈ X.S := fun f' => exists_nat_mul_mem_towerRing h X f'.2
  choose m hm0 hmS using hd
  let T0 : TowerJetSubring X → MvPowerSeries (Fin n) ℂ := fun f' => ((m f' : ℂ))⁻¹ • ψ ⟨_, hmS f'⟩
  have key : ∀ (f' : TowerJetSubring X) (k : ℕ) (g : X.S), k ≠ 0 → g.1 = (k : BaseFunction Φ) * f'.1 → T0 f' = (k : ℂ)⁻¹ • ψ g := by
    intro f' k g hk hg
    have e : ψ ((k : X.S) * ⟨_, hmS f'⟩) = ψ ((m f' : X.S) * g) := by
      congr 1; apply Subtype.ext; simp only [Subring.coe_mul, SubringClass.coe_natCast, hg]; ring
    rw [hψn, hψn] at e
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hm' : (m f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f')
    show ((m f' : ℂ))⁻¹ • ψ ⟨_, hmS f'⟩ = _
    calc ((m f' : ℂ))⁻¹ • ψ ⟨_, hmS f'⟩ = ((m f' : ℂ)⁻¹ * (k : ℂ)⁻¹) • ((k : ℂ) • ψ ⟨_, hmS f'⟩) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hk', mul_one]
      _ = ((m f' : ℂ)⁻¹ * (k : ℂ)⁻¹) • ((m f' : ℂ) • ψ g) := by rw [e]
      _ = (k : ℂ)⁻¹ • ψ g := by rw [smul_smul, mul_comm (m f' : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hm', mul_one]
  have key1 : ∀ (f' : TowerJetSubring X) (f : X.S), f'.1 = f.1 → T0 f' = ψ f := by
    intro f' f hf
    rw [key f' 1 f one_ne_zero (by rw [Nat.cast_one, one_mul, hf]), Nat.cast_one, inv_one, one_smul]
  refine ⟨{ toFun := T0, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · show T0 1 = 1
    rw [key1 1 1 rfl, map_one]
  · intro f₁ f₂
    show T0 (f₁ * f₂) = T0 f₁ * T0 f₂
    have h1 : (m f₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f₁)
    have h2 : (m f₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f₂)
    rw [key (f₁ * f₂) (m f₁ * m f₂) (⟨_, hmS f₁⟩ * ⟨_, hmS f₂⟩) (mul_ne_zero (hm0 f₁) (hm0 f₂))
      (by simp only [Subring.coe_mul, Nat.cast_mul]; ring),
      key f₁ (m f₁) ⟨_, hmS f₁⟩ (hm0 f₁) rfl, key f₂ (m f₂) ⟨_, hmS f₂⟩ (hm0 f₂) rfl, map_mul]
    rw [Nat.cast_mul, mul_inv]
    first | rw [smul_mul_smul_comm] | rw [smul_mul_smul]
  · show T0 0 = 0
    rw [key1 0 0 rfl, map_zero]
  · intro f₁ f₂
    show T0 (f₁ + f₂) = T0 f₁ + T0 f₂
    have h1 : (m f₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f₁)
    have h2 : (m f₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f₂)
    rw [key (f₁ + f₂) (m f₁ * m f₂) ((m f₂ : X.S) * ⟨_, hmS f₁⟩ + (m f₁ : X.S) * ⟨_, hmS f₂⟩)
      (mul_ne_zero (hm0 f₁) (hm0 f₂))
      (by simp only [Subring.coe_add, Subring.coe_mul, SubringClass.coe_natCast, Nat.cast_mul]; ring),
      key f₁ (m f₁) ⟨_, hmS f₁⟩ (hm0 f₁) rfl, key f₂ (m f₂) ⟨_, hmS f₂⟩ (hm0 f₂) rfl, map_add, hψn, hψn,
      smul_add, smul_smul, smul_smul, Nat.cast_mul]
    congr 2
    · field_simp
    · field_simp
  · intro f f' hf
    exact key1 f' f hf
  · intro r f' hr
    have halg : IsAlgebraic ℤ (r : ℂ) := by
      haveI := h.fin
      have h1 : IsIntegral ℚ (r : ℂ) := IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite ℚ r)
      exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h1.isAlgebraic
    set j := Algebra.natDenominator (r : ℂ) with hjdef
    have hj0 : j ≠ 0 := halg.natDenominator_ne_zero
    have hjint : IsIntegral ℤ ((j : ℂ) * r) := by
      rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul (r : ℂ)
    set c : ℂ := (j : ℂ) * ((m f' : ℂ) * r) with hc
    have hcO : c ∈ IntegersAwayFrom₂ K 1 := by
      refine mem_localizedIntegers_one_iff.mpr ⟨mul_mem (natCast_mem _ _) (mul_mem (natCast_mem _ _) r.2), ?_⟩
      have e : c = (m f' : ℂ) * ((j : ℂ) * r) := by rw [hc]; ring
      rw [e]; exact (isIntegral_int_natCast_complex (m f')).mul hjint
    let g : X.S := (j : X.S) * ⟨_, hmS f'⟩
    have hgv : g.1 = ((j * m f' : ℕ) : BaseFunction Φ) * f'.1 := by
      simp only [g, Subring.coe_mul, SubringClass.coe_natCast, Nat.cast_mul]; ring
    have hgc : g.1 = cst Φ c := by
      rw [hgv, hr]
      funext τ
      show ((j * m f' : ℕ) : ℂ) * (r : ℂ) = c
      rw [hc]; push_cast; ring
    have hgR : g.1 ∈ RegK Φ K := by
      rw [hgc]
      exact Subring.subset_closure (Or.inl (Subring.subset_closure (Or.inl ⟨c, hcO, rfl⟩)))
    have hσ : σ.1 g = g := ((X.fixed g).mpr hgR) σ.1 σ.2
    show T0 f' = _
    rw [key f' (j * m f') g (mul_ne_zero hj0 (hm0 f')) hgv, hψ, hσ, hgc, ser_cst h.fam c z,
      MvPowerSeries.smul_eq_C_mul, ← map_mul]
    congr 1
    have hm' : (m f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 f')
    have hj' : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    rw [hc, Nat.cast_mul]
    field_simp

theorem ser_K (h : Std Φ K l) (z : Φ.T) (hz : Φ.fld z ≤ K) {f} (hf : f ∈ RegK Φ K) :
    ∃ F : MvPowerSeries (Fin n) K, MvPowerSeries.map (algebraMap K ℂ) F = Φ.ser z (ext Φ f) := by
  have hc : ∀ β, MvPowerSeries.coeff β (Φ.ser z (ext Φ f)) ∈ K := by
    intro β
    have h1 := regular_apply_mem_field h z hz (coordDeriv_mem_regular h β hf)
    have hne : ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
    have e : MvPowerSeries.coeff β (Φ.ser z (ext Φ f)) = ((∏ i, (β i).factorial : ℕ) : ℂ)⁻¹ * dy Φ β f z := by
      simp only [dy]; rw [inv_mul_cancel_left₀ hne]
    rw [e]; exact mul_mem (inv_mem (natCast_mem _ _)) h1
  refine ⟨(fun β => ⟨_, hc β⟩ : (Fin n →₀ ℕ) → K), ?_⟩
  ext β
  first | rfl | exact (MvPowerSeries.coeff_map _ _ _) | simp [MvPowerSeries.coeff_map]

theorem exists_liesOverAndFixes_eq_eval (h : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) : ∃ φ, LiesOverAndFixes X z φ ∧ ∀ f, φ f = f.1 z := by
  refine ⟨(Pi.evalRingHom (fun _ : Φ.T => ℂ) z).comp X.S.subtype, ⟨fun i => rfl, fun f r hf _ => ?_⟩, fun f => rfl⟩
  show f.1 z = r
  rw [hf]

theorem a_eq (h : Std Φ K l) : ∃ A : Polynomial (MvPolynomial (Fin n) K), ∀ τ : Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ) = 0 ∧
    A.derivative.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ) ≠ 0 := by
  obtain ⟨A, u, w, -, huw, hA⟩ := h.fam.etale
  let ι : IntegersAwayFrom₂ K₀ Φ.b →+* K :=
    { toFun := fun x => ⟨x.1, h.le (mem_field_of_mem_localizedIntegers₂ x.2)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hcomp : ∀ τ : Φ.T, ((MvPolynomial.aeval (Φ.y τ)).toRingHom : MvPolynomial (Fin n) K →+* ℂ).comp (MvPolynomial.map ι) =
      (MvPolynomial.aeval (Φ.y τ)).toRingHom := by
    intro τ
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  refine ⟨A.map (MvPolynomial.map ι), fun τ => ⟨?_, ?_⟩⟩
  · rw [Polynomial.eval₂_map, hcomp]; exact hA τ τ.2
  · rw [Polynomial.derivative_map, Polynomial.eval₂_map, hcomp]
    have hd0 := h.fam.dom.2.2 τ τ.2
    have e1 := congrArg (Polynomial.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ)) huw
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, hA τ τ.2, mul_zero, zero_add] at e1
    intro h0
    rw [h0, mul_zero] at e1
    exact hd0 (by simpa using e1.symm)
end MumfordTateTateForms.LU
