import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Schwarz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Frame
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Connection

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries MumfordTateTateForms.LG Function Holomorphic
open scoped Matrix
open MumfordTateTateForms (partialDerivAt)

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {y : Fin n → ℂ}

theorem partialDeriv_exp_twist {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (w a z : Fin g → ℂ) (k : Fin g) :
    partialDerivAt k (fun u => Complex.exp (-(w ⬝ᵥ (a + u))) * f (z + u)) =
      fun u => Complex.exp (-(w ⬝ᵥ (a + u))) * (partialDerivAt k f (z + u) - w k * f (z + u)) := by
  ext u
  have h1 : HasFDerivAt (fun u => w ⬝ᵥ (a + u)) _ u := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasFDerivAt_apply (𝕜 := ℂ) j u).const_add (a j)).const_mul (w j)
  have h2 : HasFDerivAt (fun u => f (z + u)) _ u :=
    (hf (z + u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_add z)
  rw [partialDerivAt, (h1.fun_neg.cexp.fun_mul h2).fderiv]
  simp [Pi.single_apply, partialDerivAt]
  ring

theorem partialDeriv_partialDeriv_exp_twist {f : (Fin g → ℂ) → ℂ} (hf : ∀ u, AnalyticAt ℂ f u) (w a z : Fin g → ℂ)
    (k j : Fin g) : partialDerivAt k (partialDerivAt j fun u => Complex.exp (-(w ⬝ᵥ (a + u))) * f (z + u)) 0 =
      Complex.exp (-(w ⬝ᵥ a)) *
        (partialDerivAt k (partialDerivAt j f) z - w j * partialDerivAt k f z - w k * (partialDerivAt j f z - w j * f z)) := by
  have h0 : Differentiable ℂ f := fun u => (hf u).differentiableAt
  have h1 : Differentiable ℂ (partialDerivAt j f) := fun u => (MumfordTateTateForms.analyticAt_partialDeriv₂ (hf u) j).differentiableAt
  rw [partialDeriv_exp_twist h0, partialDeriv_exp_twist (f := fun u => partialDerivAt j f u - w j * f u) (by fun_prop)]
  simp only [add_zero]
  rw [partialDerivAt, ((h1 z).hasFDerivAt.fun_sub ((h0 z).hasFDerivAt.const_mul (w j))).fderiv]
  rfl

theorem exists_hasFDerivAt_twist {G : (Fin n → ℂ) → (Fin g → ℂ) → ℂ} {z w : (Fin n → ℂ) → Fin g → ℂ}
    {z' w' : Fin g → (Fin n → ℂ) →L[ℂ] ℂ} (hz : ∀ k, HasFDerivAt (z · k) (z' k) y)
    (hw : ∀ k, HasFDerivAt (w · k) (w' k) y) (hG : AnalyticAt ℂ (uncurry G) (y, z y)) (v : Fin n → ℂ) :
    ∃ D : (Fin n → ℂ) →L[ℂ] ℂ,
      HasFDerivAt (fun y => Complex.exp (-(w y ⬝ᵥ (1 / 2 : ℂ) • z y)) * G y (z y)) D y ∧
      D v = Complex.exp (-(w y ⬝ᵥ (1 / 2 : ℂ) • z y)) * (fderiv ℂ (G · (z y)) y v + ∑ k,
        (z' k v * partialDerivAt k (G y) (z y) - (w y k * (1 / 2 * z' k v) + 1 / 2 * z y k * w' k v) * G y (z y))) := by
  have h1 : HasFDerivAt (fun y => w y ⬝ᵥ (1 / 2 : ℂ) • z y) _ y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hw k).fun_mul ((hz k).const_mul (1 / 2 : ℂ))
  have h2 := hG.differentiableAt.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_pi.2 hz))
  refine ⟨_, h1.fun_neg.cexp.fun_mul h2, ?_⟩
  have : ((ContinuousLinearMap.id ℂ _).prod (.pi z')) v =
      (v, 0) + ∑ k, z' k v • ((0 : Fin n → ℂ), (Pi.single k 1 : Fin g → ℂ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, this, map_add, map_sum, map_smul,
    ← fderiv_base hG, ← partialDeriv_fibre hG, neg_apply, sum_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Pi.smul_apply]
  ring

theorem skew_of_quadratic {m : Fin g → Fin g → ℂ} (h : ∀ w : Fin g → ℂ, ∑ k, ∑ j, m k j * w k * w j = 0)
    (k j : Fin g) : m k j + m j k = 0 := by
  have diag (k) : m k k = 0 := by simpa [Pi.single_apply] using h (Pi.single k 1)
  have := h fun i => (if i = k then 1 else 0) + if i = j then 1 else 0
  simpa [mul_add, Finset.sum_add_distrib, diag, add_comm (m k j)] using this

variable (hΦ : Φ.Fam l)

include hΦ in
theorem analyticAt_theta (i) (hy : y ∈ Φ.T) (u) : AnalyticAt ℂ (uncurry (Φ.θ i)) (y, u) :=
  hΦ.an.2.2 i _ ⟨hy, trivial⟩

theorem heat_equation_extension (ν : Fin n) (i : Φ.ι) : ∃ γ : Φ.Reg, ∀ y ∈ Φ.T, ∃ α : Fin g → Fin g → ℂ,
    letI c s t := (connection hΦ ν s t).1 y
    letI θ := Φ.θ i y
    ∀ z w : Fin g → ℂ, ∑ k : Fin g, ∑ j : Fin g,
      ((c (k.castAdd g) (j.castAdd g) * z j + c (k.castAdd g) (j.natAdd g) * w j) *
          (partialDerivAt k θ z - w k * θ z / 2) -
        (c (k.natAdd g) (j.castAdd g) * z j + c (k.natAdd g) (j.natAdd g) * w j) * (z k * θ z / 2) -
        α k j * (partialDerivAt k (partialDerivAt j θ) z - w j * partialDerivAt k θ z - w k * (partialDerivAt j θ z - w j * θ z))) =
      γ.1 y * θ z - fderiv ℂ (Φ.θ i · z) y (tangent Φ ν y) := by
  obtain ⟨α, γ, H⟩ := hΦ.heat ν i
  refine ⟨γ, fun y hy => ⟨fun k j => (α (k, j)).1 y, fun z w => ?_⟩⟩
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (per_det hΦ hy).isUnit) (Fin.append z w)
  obtain ⟨x', hP, hη⟩ : ∃ x' : Fin (g + g) → ℂ, (∀ y k, (Φ.per y *ᵥ x) (Fin.castAdd g k) = (Φ.P y *ᵥ x') k) ∧
      ∀ y k, (Φ.per y *ᵥ x) (Fin.natAdd g k) = (Φ.η y *ᵥ x') k := by
    refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ • x, fun y k => ?_, fun y k => ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [← per_castAdd, ← per_natAdd, Pi.smul_apply, smul_eq_mul]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have hz : Φ.P y *ᵥ x' = z := funext fun k => by rw [← hP, hx, Fin.append_left]
  have hw : Φ.η y *ᵥ x' = w := funext fun k => by rw [← hη, hx, Fin.append_right]
  have flow (s) : ∃ D : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => (Φ.per y *ᵥ x) s) D y ∧
      D (tangent Φ ν y) = ∑ t, (connection hΦ ν s t).1 y * (Φ.per y *ᵥ x) t := by
    have d (j) := (hΦ.an.2.1 s j y hy).differentiableAt
    refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (d j).hasFDerivAt.mul_const (x j), ?_⟩
    simp only [sum_apply, smul_apply, ← partialDeriv_comp_section hΦ hy (d _), partialDeriv_periodMatrix_entry hΦ ν hy, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm.trans (by congr! 2; ring)
  choose D hD hv using flow
  simp only [hx, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib] at hv
  obtain ⟨D', hD', e⟩ := exists_hasFDerivAt_twist (z := (Φ.P · *ᵥ x')) (w := (Φ.η · *ᵥ x'))
    (z' := fun k => D (k.castAdd g)) (w' := fun k => D (k.natAdd g))
    (fun k => by simpa only [hP] using hD (k.castAdd g))
    (fun k => by simpa only [hη] using hD (k.natAdd g)) (analyticAt_theta hΦ i hy _) (tangent Φ ν y)
  have hΨ : HasFDerivAt (Φ.Ψ i x' · 0) D' y := by simpa only [Raw.Ψ, add_zero] using hD'
  have second (k j) : MumfordTateTateForms.pd k (MumfordTateTateForms.pd j (Φ.Ψ i x' y)) 0 = _ := partialDeriv_partialDeriv_exp_twist (f := Φ.θ i y)
    (fun u => (analyticAt_theta hΦ i hy u).curry_right) _ _ _ k j
  have H := H y hy x'
  rw [partialDeriv_comp_section hΦ hy hΨ.differentiableAt, hΨ.fderiv, e] at H
  simp only [second, Raw.Ψ, add_zero, hz, hw, mul_left_comm _ (Complex.exp _), ← Finset.mul_sum,
    ← mul_add, mul_right_inj' (Complex.exp_ne_zero _), Fintype.sum_prod_type] at H
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hv]
  rw [sub_eq_sub_iff_add_eq_add, ← H, add_comm, ← Finset.sum_sub_distrib]
  congr! 2
  ring

theorem heat_equation_fibre (ν : Fin n) (i : Φ.ι) : ∃ γ : Φ.Reg, ∀ y ∈ Φ.T, ∀ z,
    letI c s t := (connection hΦ ν s t).1 y
    letI θ := Φ.θ i y
    2 * fderiv ℂ (Φ.θ i · z) y (tangent Φ ν y) + ∑ k : Fin g, ∑ j : Fin g,
      (c (k.castAdd g) (j.natAdd g) * partialDerivAt k (partialDerivAt j θ) z +
        2 * c (k.castAdd g) (j.castAdd g) * z j * partialDerivAt k θ z -
          c (k.natAdd g) (j.castAdd g) * z k * z j * θ z) = 2 * γ.1 y * θ z := by
  obtain ⟨γ, H⟩ := heat_equation_extension hΦ ν i
  refine ⟨γ, fun y hy z => ?_⟩
  obtain ⟨α, H⟩ := H y hy
  let m (k j : Fin g) := (connection hΦ ν (k.castAdd g) (j.natAdd g)).1 y + 2 * α k j
  have skew (z) := skew_of_quadratic (m := fun k j => m k j * Φ.θ i y z) fun w => by
    have := congr($(H z 0) - $(H z w) + ($(H z 0) - $(H z (-w))))
    simp only [sub_self, add_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at this
    refine .trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_) this
    simp only [m, Pi.zero_apply, Pi.neg_apply]
    ring
  rw [← eq_sub_iff_add_eq', mul_assoc 2, ← mul_sub, ← H z 0]
  simp only [Finset.mul_sum]
  refine sum_sum_congr_symm fun k j => ?_
  have : partialDerivAt k (partialDerivAt j fun z => (m k j + m j k) * Φ.θ i y z) z = 0 := by
    simp only [add_mul, skew, partialDeriv_const_fun]
  simp only [MumfordTateTateForms.partialDeriv_const_mul, m] at this
  simp only [Pi.zero_apply, MumfordTateTateForms.taylor_recursion_symm (A := Φ.θ i y) (analyticAt_theta hΦ i hy z).curry_right j k]
  linear_combination this

theorem exists_theta [FiniteDimensional ℚ K₀] (i : Φ.ι) :
    ∃ θ : MvPowerSeries (Fin g) (Holomorphic hΦ), (∀ y, map (value hΦ y) θ = MumfordTateTateForms.tc (Φ.θ i y)) ∧
      ∀ ν, ∃ γ ∈ regular hΦ,
        twiceHeatOperator (Holomorphic.deriv hΦ ν) ((connection hΦ ν).map (ofReg hΦ)) θ = C γ * θ := by
  obtain ⟨θ, hθ⟩ := exists_series hΦ fun _ hy => analyticAt_theta hΦ i hy
  refine ⟨θ, fun y => (hθ y).1, fun ν => ?_⟩
  obtain ⟨γ, H⟩ := heat_equation_fibre hΦ ν i
  refine ⟨2 * ofReg hΦ γ, mul_mem (ofNat_mem _ 2) (ofReg_mem γ),
    MvPowerSeries.ext fun d => ext_value fun y => ?_⟩
  rw [← coeff_map, ← coeff_map]
  refine congrArg _ ?_
  have an := analyticAt_theta hΦ i y.2 0
  have t0 : HasTaylor (Φ.θ i y) _ := ⟨an.curry_right, (hθ y).1.symm⟩
  have t1 : HasTaylor (fun u => fderiv ℂ (Φ.θ i · u) y (tangent Φ ν y)) _ :=
    ⟨(analyticAt_fderiv_base an _).curry_right, ((hθ y).2 ν).symm⟩
  simp only [heat_apply, heatTerm, map_add, map_sub, map_sum, map_mul (MvPowerSeries.map _), map_C, map_X,
    map_pderiv_eq, map_mul (value hΦ y), map_ofNat (value hΦ y), Matrix.map_apply, value_ofReg]
  exact ((t1.const_mul 2).add (.sum _ fun k => .sum _ fun j =>
    ((((t0.hasTaylor_pderiv j).hasTaylor_pderiv k).const_mul _).add (((hasTaylor_apply j).const_mul _).mul (t0.hasTaylor_pderiv k))).sub
      ((((hasTaylor_apply k).const_mul _).mul (hasTaylor_apply j)).mul t0))).unique
        (t0.const_mul _) (.of_forall (H y y.2))

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
