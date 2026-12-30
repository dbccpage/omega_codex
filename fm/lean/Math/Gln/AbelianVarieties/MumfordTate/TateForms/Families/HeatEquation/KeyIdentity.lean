import Gln.AbelianVarieties.MumfordTate.TateForms.Families.HeatEquation.PeriodDerivative

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

def periodTermDerivative (C : Mx g Φ.Reg) (τ : Fin n → ℂ) (z : Fin g → ℂ) : Fin g → ℂ :=
  fun k => ∑ k', (C (Fin.castAdd g k) (Fin.castAdd g k')).1 τ * z k'
def etaTermDerivative (C : Mx g Φ.Reg) (τ : Fin n → ℂ) (z : Fin g → ℂ) : Fin g → ℂ :=
  fun k => ∑ k', (C (Fin.natAdd g k) (Fin.castAdd g k')).1 τ * z k'
def psiAlongChart (Φ : Raw K₀ n g) (i : Φ.ι) (x : Fin (g + g) → ℂ) (τ : Fin n → ℂ) : (Fin n → ℂ) × (Fin g → ℂ) → ℂ :=
  fun p => Φ.Ψ i x (Φ.sec τ p.1) p.2

theorem hasDerivAt_period_and_eta_section_mulVec (h : Φ.Fam l) (ν : Fin n) {C : Mx g Φ.Reg}
    (hC : ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (C i s).1 y * Φ.per y s j)
    {τ} (hτ : τ ∈ Φ.T) {x' : Fin (g + g) → ℂ} {z : Fin g → ℂ} (hx' : Φ.P τ *ᵥ x' = z) (hx'' : Φ.η τ *ᵥ x' = 0) :
    HasDerivAt (fun t : ℂ => Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') (periodTermDerivative C τ z) 0 ∧
    HasDerivAt (fun t : ℂ => Φ.η (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') (etaTermDerivative C τ z) 0 := by
  have h2 := two_mul_pi_mul_I_ne_zero
  have hval : ∀ a, (2 * Real.pi * I : ℂ) * ∑ s, (C a s).1 τ * (Φ.per τ *ᵥ x') s =
      ∑ k', (C a (Fin.castAdd g k')).1 τ * z k' := by
    intro a
    rw [Fin.sum_univ_add]
    simp only [periodMatrix_mulVec_castAdd, period_mulVec_natAdd_eq_eta, hx', hx'', Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    field_simp
  constructor
  · refine hasDerivAt_pi.2 fun k => ?_
    have hd := (hasDerivAt_periodMatrix_section_mulVec h ν hC hτ x' (Fin.castAdd g k)).const_mul (2 * Real.pi * I : ℂ)
    rw [hval] at hd
    convert hd using 1 <;> first | rfl | (funext t; rw [periodMatrix_mulVec_castAdd]; field_simp)
  · refine hasDerivAt_pi.2 fun k => ?_
    have hd := (hasDerivAt_periodMatrix_section_mulVec h ν hC hτ x' (Fin.natAdd g k)).const_mul (2 * Real.pi * I : ℂ)
    rw [hval] at hd
    convert hd using 1 <;> first | rfl | (funext t; rw [period_mulVec_natAdd_eq_eta]; field_simp)

theorem partialDeriv_const_mul_shift (κ : ℂ) (z : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ) (k : Fin g) :
    pd k (fun w => κ * F (z + w)) = fun w => κ * pd k F (z + w) := by
  funext w
  refine (congrFun (partialDeriv_const_mul κ (fun w => F (z + w)) k) w).trans ?_
  congr 1
  show fderiv ℂ (fun w => F (z + w)) w (Pi.single k 1) = fderiv ℂ F (z + w) (Pi.single k 1)
  rw [fderiv_comp_add_left]

theorem lmLa03_key (h : Φ.Fam l) (ν : Fin n) (i : Φ.ι) {α : Fin g × Fin g → Φ.Reg} {c : Φ.Reg}
    (hh : ∀ y ∈ Φ.T, ∀ x, partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 =
      c.1 y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0)
    {C : Mx g Φ.Reg}
    (hC : ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (C i s).1 y * Φ.per y s j)
    {τ} (hτ : τ ∈ Φ.T) (x : Fin (g + g) → ℂ) (z : Fin g → ℂ) :
    partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec τ ξ) z) 0 = c.1 τ * Φ.Ψ i x τ z + ∑ s, (α s).1 τ * pd s.1 (pd s.2 (Φ.Ψ i x τ)) z
      - ∑ s : Fin g × Fin g, (C (Fin.castAdd g s.1) (Fin.castAdd g s.2)).1 τ * (z s.2 * pd s.1 (Φ.Ψ i x τ) z)
      + (1 / 2 : ℂ) * ∑ s : Fin g × Fin g,
        (C (Fin.natAdd g s.1) (Fin.castAdd g s.2)).1 τ * (z s.1 * (z s.2 * Φ.Ψ i x τ z)) := by
  obtain ⟨x', hx', hx''⟩ := exists_period_mulVec_eq_and_eta_mulVec_eq_zero h hτ z
  have hs0 : Φ.sec τ 0 = τ := (h.chart.2 τ hτ).2.1
  have hsa : AnalyticAt ℂ (Φ.sec τ) 0 := (h.chart.2 τ hτ).1
  obtain ⟨hP, hQ⟩ := hasDerivAt_period_and_eta_section_mulVec h ν hC hτ hx' hx''
  have hGa : ∀ w, AnalyticAt ℂ (psiAlongChart Φ i x τ) (0, w) := analyticAt_flatTheta_section h hτ i x
  have hpath : HasDerivAt (fun t : ℂ => (t • (Pi.single ν 1 : Fin n → ℂ), Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x'))
      ((Pi.single ν 1 : Fin n → ℂ), periodTermDerivative C τ z) 0 :=
    HasDerivAt.prodMk (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single ν 1 : Fin n → ℂ)) hP
  have hGd : HasFDerivAt (psiAlongChart Φ i x τ) (fderiv ℂ (psiAlongChart Φ i x τ) (0, z))
      ((fun t : ℂ => (t • (Pi.single ν 1 : Fin n → ℂ), Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x')) 0) := by
    have e0 : ((fun t : ℂ => (t • (Pi.single ν 1 : Fin n → ℂ), Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x')) 0) =
        ((0 : Fin n → ℂ), z) := by
      simp [hs0, hx']
    rw [e0]
    exact (hGa z).differentiableAt.hasFDerivAt
  have v1 : fderiv ℂ (psiAlongChart Φ i x τ) (0, z) ((Pi.single ν 1 : Fin n → ℂ), (0 : Fin g → ℂ)) =
      partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec τ ξ) z) 0 := (partialDeriv_fst_slice_eq_fderiv z (hGa z).differentiableAt ν).symm
  have v2 : ∀ k, fderiv ℂ (psiAlongChart Φ i x τ) (0, z) ((0 : Fin n → ℂ), (Pi.single k 1 : Fin g → ℂ)) =
      pd k (Φ.Ψ i x τ) z := by
    intro k
    refine (partialDeriv_snd_slice_eq_fderiv 0 (hGa z).differentiableAt k).symm.trans ?_
    show partialDerivAt k (fun w => Φ.Ψ i x (Φ.sec τ 0) w) z = pd k (Φ.Ψ i x τ) z
    rw [hs0]
    rfl
  have hsplit : ((Pi.single ν 1 : Fin n → ℂ), periodTermDerivative C τ z) = ((Pi.single ν 1 : Fin n → ℂ), (0 : Fin g → ℂ)) +
      ∑ k, periodTermDerivative C τ z k • ((0 : Fin n → ℂ), (Pi.single k 1 : Fin g → ℂ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hW : HasDerivAt (fun t : ℂ => Φ.Ψ i x (Φ.sec τ (t • Pi.single ν 1)) (Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x'))
      (partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec τ ξ) z) 0 + ∑ k, periodTermDerivative C τ z k * pd k (Φ.Ψ i x τ) z) 0 := by
    refine (hGd.comp_hasDerivAt 0 hpath).congr_deriv ?_
    rw [hsplit, map_add, map_sum, v1]
    simp only [map_smul, smul_eq_mul, v2]
  have hE : HasDerivAt (fun t : ℂ => exp (-((Φ.η (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') ⬝ᵥ
        ((1 / 2 : ℂ) • Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x'))))
      (-∑ k, etaTermDerivative C τ z k * ((1 / 2 : ℂ) * z k)) 0 := by
    have hd : HasDerivAt (fun t : ℂ => ∑ k, (Φ.η (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') k *
          ((1 / 2 : ℂ) * (Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') k))
        (∑ k, etaTermDerivative C τ z k * ((1 / 2 : ℂ) * z k)) 0 := by
      have hs := HasDerivAt.sum (u := Finset.univ) fun k _ =>
        ((hasDerivAt_pi.1 hQ) k).mul (((hasDerivAt_pi.1 hP) k).const_mul (1 / 2 : ℂ))
      convert hs using 1
      · funext t; simp only [Finset.sum_apply, Pi.mul_apply]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [hs0, hx', hx'']
    have hd2 := hd.neg.cexp
    convert hd2 using 1
    · funext t; first | rfl | congr 2
    · simp [hs0, hx'']
  have hmem : ∀ᶠ t in nhds (0 : ℂ), Φ.sec τ (t • Pi.single ν 1) ∈ Φ.T := by
    have hc : ContinuousAt (fun t : ℂ => Φ.sec τ (t • Pi.single ν 1)) 0 :=
      hsa.continuousAt.comp_of_eq (f := fun t : ℂ => t • (Pi.single ν 1 : Fin n → ℂ)) (by fun_prop) (by simp)
    exact hc.preimage_mem_nhds (h.dom.1.mem_nhds (by simpa [hs0] using hτ))
  have hev : (fun t : ℂ => Φ.Ψ i (x + x') (Φ.sec τ (t • Pi.single ν 1)) 0) =ᶠ[nhds 0]
      fun t => exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * (exp (-((Φ.η (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') ⬝ᵥ
        ((1 / 2 : ℂ) • Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x'))) *
        Φ.Ψ i x (Φ.sec τ (t • Pi.single ν 1)) (Φ.P (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x')) := by
    filter_upwards [hmem] with t ht
    rw [flatTheta_add_shift h i ht x x' 0]
    simp only [add_zero]
  have hLHS : HasDerivAt (fun t : ℂ => Φ.Ψ i (x + x') (Φ.sec τ (t • Pi.single ν 1)) 0)
      (partialDerivAt ν (fun ξ => Φ.Ψ i (x + x') (Φ.sec τ ξ) 0) 0) 0 := by
    have ha : AnalyticAt ℂ (fun ξ => Φ.Ψ i (x + x') (Φ.sec τ ξ) 0) 0 :=
      (analyticAt_flatTheta_section h hτ i (x + x') 0).comp_of_eq (f := fun ξ : Fin n → ℂ => (ξ, (0 : Fin g → ℂ)))
        (analyticAt_id.prod analyticAt_const) rfl
    exact hasDerivAt_coord_line_partialDeriv ν ha.differentiableAt
  have huniq := hLHS.unique (((hE.mul hW).const_mul (exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')))).congr_of_eventuallyEq hev)
  rw [hh τ hτ (x + x')] at huniq
  have hΨτ : Φ.Ψ i (x + x') τ = fun w => exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * Φ.Ψ i x τ (z + w) := by
    funext w
    rw [flatTheta_add_shift h i hτ x x' w, hx', hx'']
    simp
  have hpd : ∀ k k' : Fin g, pd k (pd k' (fun w => exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * Φ.Ψ i x τ (z + w))) 0 =
      exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * pd k (pd k' (Φ.Ψ i x τ)) z := by
    intro k k'
    rw [partialDeriv_const_mul_shift, partialDeriv_const_mul_shift]
    simp only [add_zero]
  rw [hΨτ] at huniq
  simp only [hpd, zero_smul, hs0, hx', hx'', zero_dotProduct, neg_zero, exp_zero, one_mul, add_zero] at huniq
  have S1 : ∑ s : Fin g × Fin g, (C (Fin.castAdd g s.1) (Fin.castAdd g s.2)).1 τ * (z s.2 * pd s.1 (Φ.Ψ i x τ) z) =
      ∑ k, periodTermDerivative C τ z k * pd k (Φ.Ψ i x τ) z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [periodTermDerivative, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  have S2 : (1 / 2 : ℂ) * ∑ s : Fin g × Fin g, (C (Fin.natAdd g s.1) (Fin.castAdd g s.2)).1 τ *
      (z s.1 * (z s.2 * Φ.Ψ i x τ z)) = (∑ k, etaTermDerivative C τ z k * ((1 / 2 : ℂ) * z k)) * Φ.Ψ i x τ z := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [etaTermDerivative, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  have S3 : ∑ s, (α s).1 τ * (exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * pd s.1 (pd s.2 (Φ.Ψ i x τ)) z) =
      exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) * ∑ s, (α s).1 τ * pd s.1 (pd s.2 (Φ.Ψ i x τ)) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [S3] at huniq
  rw [S1, S2]
  apply mul_left_cancel₀ (exp_ne_zero (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')))
  linear_combination (-1 : ℂ) * huniq

end MumfordTateTateForms.LG
