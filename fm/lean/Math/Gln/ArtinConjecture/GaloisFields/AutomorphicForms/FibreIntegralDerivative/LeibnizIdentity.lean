import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.ArgumentRemoval
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def cG (m : ℕ) (j : X.ι) : ℂ := (-1 : ℂ) ^ (Fintype.card X.ι) * (-1 : ℂ) ^ ((Fintype.equivFin X.ι j : ℕ)) *
  (((Fintype.card X.ι).factorial * m.factorial : ℕ) : ℂ)⁻¹

def VectorsWithOneRemoved {m : ℕ} (v : Fin (m + 1) → X.H) (j : X.ι) : Fin (Fintype.card X.ι + m) → X.H × X.H :=
  @Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) (Fin.castAdd (m + 1) (Fintype.equivFin X.ι j)) (AppendedPairVectors X v)

theorem leib_sum (s : ℂ) {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    {x x' : X.H} (hz : (x, x') ∈ X.cone ×ˢ X.cone) (v : Fin (m + 1) → X.H) (b : X.δ) :
    ((Fintype.card X.ι : ℂ) + 1) * ((m : ℂ) + 1) * ∑ k : Fin (Fintype.card X.ι + m + 1), (-1 : ℤ) ^ (k : ℕ) •
      fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z (@Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) k (AppendedPairVectors X v)))
        (x, x') (AppendedPairVectors X v k) =
    ((Fintype.card X.ι : ℂ) + 1) * ((-1) ^ (Fintype.card X.ι) * KernelWedgeComponent X s (dΩ X Ω) a b (x, x') (AppendedPairVectors X v)) := by
  have L : ∀ c, ((Fintype.card X.ι : ℂ) + 1) * ((m : ℂ) + 1) * ∑ k : Fin (Fintype.card X.ι + m + 1),
      (-1 : ℤ) ^ (k : ℕ) • fderiv ℝ (fun z => signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z) (gf X Ω a c z))
        (@Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) k (AppendedPairVectors X v))) (x, x') (AppendedPairVectors X v k) =
      ((Fintype.card X.ι : ℂ) + 1) * ((-1) ^ (Fintype.card X.ι) *
        signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c (x, x')) (gf X (dΩ X Ω) a c (x, x'))) (AppendedPairVectors X v)) := by
    intro c
    have h := leibniz (ContinuousLinearMap.mul ℝ ℂ) (kf_diff X s b c hz) (differentiableAt_gf X Ω a hΩ c hz)
      (AppendedPairVectors X v : Fin (Fintype.card X.ι + m + 1) → X.H × X.H)
    rw [kf_closed X s b c hz, extDeriv_formComponent X Ω a hΩ c hz, signedPermutationSum_prod_zero_left, mul_zero, zero_add] at h
    exact h
  have hF : ∀ k : Fin (Fintype.card X.ι + m + 1),
      fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z (@Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) k (AppendedPairVectors X v)))
        (x, x') (AppendedPairVectors X v k) = ∑ c, fderiv ℝ (fun z => signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z)
          (gf X Ω a c z)) (@Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) k (AppendedPairVectors X v))) (x, x')
            (AppendedPairVectors X v k) := fun k => fderiv_Sf_eq_sum_fderiv_asum X s Ω a hΩ b hz _ _
  simp only [hF]
  simp only [KernelWedgeComponent]
  simp_rw [Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  exact L c

theorem fderiv_kernelIntegrand_eq (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (w : Fin n → X.H) (b : X.δ) (h : X.H) :
    fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a w x' b) x h =
      (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ *
        fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z (AppendedPairVectors X w)) (x, x') (h, 0) := by
  have hev : (fun y => kernelIntegrand X s (raw X Ω) y a w x' b) =ᶠ[nhds x]
      (fun y => (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ * KernelWedgeComponent X s Ω a b (y, x') (AppendedPairVectors X w)) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    exact kernelIntegrand_eq_kernelWedgeComponent X s Ω a hy hx' w b
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun z => KernelWedgeComponent X s Ω a b z (AppendedPairVectors X w)) (x, x') := differentiableAt_Sf_apply X s Ω a hΩ b ⟨hx, hx'⟩ _
  have hd1 : DifferentiableAt ℝ (fun y => KernelWedgeComponent X s Ω a b (y, x') (AppendedPairVectors X w)) x :=
    DifferentiableAt.comp (g := fun z => KernelWedgeComponent X s Ω a b z (AppendedPairVectors X w)) x hd
      (differentiableAt_id.prodMk (differentiableAt_const x'))
  rw [fderiv_const_mul hd1]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  congr 1
  exact pa1 X hd h

theorem main_id (s : ℂ) {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v : Fin (m + 1) → X.H) (b : X.δ) :
    ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) *
        fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x' b) x (v i) =
      kernelIntegrand X s (raw X (dΩ X Ω)) x a v x' b -
        ∑ j, cG X m j * fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' (X.e j) := by
  have hz : (x, x') ∈ X.cone ×ˢ X.cone := ⟨hx, hx'⟩
  have key := leib_sum X s Ω a hΩ hz v b
  set d := Fintype.card X.ι with hd
  set eι := Fintype.equivFin X.ι with heι
  set cm : ℂ := ((d.factorial * m.factorial : ℕ) : ℂ)⁻¹ with hcm
  set cm' : ℂ := ((d.factorial * (m + 1).factorial : ℕ) : ℂ)⁻¹ with hcm'
  set t : ℂ := (-1 : ℂ) ^ d with ht
  set T := KernelWedgeComponent X s (dΩ X Ω) a b (x, x') (AppendedPairVectors X v) with hT
  set B : Fin d → ℂ := fun r => fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y')
    (@Fin.removeNth (d + m) (fun _ => X.H × X.H) (Fin.castAdd (m + 1) r) (AppendedPairVectors X v))) x' (X.e (eι.symm r)) with hB
  set Dn : Fin (m + 1) → ℂ := fun i => fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z (AppendedPairVectors X (Fin.removeNth i v))) (x, x')
    (v i, 0) with hDn
  set f : Fin (d + m + 1) → ℂ := fun k => (-1 : ℤ) ^ (k : ℕ) • fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z
    (@Fin.removeNth (d + m) (fun _ => X.H × X.H) k (AppendedPairVectors X v))) (x, x') (AppendedPairVectors X v k) with hf
  have hs : (∑ k : Fin (d + m + 1), f k) =
      ∑ r : Fin d, f (Fin.castAdd (m + 1) r) + ∑ i : Fin (m + 1), f (Fin.natAdd d i) :=
    Fin.sum_univ_add (a := d) (b := m + 1) f
  have hc : ∑ r : Fin d, f (Fin.castAdd (m + 1) r) = ∑ r : Fin d, (-1 : ℂ) ^ (r : ℕ) * B r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hf, hB]
    have hv : AppendedPairVectors X v (Fin.castAdd (m + 1) r) = (0, X.e (eι.symm r)) := by simp [AppendedPairVectors, hv, heι]
    rw [hv, ← pa2 X (differentiableAt_Sf_apply X s Ω a hΩ b hz _), zsmul_eq_mul]
    push_cast
    simp
  have hn : ∑ i : Fin (m + 1), f (Fin.natAdd d i) = t * ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) * Dn i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, hDn]
    rw [rem_nat X v i]
    have hv : AppendedPairVectors X v (Fin.natAdd d i) = (v i, 0) := Fin.append_right (hv X) (fun i => (v i, 0)) i
    rw [hv, zsmul_eq_mul, Fin.val_natAdd, pow_add]
    push_cast
    ring
  rw [hs, hc, hn] at key
  have hd0 : ((d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
  have h1 : ((m : ℂ) + 1) * (∑ r : Fin d, (-1 : ℂ) ^ (r : ℕ) * B r + t * ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) * Dn i)
      = t * T := by
    apply mul_left_cancel₀ hd0
    rw [← mul_assoc]
    exact key
  have h2 : cm' * ((m : ℂ) + 1) = cm := by
    simp only [hcm, hcm', Nat.factorial_succ]
    push_cast
    field_simp
  have h3 : t ^ 2 = 1 := by
    simp only [ht]; rw [← pow_mul, mul_comm, pow_mul]; simp
  have hkd := kernelIntegrand_eq_kernelWedgeComponent X s (dΩ X Ω) a hx hx' v b
  have hkig : ∀ i : Fin (m + 1), fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x' b) x (v i) =
      cm * Dn i := fun i => fderiv_kernelIntegrand_eq X s Ω a hΩ hx hx' _ b (v i)
  have hG : ∑ j, cG X m j * fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' (X.e j) =
      t * cm * ∑ r : Fin d, (-1 : ℂ) ^ (r : ℕ) * B r := by
    rw [Finset.mul_sum, ← Equiv.sum_comp eι.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [cG, hB, VectorsWithOneRemoved, heι, Equiv.apply_symm_apply, ht, hcm]
    push_cast
    ring
  rw [hG, hkd]
  simp only [hkig]
  rw [← hT]
  set SB := ∑ r : Fin d, (-1 : ℂ) ^ (r : ℕ) * B r
  set SA := ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) * Dn i
  have hSA : ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) * (cm * Dn i) = cm * SA := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hSA]
  linear_combination (cm' * t) * h1 - (t * SB + t ^ 2 * SA) * h2 + (cm' * T - cm * SA) * h3

end ArtinGaloisProofs.FiberIntegralDerivative
