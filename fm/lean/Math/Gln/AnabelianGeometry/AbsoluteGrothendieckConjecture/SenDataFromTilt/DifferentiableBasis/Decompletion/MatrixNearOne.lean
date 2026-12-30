import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.FixedField

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicFixedSubfield_coe_matrix_mul {J : Type} {A B : J → J → cyclotomicFixedSubfield (p := p)} (hA : isNullColMatrix A)
    (hB : isNullColMatrix B) (j j' : J) :
    ((tsumMatrixMul A B j j' : cyclotomicFixedSubfield (p := p)) : ℂ_[p]) =
      tsumMatrixMul (fun a b => (A a b : ℂ_[p])) (fun a b => (B a b : ℂ_[p])) j j' := by
  have h := (summable_entry_mul_of_isNullColMatrix hA hB j j').hasSum.map (cyclotomicFixedSubfield (p := p)).subtype
    continuous_subtype_val
  simp only [Function.comp_def, map_mul] at h
  exact h.tsum_eq.symm

theorem coe_isMat {J : Type} {A : J → J → cyclotomicFixedSubfield (p := p)} (hA : isNullColMatrix A) :
    isNullColMatrix (fun a b => (A a b : ℂ_[p])) := by
  obtain ⟨C, hC⟩ := hA.1
  refine ⟨⟨C, fun a b => hC a b⟩, fun b => ?_⟩
  have := (continuous_subtype_val.tendsto (0 : cyclotomicFixedSubfield (p := p))).comp (hA.2 b)
  rw [ZeroMemClass.coe_zero] at this
  exact this

theorem cyclotomicFixedSubfield_coe_infiniteIdentityMatrix {J : Type} (a b : J) :
    (((infiniteIdentityMatrix : J → J → cyclotomicFixedSubfield (p := p)) a b : cyclotomicFixedSubfield (p := p)) : ℂ_[p]) =
      (infiniteIdentityMatrix : J → J → ℂ_[p]) a b := by
  classical
  unfold infiniteIdentityMatrix
  split_ifs <;> simp

theorem exists_decompletion_matrix_near_one (hp3 : 3 ≤ p) (hT23 : cyclotomicTateSenProjection p) {J : Type} [Nonempty J]
    (g0 : baseGaloisGroup p) (l : ℕ) (hl : 3 ≤ l) (hlev : ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)))
    (ep : ℝ) (hep0 : 0 ≤ ep) (hep8 : ep < 1 / 8) (M : J → J → ℂ_[p])
    (hMKI : ∀ j j', M j j' ∈ cyclotomicTowerClosure p) (hM : isNullColMatrix M)
    (hMn : matrixSupNorm (M - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (2 * ep - 1)) :
    ∃ X Y : J → J → ℂ_[p], isNullColMatrix X ∧ matrixSupNorm X ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      (∀ j j', X j j' ∈ cyclotomicTowerClosure p) ∧
      isNullColMatrix Y ∧ matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (∀ j j', Y j j' ∈ cyclotomicLevelClosure p l) ∧
      tsumMatrixMul ((infiniteIdentityMatrix : J → J → ℂ_[p]) + X) Y =
        tsumMatrixMul M (fun j j' => g0 • ((infiniteIdentityMatrix : J → J → ℂ_[p]) + X) j j') := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  set c : ℝ := 1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1)) with hc
  set e1 : ℝ := 1 / ((p : ℝ) - 1) with he1
  set C2 : ℝ := (p : ℝ) ^ c with hC2
  set C3 : ℝ := C2 * (p : ℝ) ^ e1 with hC3
  set β : ℝ := (p : ℝ) ^ (2 * ep - 1) with hβ
  have hpl : (9 : ℝ) ≤ (p : ℝ) ^ (l - 1) := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := by gcongr
      _ ≤ (p : ℝ) ^ (l - 1) := pow_le_pow_right₀ hp1.le (by omega)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc18 : c ≤ 1 / 18 := by
    rw [hc]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have he0 : 0 ≤ e1 := by rw [he1]; have : (0 : ℝ) < p - 1 := by linarith
                          positivity
  have he2 : e1 ≤ 1 / 2 := by
    rw [he1]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hC2ge : 1 ≤ C2 := Real.one_le_rpow hp1.le hc0
  have hC3ge : 1 ≤ C3 := one_le_mul_of_one_le_of_one_le hC2ge (Real.one_le_rpow hp1.le he0)
  have hβ0 : 0 ≤ β := by positivity
  have hq : C2 ^ 2 * C3 * β < 1 := by
    have e : C2 ^ 2 * C3 * β = (p : ℝ) ^ (c + c + c + e1 + (2 * ep - 1)) := by
      rw [hC3, hC2, hβ, Real.rpow_add hp0, Real.rpow_add hp0, Real.rpow_add hp0,
        Real.rpow_add hp0]
      ring
    rw [e]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  obtain ⟨R0, hR0a, hR0b, -, hR0d, hR0e⟩ := hT23 l g0 (by omega) hlev
  let S := cyclotomicFixedSubfield (p := p)
  let Rs : S →+ S :=
    { toFun := fun x => ⟨R0 (x : ℂ_[p]), mem_cyclotomicTowerClosure_of_levelClosure (hR0a (x : ℂ_[p]) x.2)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp [map_add]) }
  let Ms : J → J → S := fun j j' => ⟨M j j', hMKI j j'⟩
  have hMs : isNullColMatrix Ms := by
    obtain ⟨C, hC⟩ := hM.1
    refine ⟨⟨C, fun a b => hC a b⟩, fun b => ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hM.2 b
    rw [tendsto_zero_iff_norm_tendsto_zero] at this
    exact this
  have hMsn : matrixSupNorm (Ms - (infiniteIdentityMatrix : J → J → S)) ≤ β := by
    have : matrixSupNorm (Ms - (infiniteIdentityMatrix : J → J → S)) = matrixSupNorm (M - infiniteIdentityMatrix) := by
      unfold matrixSupNorm
      congr 1; funext a; congr 1; funext b
      show ‖(((Ms - (infiniteIdentityMatrix : J → J → S)) a b : S) : ℂ_[p])‖ = _
      rw [Pi.sub_apply, Pi.sub_apply, Subfield.coe_sub, cyclotomicFixedSubfield_coe_infiniteIdentityMatrix]
      rfl
    rw [this]; exact hMn
  obtain ⟨Xs, Ys, hXs, hXsn, -, hYs, hYsm, hrel, hYsn⟩ :=
    weak_decompletion_matrices S J (galoisAutCyclotomicFixed g0) (cyclotomicLevelSubring l) Rs C2 C3 β Ms
      (fun x => norm_baseGaloisGroup_smul p g0 x) (cyclotomicLevelSubring_closed l)
      (fun x => hR0a (x : ℂ_[p]) x.2) (fun x => hR0d (x : ℂ_[p]) x.2)
      (fun x => by
        obtain ⟨V, hVKI, hVe, hVn⟩ := hR0e (x : ℂ_[p]) x.2
        refine ⟨⟨V, hVKI⟩, Subtype.ext ?_, ?_⟩
        · show (x : ℂ_[p]) - R0 x = V - g0 • V
          exact hVe
        · show ‖V‖ ≤ C2 * C3 * ‖(x : ℂ_[p])‖
          rw [hC3, hC2, hc, he1]
          exact hVn)
      hC2ge hC3ge hβ0 hq hMs hMsn
  refine ⟨fun a b => (Xs a b : ℂ_[p]), fun a b => (Ys a b : ℂ_[p]), coe_isMat hXs, ?_,
    fun a b => (Xs a b).2, coe_isMat hYs, ?_, fun a b => hYsm a b, ?_⟩
  · refine (show matrixSupNorm (fun a b => (Xs a b : ℂ_[p])) = matrixSupNorm Xs from rfl) ▸ ?_
    refine hXsn.trans ?_
    have e : C2 * C3 * β = (p : ℝ) ^ (c + c + e1 + (2 * ep - 1)) := by
      rw [hC3, hC2, hβ, Real.rpow_add hp0, Real.rpow_add hp0, Real.rpow_add hp0]
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  · have : matrixSupNorm ((fun a b => (Ys a b : ℂ_[p])) - infiniteIdentityMatrix) =
        matrixSupNorm (Ys - (infiniteIdentityMatrix : J → J → S)) := by
      unfold matrixSupNorm
      congr 1; funext a; congr 1; funext b
      show ‖(Ys a b : ℂ_[p]) - (infiniteIdentityMatrix : J → J → ℂ_[p]) a b‖ =
        ‖((Ys - (infiniteIdentityMatrix : J → J → S)) a b : S)‖
      rw [Pi.sub_apply, ← cyclotomicFixedSubfield_coe_infiniteIdentityMatrix (p := p) a b]
      rfl
    rw [this]
    refine hYsn.trans ?_
    have e : C2 * β = (p : ℝ) ^ (c + (2 * ep - 1)) := by
      rw [hC2, hβ, Real.rpow_add hp0]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  · have hXc1 : ((infiniteIdentityMatrix : J → J → ℂ_[p]) + fun a b => (Xs a b : ℂ_[p])) =
        fun a b => ((((infiniteIdentityMatrix : J → J → S) + Xs) a b : S) : ℂ_[p]) := by
      funext a b
      show (infiniteIdentityMatrix : J → J → ℂ_[p]) a b + (Xs a b : ℂ_[p]) =
        ((((infiniteIdentityMatrix : J → J → S) a b + Xs a b) : S) : ℂ_[p])
      rw [Subfield.coe_add, cyclotomicFixedSubfield_coe_infiniteIdentityMatrix]
    have hX1 : isNullColMatrix ((infiniteIdentityMatrix : J → J → S) + Xs) := isMat_add isMat_one hXs
    have hγ : isNullColMatrix (fun i j => galoisAutCyclotomicFixed g0 (((infiniteIdentityMatrix : J → J → S) + Xs) i j)) :=
      isRectCzeroMatrix_map (galoisAutCyclotomicFixed g0).toRingHom (fun x => norm_baseGaloisGroup_smul p g0 x) hX1
    funext a b
    rw [hXc1]
    have h1 := cyclotomicFixedSubfield_coe_matrix_mul hX1 hYs a b
    have h2 := cyclotomicFixedSubfield_coe_matrix_mul hMs hγ a b
    rw [hrel] at h1
    rw [← h1, h2]
    rfl

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
