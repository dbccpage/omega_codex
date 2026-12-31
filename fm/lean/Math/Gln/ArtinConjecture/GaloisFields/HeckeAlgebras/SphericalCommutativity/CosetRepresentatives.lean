import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GelfandTrick
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.SmithNormalForm
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open scoped Classical
open IsDedekindDomain NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetLeftReps

section loc
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)

def IntegralGeneralLinear₄ : Subgroup (GL (Fin n) (v.adicCompletion K)) where
  carrier := {k | (∀ i j, k.val i j ∈ v.adicCompletionIntegers K) ∧ ∀ i j, (k⁻¹).val i j ∈ v.adicCompletionIntegers K}
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (ha.1 i l) (hb.1 l j)
    · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (hb.2 i l) (ha.2 l j)
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

variable {v n}
def transposeGeneralLinear {R : Type} [CommRing R] (g : GL (Fin n) R) : GL (Fin n) R :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

lemma transposeGeneralLinear_val {R : Type} [CommRing R] (g : GL (Fin n) R) : (transposeGeneralLinear g).val = g.valᵀ := rfl

lemma transposeGeneralLinear_inv_val {R : Type} [CommRing R] (g : GL (Fin n) R) : ((transposeGeneralLinear g)⁻¹).val = (g⁻¹).valᵀ := rfl

lemma exists_den (z : GL (Fin n) (v.adicCompletion K)) :
    ∃ c : v.adicCompletion K, c ≠ 0 ∧ ∀ i j, c * z.val i j ∈ v.adicCompletionIntegers K := by
  let e : v.adicCompletion K → v.adicCompletion K := fun x => if x ∈ v.adicCompletionIntegers K then 1 else x⁻¹
  have hx0 : ∀ x, x ∉ v.adicCompletionIntegers K → x ≠ 0 := fun x hx h => hx (h ▸ zero_mem _)
  have he : ∀ x, e x ∈ v.adicCompletionIntegers K := by
    intro x
    simp only [e]
    split_ifs with h
    · exact one_mem _
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h ⊢
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  have he' : ∀ x, e x * x ∈ v.adicCompletionIntegers K := by
    intro x
    simp only [e]
    split_ifs with h
    · rw [one_mul]; exact h
    · rw [inv_mul_cancel₀ (hx0 x h)]; exact one_mem _
  have hne : ∀ x, e x ≠ 0 := by
    intro x; simp only [e]; split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (hx0 x h)
  refine ⟨∏ p : Fin n × Fin n, e (z.val p.1 p.2), Finset.prod_ne_zero_iff.2 fun p _ => hne _, fun i j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j))]
  have : e (z.val i j) * (∏ p ∈ Finset.univ.erase (i, j), e (z.val p.1 p.2)) * z.val i j =
      (∏ p ∈ Finset.univ.erase (i, j), e (z.val p.1 p.2)) * (e (z.val i j) * z.val i j) := by ring
  rw [this]
  exact mul_mem (prod_mem fun p _ => he _) (he' _)

lemma map_subtype_mem_integralGeneralLinear {P : GL (Fin n) (v.adicCompletionIntegers K)} :
    Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).toSubring.subtype P ∈ IntegralGeneralLinear₄ v n := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (P.val i j).2
  · rw [← map_inv]; exact ((P⁻¹).val i j).2

lemma cartan_transpose_mem_doubleCoset₃ (z : GL (Fin n) (v.adicCompletion K)) : ∃ k ∈ IntegralGeneralLinear₄ v n, ∃ k' ∈ IntegralGeneralLinear₄ v n, transposeGeneralLinear z = k * z * k' := by
  obtain ⟨c, hc, hcz⟩ := exists_den z
  let φ : v.adicCompletionIntegers K →+* v.adicCompletion K := (v.adicCompletionIntegers K).toSubring.subtype
  let Z : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun i j => ⟨c * z.val i j, hcz i j⟩
  have hZ : Z.map φ = c • z.val := by ext i j; rfl
  have hinj : Function.Injective Z.mulVec := by
    intro x y hxy
    have h1 : ∀ x : Fin n → v.adicCompletionIntegers K, (fun i => φ (Z.mulVec x i)) = (c • z.val).mulVec (φ ∘ x) := by
      intro x; funext i; rw [RingHom.map_mulVec, hZ]
    have h2 := h1 x
    rw [hxy, h1 y, Matrix.smul_mulVec, Matrix.smul_mulVec] at h2
    have h3 := smul_right_injective _ hc h2.symm
    have h4 := congrArg (fun u => (z⁻¹).val.mulVec u) h3
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h4
    funext i
    exact Subtype.ext (congrFun h4 i)
  obtain ⟨P, Q, d, hPDQ⟩ := exists_smith_normal_form_matrix Z hinj
  let P' := Matrix.GeneralLinearGroup.map φ P
  let Q' := Matrix.GeneralLinearGroup.map φ Q
  have hP' : P' ∈ IntegralGeneralLinear₄ v n := map_subtype_mem_integralGeneralLinear
  have hQ' : Q' ∈ IntegralGeneralLinear₄ v n := map_subtype_mem_integralGeneralLinear
  have hmain : c • z.val = P'.val * Matrix.diagonal (φ ∘ d) * Q'.val := by
    rw [← hZ, hPDQ, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero φ)]
    rfl
  have hτK : ∀ k ∈ IntegralGeneralLinear₄ v n, transposeGeneralLinear k ∈ IntegralGeneralLinear₄ v n := fun k hk => ⟨fun i j => by rw [transposeGeneralLinear_val]; exact hk.1 j i,
    fun i j => by rw [transposeGeneralLinear_inv_val]; exact hk.2 j i⟩
  refine ⟨transposeGeneralLinear Q' * P'⁻¹, mul_mem (hτK _ hQ') (inv_mem hP'), Q'⁻¹ * transposeGeneralLinear P', mul_mem (inv_mem hQ') (hτK _ hP'), ?_⟩
  apply Units.ext
  apply smul_right_injective (Matrix (Fin n) (Fin n) (v.adicCompletion K)) hc
  simp only [Units.val_mul, transposeGeneralLinear_val]
  change c • z.valᵀ = c • (Q'.valᵀ * (P'⁻¹).val * z.val * ((Q'⁻¹).val * P'.valᵀ))
  rw [← Matrix.transpose_smul, hmain]
  have e : c • (Q'.valᵀ * (P'⁻¹).val * z.val * ((Q'⁻¹).val * P'.valᵀ)) =
      Q'.valᵀ * (P'⁻¹).val * (c • z.val) * ((Q'⁻¹).val * P'.valᵀ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, hmain, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]

end loc

section reps
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}

lemma gelfand_groupElement_integralGeneralLinear_transpose : GelfandAntiInvolution (IntegralGeneralLinear₄ v n) transposeGeneralLinear where
  mul a b := Units.ext (by simp only [transposeGeneralLinear_val, Units.val_mul, Matrix.transpose_mul])
  inv a := Units.ext (by simp only [transposeGeneralLinear_val, Matrix.transpose_transpose])
  memK k hk := ⟨fun i j => by rw [transposeGeneralLinear_val]; exact hk.1 j i, fun i j => by rw [transposeGeneralLinear_inv_val]; exact hk.2 j i⟩
  cartanDecomposition₂ := cartan_transpose_mem_doubleCoset₃

lemma isOpen_and_isCompact_KO : IsOpen (IntegralGeneralLinear₄ v n : Set (GL (Fin n) (v.adicCompletion K))) ∧
    IsCompact (IntegralGeneralLinear₄ v n : Set (GL (Fin n) (v.adicCompletion K))) := by
  have hX := ArtinGaloisProofs.LevelSubgroupCompactOpen.mat_pi (N := Fin n) (A := v.adicCompletion K)
    (fun _ _ => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun _ _ => Valued.isOpen_valuationSubring _) (fun _ _ => ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v)
  exact ArtinGaloisProofs.LevelSubgroupCompactOpen.gl_pair hX.1 hX.2 hX.1 hX.2

theorem exists_reps (t0 : GL (Fin n) (v.adicCompletion K)) :
    ∃ R : Finset (GL (Fin n) (v.adicCompletion K)), IsDoubleCosetLeftReps (IntegralGeneralLinear₄ v n) t0 R ∧ ∀ x ∈ R, x * t0⁻¹ ∈ IntegralGeneralLinear₄ v n := by
  let H : Subgroup (IntegralGeneralLinear₄ v n) :=
    { carrier := {k | t0⁻¹ * (k : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n}
      mul_mem' := fun {a b} ha hb => by
        have ha' : t0⁻¹ * (a : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n := ha
        have hb' : t0⁻¹ * (b : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n := hb
        have := mul_mem ha' hb'
        show t0⁻¹ * ((a * b : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n
        rw [Subgroup.coe_mul]
        convert this using 1; group
      one_mem' := by
        show t0⁻¹ * ((1 : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n
        rw [OneMemClass.coe_one, mul_one, inv_mul_cancel]; exact one_mem _
      inv_mem' := fun {a} ha => by
        have ha' : t0⁻¹ * (a : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n := ha
        have := inv_mem ha'
        show t0⁻¹ * ((a⁻¹ : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n
        rw [InvMemClass.coe_inv]
        convert this using 1; group }
  have hoc := isOpen_and_isCompact_KO (v := v) (n := n)
  have hHo : IsOpen (H : Set (IntegralGeneralLinear₄ v n)) :=
    hoc.1.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  haveI : CompactSpace (IntegralGeneralLinear₄ v n) := isCompact_iff_compactSpace.1 hoc.2
  haveI : Finite (IntegralGeneralLinear₄ v n ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  haveI : Fintype (IntegralGeneralLinear₄ v n ⧸ H) := Fintype.ofFinite _
  have hHm : ∀ a : IntegralGeneralLinear₄ v n, a ∈ H ↔ t0⁻¹ * (a : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n := fun _ => Iff.rfl
  refine ⟨Finset.univ.image (fun q : IntegralGeneralLinear₄ v n ⧸ H => ((q.out : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0),
    ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, (q.out).2, 1, one_mem _, by rw [mul_one]⟩
  · rintro y ⟨k, hk, k', hk', rfl⟩
    let q0 : IntegralGeneralLinear₄ v n ⧸ H := ((⟨k, hk⟩ : IntegralGeneralLinear₄ v n) : IntegralGeneralLinear₄ v n ⧸ H)
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul H (⟨k, hk⟩ : IntegralGeneralLinear₄ v n)
    have hq0 : ((q0.out : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) = k * ((h : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) := by
      rw [eh]; rfl
    have h0 : ((q0.out : IntegralGeneralLinear₄ v n) * t0)⁻¹ * (k * t0 * k') ∈ IntegralGeneralLinear₄ v n := by
      rw [hq0]
      have hi : t0⁻¹ * (((h⁻¹ : H) : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0 ∈ IntegralGeneralLinear₄ v n := (hHm _).1 (h⁻¹).2
      have e : (k * ((h : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0)⁻¹ * (k * t0 * k') =
          (t0⁻¹ * (((h⁻¹ : H) : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0) * k' := by
        simp only [InvMemClass.coe_inv]; group
      rw [e]; exact mul_mem hi hk'
    refine ⟨(q0.out : IntegralGeneralLinear₄ v n) * t0, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h0⟩, ?_⟩
    rintro x1 ⟨hx1, hx1'⟩
    obtain ⟨q1, -, rfl⟩ := Finset.mem_image.1 hx1
    have hm := mul_mem h0 (inv_mem hx1')
    have e : ((q0.out : IntegralGeneralLinear₄ v n) * t0)⁻¹ * (k * t0 * k') * (((q1.out : IntegralGeneralLinear₄ v n) * t0)⁻¹ * (k * t0 * k'))⁻¹ =
        t0⁻¹ * (((q0.out)⁻¹ * q1.out : IntegralGeneralLinear₄ v n) : GL (Fin n) (v.adicCompletion K)) * t0 := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
    rw [e] at hm
    have hq : q0 = q1 := by
      rw [← QuotientGroup.out_eq' q0, ← QuotientGroup.out_eq' q1]
      exact QuotientGroup.eq.2 ((hHm _).2 hm)
    rw [hq]
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rw [mul_inv_cancel_right]; exact (q.out).2

end reps
end ArtinGaloisProofs.DoubleCosetLeftReps
