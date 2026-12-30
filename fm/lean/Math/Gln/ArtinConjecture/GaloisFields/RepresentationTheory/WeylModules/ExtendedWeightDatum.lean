import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.OrbitSpanIrreducible
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n : ℕ}

lemma tensorPowerDetRep_lowerTriangular_X {a0 a' : Fin n → ℤ} (W0 : WeylData L n a0) (l : Fin n) (hl : ∀ i, i ≤ l) (m : ℕ)
    (ha' : ∀ i, a' i = a0 i + if i = l then (m : ℤ) else 0) (b : GL (Fin n) L) (hb : ∀ i j, i < j → b.val i j = 0) :
    tensorPowerDetRep L n (W0.m + m) W0.k b (X L m l W0.v) = (∏ i, b.val i i ^ a' i) • X L m l W0.v := by
  rw [tensorPowerDetRep_append_lowerTriangular l hl W0.k b hb, W0.lw b hb, map_smul, smul_smul]
  congr 1
  have hd : ∀ i, b.val i i ≠ 0 := by
    have h := (Matrix.isUnits_det_units b).ne_zero
    rw [Matrix.det_of_lowerTriangular _ (fun i j h => hb i j h), Finset.prod_ne_zero_iff] at h
    exact fun i => h i (Finset.mem_univ i)
  simp only [ha', zpow_add₀ (hd _), Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single l]
  · simp
  · intro i _ hi; simp [hi]
  · simp

def TensorPowerExtendedWeylData {a0 a' : Fin n → ℤ} (W0 : WeylData L n a0) (W1 : WeylData L n a') (c : L →+* L) (hc : ∀ x, c (c x) = x)
    (hp : Pos c) (l : Fin n) (hl : ∀ i, i ≤ l) (m : ℕ) (ha' : ∀ i, a' i = a0 i + if i = l then (m : ℤ) else 0) :
    WeylData L n a' where
  m := W0.m + m
  k := W0.k
  S := GLOrbitSpan W0.k (X L m l W0.v)
  rat := by
    obtain ⟨vq, μ, hμ, hq, hv⟩ := rat_low W0
    exact OS_eq_span_inter_rational W0.k _ (X L m l vq) μ hμ (Rt_X_of_Rt l hq) (by rw [hv, map_smul])
  stab := tensorPowerDetRep_mem_OS W0.k _
  irr := eq_bot_or_eq_glOrbitSpan_of_stable c hc hp W1 ⟨W0.m + m, W0.k, a', X L m l W0.v, tensorPowerDetRep_lowerTriangular_X W0 l hl m ha'⟩ rfl (X_ne l W0.ne)
  v := X L m l W0.v
  vS := self_mem_glOrbitSpan _ _
  ne := X_ne l W0.ne
  lw := tensorPowerDetRep_lowerTriangular_X W0 l hl m ha'

def ccB (B : Base) : DworkFamily.St.Ql B.p →+* DworkFamily.St.Ql B.p :=
  (B.iC.symm : ℂ →+* DworkFamily.St.Ql B.p).comp ((starRingEnd ℂ).comp (B.iC : DworkFamily.St.Ql B.p →+* ℂ))

lemma coefficientConj_coefficientConj (B : Base) (x : DworkFamily.St.Ql B.p) : ccB B (ccB B x) = x := by simp [ccB]

lemma coefficientConj_pos (B : Base) : Pos (ccB B) := by
  intro ι _ x h i
  have h' := congrArg (fun z => (B.iC z).re) h
  simp [ccB, Complex.mul_re] at h'
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).1 h' i (Finset.mem_univ i)
  have h1 : B.iC (x i) = 0 :=
    Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; exact h0)
  simpa using h1

variable {B : Base} {D : Datum B}

lemma le_lastIndex (i : Fin D.N) : i ≤ lastIndex₂ D := by
  rw [Fin.le_def]; show i.val ≤ D.N - 1; have := i.isLt; omega

lemma lam_eq (χ : Arith D) (τ : D.F →+* DworkFamily.St.Ql B.p) (i : Fin D.N) :
    (lamOf χ).l τ i = ((B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)) + if i = lastIndex₂ D then (χ.m τ : ℤ) else 0 := by
  simp only [lamOf, basic]
  congr 1
  have : (i.val + 1 = D.N) ↔ i = lastIndex₂ D := by
    rw [Fin.ext_iff]; show _ ↔ i.val = D.N - 1; have := i.isLt; omega
  simp only [this]

lemma lam_zero (χ : Arith D) (τ : D.F →+* DworkFamily.St.Ql B.p) (h : χ.m τ = 0) :
    WeylData (DworkFamily.St.Ql B.p) D.N (fun i : Fin D.N => (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)) =
      WeylData (DworkFamily.St.Ql B.p) D.N ((lamOf χ).l τ) := by
  congr 1; funext i; rw [lam_eq, h]; simp

def pinnedWeightFamily (W0 : BasicWeightData D) (χ : Arith D) : LowestWeightDataChoice D (lamOf χ) := fun τ =>
  if h : χ.m τ = 0 then cast (lam_zero χ τ h) W0
  else TensorPowerExtendedWeylData W0 (Classical.choice (ArtinGalois.Fam.weylDataExist_holds B.p D.N ((lamOf χ).l τ) ((lamOf χ).mono τ).monotone))
    (ccB B) (coefficientConj_coefficientConj B) (coefficientConj_pos B) (lastIndex₂ D) le_lastIndex (χ.m τ) (lam_eq χ τ)

theorem pinnedWeightFamily_spec (W0 : BasicWeightData D) (χ : Arith D) : IsBuiltFromBasicWeight W0 χ (pinnedWeightFamily W0 χ) := by
  intro τ
  refine ⟨fun h => ?_, fun hpos => ?_⟩
  · have e : pinnedWeightFamily W0 χ τ = cast (lam_zero χ τ h) W0 := dif_pos h
    rw [e]
    exact cast_heq _ _
  · have hne : χ.m τ ≠ 0 := Nat.pos_iff_ne_zero.1 hpos
    have e : pinnedWeightFamily W0 χ τ = TensorPowerExtendedWeylData W0 (Classical.choice (ArtinGalois.Fam.weylDataExist_holds B.p D.N ((lamOf χ).l τ)
        ((lamOf χ).mono τ).monotone)) (ccB B) (coefficientConj_coefficientConj B) (coefficientConj_pos B) (lastIndex₂ D) le_lastIndex (χ.m τ) (lam_eq χ τ) :=
      dif_neg hne
    rw [e]
    refine ⟨rfl, rfl, Fintype.card (Fin W0.m → Fin D.N),
      fun i => ScaledStandardTensorFactors W0.v ((Fintype.equivFin (Fin W0.m → Fin D.N)).symm i), eq_sum_tprod_scaledStandardTensorFactors W0.v, heq_of_eq ?_⟩
    show GLOrbitSpan W0.k (X (DworkFamily.St.Ql B.p) (χ.m τ) (lastIndex₂ D) W0.v) = _
    rw [GLOrbitSpan, sum_tprod_extend_scaledStandardTensorFactors]

end ArtinGaloisProofs.LowestWeightTensorModel
