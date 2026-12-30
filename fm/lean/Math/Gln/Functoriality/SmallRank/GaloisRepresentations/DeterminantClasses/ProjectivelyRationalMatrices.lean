import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.MetabelianGroupStep
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R

section cls
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma exists_ne (hn : 0 < n) (M : GL (Fin n) K) : ∃ i j, M.val i j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have e : M.val = 0 := Matrix.ext fun i j => h i j
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [e, Matrix.det_zero] at hd
  exact not_isUnit_zero hd

omit [Fact p.Prime] [CharP K p] in
lemma ratio (hn : 0 < n) {M : GL (Fin n) K} {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h2 : C.Fix (p ^ f) ((ν : K) • M.val)) : ((ν / μ : Kˣ) : K) ^ (p ^ f) = ((ν / μ : Kˣ) : K) := by
  obtain ⟨i, j, hij⟩ := exists_ne hn M
  have a := h1 i j
  have b := h2 i j
  simp only [Matrix.smul_apply, smul_eq_mul] at a b
  have hν : (ν : K) = ((ν / μ : Kˣ) : K) * μ := by
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ μ.ne_zero]
  rw [hν, mul_assoc, mul_pow, a] at b
  exact mul_right_cancel₀ (mul_ne_zero μ.ne_zero hij) b

omit [Fact p.Prime] [CharP K p] in
lemma pow_q1 {r : K} (hr : r ≠ 0) (h : r ^ (p ^ f) = r) (hp : 0 < p) : r ^ (p ^ f - 1) = 1 := by
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp
  have : r ^ (p ^ f - 1) * r = 1 * r := by rw [← pow_succ, Nat.sub_add_cancel q1, h, one_mul]
  exact mul_right_cancel₀ hr this

variable (p f) in
def cv (M : GL (Fin n) K) : K :=
  if h : ∃ μ : Kˣ, C.Fix (p ^ f) ((μ : K) • M.val) then
    (((Classical.choose h : Kˣ) : K) • M.val).det ^ ((p ^ f - 1) / n) else 1

lemma det_smul_ne {M : GL (Fin n) K} (μ : Kˣ) : ((μ : K) • M.val).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero

omit [CharP K p] in
theorem detClass_eq_det_pow (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f M = ((μ : K) • M.val).det ^ ((p ^ f - 1) / n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ex : ∃ μ : Kˣ, C.Fix (p ^ f) ((μ : K) • M.val) := ⟨μ, h⟩
  unfold cv
  rw [dif_pos ex]
  set μ0 := Classical.choose ex
  have h0 : C.Fix (p ^ f) ((μ0 : K) • M.val) := Classical.choose_spec ex
  have hr := ratio hn h h0
  have e : (μ0 : K) • M.val = ((μ0 / μ : Kˣ) : K) • ((μ : K) • M.val) := by
    rw [smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ μ.ne_zero]
  rw [e, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdv,
    pow_q1 (Units.ne_zero _) hr hp, one_mul]

omit [CharP K p] in
theorem cv_pow_eq_one (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ} [CharP K p]
    (h : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f M ^ n = 1 := by
  rw [detClass_eq_det_pow hn hdv h, ← pow_mul, mul_comm, Nat.mul_div_cancel' hdv]
  exact pow_q1 (det_smul_ne μ) (fix_det h) (Fact.out : p.Prime).pos

omit [CharP K p] in
theorem detClass_mul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M N : GL (Fin n) K} {μ ν : Kˣ} [CharP K p]
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) (h2 : C.Fix (p ^ f) ((ν : K) • N.val)) :
    cv p f (M * N) = cv p f M * cv p f N := by
  have e : ((μ * ν : Kˣ) : K) • (M * N).val = ((μ : K) • M.val) * ((ν : K) • N.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h3 : C.Fix (p ^ f) (((μ * ν : Kˣ) : K) • (M * N).val) := by rw [e]; exact fix_mul h1 h2
  rw [detClass_eq_det_pow hn hdv h1, detClass_eq_det_pow hn hdv h2, detClass_eq_det_pow hn hdv h3, e, Matrix.det_mul, mul_pow]

omit [CharP K p] in
theorem detClass_inv (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ} [CharP K p]
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f M⁻¹ = (cv p f M)⁻¹ := by
  obtain ⟨M', hM'⟩ := D.gl_smul μ M
  have hi : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have h2 : C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • M⁻¹.val) := by
    rw [← hi]; exact fix_inv M' (by rw [hM']; exact h1)
  have one := detClass_mul hn hdv h1 h2
  rw [mul_inv_cancel] at one
  have c1 : cv p f (1 : GL (Fin n) K) = 1 := by
    rw [detClass_eq_det_pow hn hdv (μ := 1) (by simpa using (fix_one : C.Fix (p ^ f) (1 : Matrix (Fin n) (Fin n) K)))]
    simp
  rw [c1] at one
  have hne : cv p f M ≠ 0 := by
    rw [detClass_eq_det_pow hn hdv h1]; exact pow_ne_zero _ (det_smul_ne μ)
  exact (eq_inv_of_mul_eq_one_right one.symm)

omit [CharP K p] in
theorem detClass_eq_of_smul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M N : GL (Fin n) K} {μ : Kˣ} (c : Kˣ)
    (hN : N.val = (c : K) • M.val) (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f N = cv p f M := by
  have e : ((μ * c⁻¹ : Kˣ) : K) • N.val = (μ : K) • M.val := by
    rw [hN, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have h2 : C.Fix (p ^ f) (((μ * c⁻¹ : Kˣ) : K) • N.val) := by rw [e]; exact h1
  rw [detClass_eq_det_pow hn hdv h1, detClass_eq_det_pow hn hdv h2, e]

omit [CharP K p] in
theorem cv_eq_one_of_pSq (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} (h : PSq (p ^ f) M) :
    cv p f M = 1 := by
  obtain ⟨μ, h1, x, hx, hxn⟩ := h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact det_smul_ne (M := M) μ (by rw [← hxn, zero_pow hn.ne'])
  rw [detClass_eq_det_pow hn hdv h1, ← hxn, ← pow_mul, Nat.mul_div_cancel' hdv]
  exact pow_q1 hx0 hx (Fact.out : p.Prime).pos

omit [CharP K p] in
theorem pSq_of_cv_eq_one [IsAlgClosed K] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) (h : cv p f M = 1) : PSq (p ^ f) M := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (((μ : K) • M.val).det) hn
  refine ⟨μ, h1, x, ?_, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact det_smul_ne (M := M) μ (by rw [← hx, zero_pow hn.ne'])
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : x ^ (p ^ f - 1) = 1 := by
    rw [← Nat.mul_div_cancel' hdv, pow_mul, hx, ← detClass_eq_det_pow hn hdv h1, h]
  calc x ^ (p ^ f) = x ^ (p ^ f - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel q1]
    _ = x := by rw [e, one_mul]

omit [Fact p.Prime] [CharP K p] in
theorem exists_fixed_pow_eq_of_pow_eq_one [IsAlgClosed K] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (hq : 1 < p ^ f) {t : K} (ht : t ^ n = 1) :
    ∃ w : K, w ≠ 0 ∧ w ^ (p ^ f) = w ∧ w ^ ((p ^ f - 1) / n) = t := by
  have hm : 0 < (p ^ f - 1) / n := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hn
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq t hm
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at ht; exact zero_ne_one ht
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hw; exact ht0 hw.symm
  refine ⟨w, hw0, ?_, hw⟩
  have e : w ^ (p ^ f - 1) = 1 := by
    rw [← Nat.div_mul_cancel hdv, pow_mul, hw, ht]
  calc w ^ (p ^ f) = w ^ (p ^ f - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ = w := by rw [e, one_mul]
end cls
end DworkFamily.Q.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant PolarisedDeformation DworkFamily DworkFamily.F

section cls2
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma fix_inv_smul {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) :
    C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • M⁻¹.val) := by
  obtain ⟨M', hM'⟩ := D.gl_smul μ M
  have hi : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rw [← hi]; exact fix_inv M' (by rw [hM']; exact h1)

lemma fix_inv_smul_transposeInverse {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) :
    C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • (InverseTransposeHom₅ n K M).val) := by
  have h2 := fix_inv_smul h1
  intro i j
  rw [TH_val]
  simpa [Matrix.smul_apply, Matrix.transpose_apply] using h2 j i

theorem cv_TH_eq_inv (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f (InverseTransposeHom₅ n K M) = (cv p f M)⁻¹ := by
  rw [← detClass_inv hn hdv h1, detClass_eq_det_pow hn hdv (fix_inv_smul_transposeInverse h1), detClass_eq_det_pow hn hdv (fix_inv_smul h1), TH_val,
    ← Matrix.transpose_smul, Matrix.det_transpose]

omit [CharP K p] in
theorem cv_eq_det_pow_of_fix (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} (h : C.Fix (p ^ f) M.val) :
    cv p f M = M.val.det ^ ((p ^ f - 1) / n) := by
  rw [detClass_eq_det_pow hn hdv (μ := 1) (by simpa using h)]
  simp

def dg (hn : 0 < n) (w : Kˣ) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => if i = ⟨0, hn⟩ then (w : K) else 1) (by
    rw [Matrix.det_diagonal, Finset.prod_ite_eq']
    simp)

omit [Fact p.Prime] [CharP K p] in
lemma cornerDiagonal_val (hn : 0 < n) (w : Kˣ) :
    (dg hn w).val = Matrix.diagonal fun i => if i = (⟨0, hn⟩ : Fin n) then (w : K) else 1 := rfl

omit [Fact p.Prime] [CharP K p] in
lemma det_cornerDiagonal (hn : 0 < n) (w : Kˣ) : (dg hn w).val.det = w := by
  rw [cornerDiagonal_val, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

omit [CharP K p] in
lemma cornerDiagonal_frobenius_fixed (hn : 0 < n) (w : Kˣ) (hw : (w : K) ^ (p ^ f) = w) : C.Fix (p ^ f) (dg hn w).val := by
  intro i j
  rw [cornerDiagonal_val, Matrix.diagonal_apply]
  split_ifs <;> simp [hw, (Fact.out : p.Prime).ne_zero]
end cls2
end DworkFamily.Q.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant PolarisedDeformation DworkFamily DworkFamily.F

section pr
variable {n : ℕ} {K : Type} [Field K] {L : Fld} {S : Sg (kp L)}

theorem polarisation_mul_eq_smul (A : PolarisedRepWithAdjoint S L n K) (hn : 0 < n) {h t : FunctionFieldGaloisGroup (kp L)} (hh : S.σ h ∉ Gal L) (ht : S.σ t ∈ Gal L) :
    ∃ c : Kˣ, (A.J (h * t)).val = (c : K) • (A.J h * InverseTransposeHom₅ n K (A.ρ t)).val := by
  have hht : S.σ (h * t) ∉ Gal L := fun e => hh (by
    have := (Gal L).mul_mem e ((Gal L).inv_mem ht)
    simpa [map_mul] using this)
  have e1 : ⇑(A.Ad (h * t)) = ⇑(A.Ad h) ∘ ⇑(A.Ad t) := by rw [map_mul, Equiv.Perm.coe_mul]
  rw [A.adjoint_eq_outer _ hht, A.adjoint_eq_outer _ hh, A.adi _ ht, C.InnerOuterScalars.out_comp_inn] at e1
  exact (C.scale₃ n K 1 1 (A.J (h * t)) (A.J h * InverseTransposeHom₅ n K (A.ρ t)) hn).2.1 e1

variable {p f : ℕ} [Fact p.Prime] [CharP K p]

lemma fix_mul_smul {M N : GL (Fin n) K} {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h2 : C.Fix (p ^ f) ((ν : K) • N.val)) : C.Fix (p ^ f) (((μ * ν : Kˣ) : K) • (M * N).val) := by
  have e : ((μ * ν : Kˣ) : K) • (M * N).val = ((μ : K) • M.val) * ((ν : K) • N.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e]; exact fix_mul h1 h2

theorem cv_J_mul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (A : PolarisedRepWithAdjoint S L n K) {h t : FunctionFieldGaloisGroup (kp L)} (hh : S.σ h ∉ Gal L)
    (ht : S.σ t ∈ Gal L) {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • (A.J h).val))
    (h2 : C.Fix (p ^ f) ((ν : K) • (A.ρ t).val)) :
    cv p f (A.J (h * t)) = cv p f (A.J h) * (cv p f (A.ρ t))⁻¹ := by
  obtain ⟨c, hc⟩ := polarisation_mul_eq_smul A hn hh ht
  rw [detClass_eq_of_smul hn hdv c hc (fix_mul_smul h1 (fix_inv_smul_transposeInverse h2)), detClass_mul hn hdv h1 (fix_inv_smul_transposeInverse h2), cv_TH_eq_inv hn hdv h2]
end pr

section conj
variable {n : ℕ} {K : Type} [Field K] {L : Fld} {S : Sg (kp L)}

theorem pol_gl (lam : Kˣ) (y x J : GL (Fin n) K) :
    y.val = (lam : K) • (J.val * ((x⁻¹).val)ᵀ * J⁻¹.val) ↔ sc n K lam⁻¹ * y = J * InverseTransposeHom₅ n K x * J⁻¹ := by
  rw [← pol_iff]
  constructor
  · intro h
    rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · intro h
    rw [← h, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

theorem exists_conj_polarisedRep (prx : PolarisedRepConstruction) (cm : CM (kp L) L) (A : PolarisedRepWithAdjoint S L n K) (W : GL (Fin n) K)
    (irr : ∀ M : Mat n K, (∀ g, S.σ g ∈ Gal L → M * (A.ρ g).val = (A.ρ g).val * M) → ∃ a : K, M = a • 1) :
    ∃ B : PolarisedRepWithAdjoint S L n K, (∀ h, B.ρ h = W * A.ρ h * W⁻¹) ∧ B.lam = A.lam ∧
      ∀ h, B.J h = W * A.J h * (InverseTransposeHom₅ n K W)⁻¹ := by
  obtain ⟨B, h1, h2, h3⟩ := prx L S n K (fun h => W * A.ρ h * W⁻¹) A.lam
    (fun h => W * A.J h * (InverseTransposeHom₅ n K W)⁻¹) cm
    (fun a b ha hb => by
      show W * A.ρ (a * b) * W⁻¹ = W * A.ρ a * W⁻¹ * (W * A.ρ b * W⁻¹)
      rw [A.mul a b ha hb]; group)
    A.lmul A.lcj
    (fun s g hs hg => by
      have E := (pol_gl _ _ _ _).1 (A.pol s g hs hg)
      refine (pol_gl _ _ _ _).2 ?_
      have hsc := sc_central (n := n) (K := K) (A.lam g)⁻¹ W
      calc sc n K (A.lam g)⁻¹ * (W * A.ρ (s * g * s⁻¹) * W⁻¹)
          = W * (sc n K (A.lam g)⁻¹ * A.ρ (s * g * s⁻¹)) * W⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, hsc]; group
        _ = _ := by rw [E]; simp only [map_mul, map_inv]; group)
    (fun M hM => by
      have hWi : (W⁻¹).val * W.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hWi' : W.val * (W⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      obtain ⟨a, ha⟩ := irr ((W⁻¹).val * M * W.val) fun g hg => by
        have e := hM g hg
        simp only [Units.val_mul] at e
        calc (W⁻¹).val * M * W.val * (A.ρ g).val
            = (W⁻¹).val * (M * (W.val * (A.ρ g).val * (W⁻¹).val)) * W.val := by
              simp only [Matrix.mul_assoc, hWi, Matrix.mul_one]
          _ = (W⁻¹).val * (W.val * (A.ρ g).val * (W⁻¹).val * M) * W.val := by rw [e]
          _ = (A.ρ g).val * ((W⁻¹).val * M * W.val) := by
              simp only [← Matrix.mul_assoc, hWi, Matrix.one_mul]
      refine ⟨a, ?_⟩
      calc M = W.val * ((W⁻¹).val * M * W.val) * (W⁻¹).val := by
            simp only [← Matrix.mul_assoc, hWi', Matrix.one_mul]
            simp only [Matrix.mul_assoc, hWi', Matrix.mul_one]
        _ = a • 1 := by rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hWi'])
  exact ⟨B, fun h => by rw [h1], h2, fun h => by rw [h3]⟩

theorem isTransportedFamily_conj {q : ℕ} [Fact q.Prime] {A B : PolarisedRepWithAdjoint S L n (kl q)} {N : ℕ} {c : Qb} {R : Qb → Qb → Rep n (Ol q)}
    {om : G →* (kl q)ˣ} (W : GL (Fin n) (kl q)) (hB : ∀ h, B.ρ h = W * A.ρ h * W⁻¹) (hl : B.lam = A.lam)
    (tf : IsTransportedFamily A N c R om) : IsTransportedFamily B N c R om where
  opn := by
    obtain ⟨T, hT⟩ := tf.opn
    exact ⟨T, fun h hh => by
      obtain ⟨a, b, e⟩ := hT h hh
      exact ⟨a, by rw [hB, b]; group, by rw [hl, e]⟩⟩
  spc := by
    intro a pl k ha fk hLk hak
    obtain ⟨i1, i2, X, hX⟩ := tf.spc a pl k ha fk hLk hak
    exact ⟨i1, i2, W * X, fun g hg hk => by rw [hB, hX g hg hk]; group⟩
  lamD := fun a pl ha g hg hgL => by rw [hl]; exact tf.lamD a pl ha g hg hgL
end conj
end DworkFamily.Q.R
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.Q.R
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr

section gr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}

structure GoursatRationalStructure {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (q : ℕ) (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational q (Ap.ρ h)
  projFixedOutside : ∀ h, S.σ h ∉ Gal L → IsProjRational q (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), PSq q M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂

def ConjugateByGeometricDetClass {p : ℕ} [Fact p.Prime] (f : ℕ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix (p ^ f) Z.val ∧ (∃ k, S.σ k = 1 ∧ cv p f Z = cv p f (A.ρ k)) ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end gr

section cvk
variable {L : Fld} {S : Sg (kp L)} {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

theorem rho_one (A : PolarisedRepWithAdjoint S L n K) : A.ρ 1 = 1 := by
  have one : S.σ 1 ∈ Gal L := by rw [map_one]; exact (Gal L).one_mem
  have h := A.mul 1 1 one one
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem detClass_one (hn : 0 < n) (hdv : n ∣ p ^ f - 1) : cv p f (1 : GL (Fin n) K) = 1 := by
  rw [cv_eq_det_pow_of_fix hn hdv (by simpa using (fix_one : C.Fix (p ^ f) (1 : Matrix (Fin n) (Fin n) K)))]
  simp

theorem cv_rho_pow (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (A : PolarisedRepWithAdjoint S L n K)
    (rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h)) {k : FunctionFieldGaloisGroup (kp L)} (hk : S.σ k = 1) (j : ℕ) :
    cv p f (A.ρ (k ^ j)) = cv p f (A.ρ k) ^ j := by
  have mem : ∀ i : ℕ, S.σ (k ^ i) ∈ Gal L := fun i => by rw [map_pow, hk, one_pow]; exact (Gal L).one_mem
  induction j with
  | zero => rw [pow_zero, pow_zero, rho_one, detClass_one hn hdv]
  | succ j ih =>
    obtain ⟨μ, hμ⟩ := rat _ (mem j)
    obtain ⟨ν, hν⟩ := rat _ (mem 1)
    rw [pow_one] at hν
    rw [pow_succ, A.mul _ _ (mem j) (by simpa using mem 1), detClass_mul hn hdv hμ hν, ih, pow_succ]
theorem rho_inv (A : PolarisedRepWithAdjoint S L n K) {k : FunctionFieldGaloisGroup (kp L)} (hk : S.σ k ∈ Gal L) : A.ρ k⁻¹ = (A.ρ k)⁻¹ := by
  have hk' : S.σ k⁻¹ ∈ Gal L := by rw [map_inv]; exact (Gal L).inv_mem hk
  have h := A.mul k⁻¹ k hk' hk
  rw [inv_mul_cancel, rho_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

omit [CharP K p] in
theorem detClassTrivial_conj {W M : GL (Fin n) K} [CharP K p] (hW : C.Fix (p ^ f) W.val) (h : PSq (p ^ f) M) :
    PSq (p ^ f) (W * M * W⁻¹) := by
  obtain ⟨μ, hμ, x, hx, hxn⟩ := h
  have e : (μ : K) • (W * M * W⁻¹).val = W.val * ((μ : K) • M.val) * W⁻¹.val := by
    simp only [Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨μ, by rw [e]; exact fix_mul (fix_mul hW hμ) (fix_inv W hW), x, hx, ?_⟩
  rw [e, hxn, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
end cvk

section key
variable {L : Fld} {S : Sg (kp L)} {n p f : ℕ} [Fact p.Prime]

theorem exists_geometric_adjoint_eq_inner {l : ℕ} [Fact l.Prime] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {Ap : PolarisedRepWithAdjoint S L n (kl p)}
    {Al : PolarisedRepWithAdjoint S L n (kl l)} (hG : GoursatRationalStructure (p ^ f) Ap Al) (M : GL (Fin n) (kl p)) {μ : (kl p)ˣ}
    (hM : C.Fix (p ^ f) ((μ : kl p) • M.val)) (k : FunctionFieldGaloisGroup (kp L)) (hk : S.σ k = 1)
    (hc : cv p f M = cv p f (Ap.ρ k)) : ∃ k', S.σ k' = 1 ∧ ⇑(Ap.Ad k') = C.inn M.val := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
  obtain ⟨ν, hν⟩ := hG.rat k hkL
  have h2 := fix_mul_smul hM (fix_inv_smul hν)
  have hc1 : cv p f (M * (Ap.ρ k)⁻¹) = 1 := by
    rw [detClass_mul hn hdv hM (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel₀]
    rw [detClass_eq_det_pow hn hdv hν]; exact pow_ne_zero _ (det_smul_ne ν)
  obtain ⟨k₁, hk₁, e₁⟩ := hG.sur _ (pSq_of_cv_eq_one hn hdv h2 hc1)
  refine ⟨k₁ * k, by rw [map_mul, hk₁, hk, one_mul], ?_⟩
  rw [map_mul, Equiv.Perm.coe_mul, e₁, Ap.adi k hkL, H.inn_comp_inn, inv_mul_cancel_right]

theorem exists_simultaneous_adjoint_conj {l : ℕ} [Fact l.Prime] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (Ap Bp : PolarisedRepWithAdjoint S L n (kl p))
    (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (hG : GoursatRationalStructure (p ^ f) Ap Al)
    (hr : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Bp.ρ h))
    (hj : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (Bp.J h)) (hB : ∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → Bl.Ad h = Al.Ad h')
    (cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.ρ h) = cv p f (Ap.ρ k) * cv p f (Bp.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.J h) = cv p f (Ap.ρ k) * cv p f (Bp.J h)) :
    (∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h ∧ Al.Ad h = Al.Ad k * Bl.Ad h) ∧
    ∀ Hs, ConjugateByGeometricDetClass f Ap Bp p0 Hs → ∃ k, S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have ne : ∀ (M : GL (Fin n) (kl p)) (μ : (kl p)ˣ), C.Fix (p ^ f) ((μ : kl p) • M.val) → cv p f M ≠ 0 :=
    fun M μ h => by rw [detClass_eq_det_pow hn hdv h]; exact pow_ne_zero _ (det_smul_ne μ)
  have step : ∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h := by
    intro h
    by_cases hi : S.σ h ∈ Gal L
    · obtain ⟨μ, hμ⟩ := hG.rat h hi
      obtain ⟨ν, hν⟩ := hr h hi
      obtain ⟨k₀, hk₀, hc⟩ := cρ h hi
      obtain ⟨k, hk, hA⟩ := exists_geometric_adjoint_eq_inner hn hdv hG (Ap.ρ h * (Bp.ρ h)⁻¹) (fix_mul_smul hμ (fix_inv_smul hν)) k₀ hk₀
        (by rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel_right₀ (ne _ _ hν)])
      refine ⟨k, hk, Equiv.ext fun x => ?_⟩
      have e := C.InnerOuterScalars.innerConj_mul_eq_comp (Ap.ρ h * (Bp.ρ h)⁻¹) (Bp.ρ h)
      rw [inv_mul_cancel_right] at e
      have e2 := congrFun e x
      rw [Equiv.Perm.mul_apply, Ap.adi h hi |> fun t => congrFun t x, hA, Bp.adi h hi]
      exact e2
    · obtain ⟨μ, hμ⟩ := hG.projFixedOutside h hi
      obtain ⟨ν, hν⟩ := hj h hi
      obtain ⟨k₀, hk₀, hc⟩ := cJ h hi
      obtain ⟨k, hk, hA⟩ := exists_geometric_adjoint_eq_inner hn hdv hG (Ap.J h * (Bp.J h)⁻¹) (fix_mul_smul hμ (fix_inv_smul hν)) k₀ hk₀
        (by rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel_right₀ (ne _ _ hν)])
      refine ⟨k, hk, Equiv.ext fun x => ?_⟩
      have e := C.InnerOuterScalars.innerAut_comp_outerAut (Ap.J h * (Bp.J h)⁻¹) (Bp.J h)
      rw [inv_mul_cancel_right] at e
      have e2 := congrFun e x
      rw [Equiv.Perm.mul_apply, Ap.adjoint_eq_outer h hi |> fun t => congrFun t x, hA, Bp.adjoint_eq_outer h hi]
      exact e2.symm
  refine ⟨fun h => ?_, fun Hs hz => ?_⟩
  · obtain ⟨k₁, hk₁, e₁⟩ := step h
    obtain ⟨h', hst, hσ⟩ := S.lift 0 p0 (S.σ h) (S.mem h) (map_zero _)
    have hk₂ : S.σ (h * h'⁻¹) = 1 := by rw [map_mul, map_inv, hσ, mul_inv_cancel]
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ (h * h'⁻¹) hk₁ hk₂
    refine ⟨k, hk, by rw [ha]; exact e₁, ?_⟩
    rw [hl, hB h h' hst hσ, map_mul, map_inv, inv_mul_cancel_right]
  · obtain ⟨Z, hZf, ⟨k₀, hk₀, hcZ⟩, hZ⟩ := hz
    obtain ⟨k₁, hk₁, e₁⟩ := exists_geometric_adjoint_eq_inner hn hdv hG Z (μ := 1) (by simpa using hZf) k₀ hk₀ hcZ
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ 1 hk₁ (map_one _)
    have hl1 : Al.Ad k = 1 := by rw [hl, map_one]
    refine ⟨k, hk, hl1, fun g hs hm => ⟨Equiv.ext fun x => ?_, ?_⟩⟩
    · have e := congrFun (hZ g hs hm) x
      simp only [Function.comp_apply] at e
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, congrFun e₁]
      rw [congrFun e₁]
      exact e
    · rw [hl1, mul_one, one_mul]
      exact (hB g g hs rfl).symm
end key
end DworkFamily.Q.R
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.Q.R
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem goursat_rational_of_conj {N n u p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (hP : Par N n u) (hf : 0 < f) (hnp : n < p)
    (GR : BigMonodromyGoursatFq Fp Fl (p ^ f)) (Y : GL (Fin n) (kl p)) (hrat : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val)))
    (hsl : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) :
    ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
      (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → GoursatRationalStructure (p ^ f) Ap Al := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.two_le
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ pp.pos
  have hdv : ¬ p ∣ n := fun h => by have := Nat.le_of_dvd n0 h; omega
  intro Ap Al hAp hAl
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := D.innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  · intro h hout
    have key := C.projective_normaliser_SL p (kl p) n f (Ap.J h) hf n2 hdv ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix (p ^ f) B.val := fun i j => fix_inv A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply D.inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  · rintro M ⟨μ, hμ, e, ep, en⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    have e0 : e ≠ 0 := fun h0 => hdet0 (by rw [← en, h0, zero_pow n0.ne'])
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) M
    have hAe : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
      rw [hAv, smul_smul]; simp
    have hAf : C.Fix (p ^ f) A.val := by
      rw [hAe]
      exact Fr.fix_smul hμ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact D.innerAut_units_smul A M _ hAv
  · intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact D.innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact D.innerAut_conj_congr 1 _ _ e₂


open DworkFamily.R.I in
theorem conjugateByGeometricDetClass_singleton {N n p f : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
    {om : G →* (kl p)ˣ} (A B : PolarisedRepWithAdjoint S L n (kl p)) {ρb : Rep n (kl p)} (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G)
    (hN : 0 < N) (hc : c ≠ 0) (hf : 0 < f) (hn : Odd n) (hp : p ≠ 2) (cm : CM (kp L) L) (tf : IsTransportedFamily A N c R om)
    (tg : IsTargetRep B ρb om) (hJA : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hJB : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h)) (hs : EllipticTateModule.IsComplexConjugation₄ s) (hn0 : 0 < n) (hdv : n ∣ p ^ f - 1) (hrat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (A.J h) = cv p f (A.ρ k) * cv p f (B.J h)) :
    ConjugateByGeometricDetClass f A B p0 {s} := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f), ⟨1, map_one _, by rw [rho_one, detClass_one hn0 hdv]⟩, fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hs2 : s * s = 1 := AlgEquiv.ext fun z => φ.injective (by
    show φ (s (s z)) = φ z
    rw [hφ, hφ, star_star])
  have hσ2 : S.σ (g0 * g0) = 1 := by rw [map_mul, hσ0, hs2]
  have h2 : (2 : kl p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : kl p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (kl p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  have sA := sym_J A hout (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul hg0 hg0) hσ2) h2 hn
  have sB := sym_J B hout (targetRep_adjoint_eq_one tg hσ2) h2 hn
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  obtain ⟨Y, ν, hY, hdet, hν, hνq, hYJ⟩ := C.sym p (kl p) n f ((μB : kl p) • (B.J g0).val) ((μA : kl p) • (A.J g0).val)
    hp hf hn hFB hFA (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) (dsm _ _ dA)
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hdet
  have cls : ∃ k, S.σ k = 1 ∧ cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) = cv p f (A.ρ k) := by
    obtain ⟨k, hk, hck⟩ := cJ g0 hout
    set m := (p ^ f - 1) / n
    have cZ : cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) = Y.det ^ m :=
      cv_eq_det_pow_of_fix hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) hY
    have cA := detClass_eq_det_pow hn0 hdv hFA
    have cB := detClass_eq_det_pow hn0 hdv hFB
    have ed := congrArg Matrix.det hYJ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_smul ((μA : kl p) • (A.J g0).val) ν, Fintype.card_fin] at ed
    have hνn : (ν ^ n) ^ m = 1 := by
      rw [← pow_mul, Nat.mul_div_cancel' hdv]; exact pow_q1 hν hνq (Fact.out : p.Prime).pos
    have hB0 : cv p f (B.J g0) ≠ 0 := by rw [cB]; exact pow_ne_zero _ (det_smul_ne μB)
    have e1 : cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) ^ 2 * cv p f (B.J g0) =
        cv p f (A.J g0) := by
      rw [cZ, cA, cB]
      calc (Y.det ^ m) ^ 2 * (((μB : kl p) • (B.J g0).val).det) ^ m
          = (Y.det * ((μB : kl p) • (B.J g0).val).det * Y.det) ^ m := by ring
        _ = _ := by rw [ed, mul_pow, hνn, one_mul]
    rw [hck] at e1
    have sq := mul_right_cancel₀ hB0 e1
    obtain ⟨r, hr⟩ := hn
    have hpn := cv_pow_eq_one hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) (μ := 1) (by simpa using hY)
    refine ⟨k ^ (r + 1), by rw [map_pow, hk, one_pow], ?_⟩
    rw [cv_rho_pow hn0 hdv A hrat hk, ← sq, ← pow_mul]
    have e2 : 2 * (r + 1) = n + 1 := by omega
    rw [e2, pow_succ, hpn, one_mul]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, hY, cls, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]
theorem irr_fam {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) {q : ℕ} (auxiliary_condition : BigMonodromyGoursatFq Fp Fl q) (Y0 : GL (Fin n) (kl p))
    (Ap0 : PolarisedRepWithAdjoint S L n (kl p)) (hAp0 : ∀ h, Ap0.ρ h = Y0⁻¹ * Fp.rhob (Θ.g h) * Y0) :
    ∀ M : Mat n (kl p), (∀ g, S.σ g ∈ Gal L → M * (Ap0.ρ g).val = (Ap0.ρ g).val * M) →
      ∃ a : kl p, M = a • 1 := by
  intro M hM
  have hYi : Y0⁻¹.val * Y0.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hYi' : Y0.val * Y0⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨a, ha⟩ := auxiliary_condition.irreducible_mod_p (Y0.val * M * Y0⁻¹.val) fun g hg => by
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    have e := hM k (by rw [hk]; exact (Gal L).one_mem)
    rw [hAp0 k] at e
    simp only [Units.val_mul] at e
    calc Y0.val * M * Y0⁻¹.val * (Fp.rhob (Θ.g k)).val
        = Y0.val * (M * (Y0⁻¹.val * (Fp.rhob (Θ.g k)).val * Y0.val)) * Y0⁻¹.val := by
          simp only [Matrix.mul_assoc, hYi', Matrix.mul_one]
      _ = Y0.val * ((Y0⁻¹.val * (Fp.rhob (Θ.g k)).val * Y0.val) * M) * Y0⁻¹.val := by rw [e]
      _ = (Fp.rhob (Θ.g k)).val * (Y0.val * M * Y0⁻¹.val) := by
          simp only [← Matrix.mul_assoc, hYi', Matrix.one_mul]
  refine ⟨a, ?_⟩
  calc M = Y0⁻¹.val * (Y0.val * M * Y0⁻¹.val) * Y0.val := by
        simp only [← Matrix.mul_assoc, hYi, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hYi, Matrix.mul_one]
    _ = a • 1 := by rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hYi]
end DworkFamily.Q.R
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.Q.R
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant DworkFamily.F.RationalPolarisationFq

section alg
variable {K : Type} [Field K]

lemma key_q {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q) (hdv : n ∣ q - 1) {u c1 c2 x1 x2 d1 d2 : K}
    (hu0 : u ≠ 0) (hx10 : x1 ≠ 0) (hx20 : x2 ≠ 0) (hd2 : d2 ≠ 0)
    (hu : u ^ q = u) (hx1 : x1 ^ q = x1) (hx2 : x2 ^ q = x2)
    (e : u ^ n * d1 = d2⁻¹) (e1 : d1 = c1 ^ n * x1 ^ n) (e2 : d2 = c2 ^ n * x2 ^ n) :
    (c1 * c2) ^ q = c1 * c2 := by
  have hy : (u * x1 * x2 * (c1 * c2)) ^ n = 1 := by
    have : (u * x1 * x2 * (c1 * c2)) ^ n = u ^ n * d1 * d2 := by rw [e1, e2]; ring
    rw [this, e, inv_mul_cancel₀ hd2]
  have hy0 : u * x1 * x2 * (c1 * c2) ≠ 0 := by
    intro h0; rw [h0, zero_pow hn.ne'] at hy; exact zero_ne_one hy
  have hyq : (u * x1 * x2 * (c1 * c2)) ^ q = u * x1 * x2 * (c1 * c2) := by
    have e3 : (u * x1 * x2 * (c1 * c2)) ^ (q - 1) = 1 := by
      rw [← Nat.mul_div_cancel' hdv, pow_mul, hy, one_pow]
    calc _ = (u * x1 * x2 * (c1 * c2)) ^ (q - 1) * (u * x1 * x2 * (c1 * c2)) := by
          rw [← pow_succ, Nat.sub_add_cancel hq]
      _ = _ := by rw [e3, one_mul]
  rw [mul_pow, mul_pow, mul_pow, hu, hx1, hx2] at hyq
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu0 hx10) hx20) hyq
end alg

lemma exists_root_det_of_detClass_eq_one {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p] [IsAlgClosed K] (hn : 0 < n)
    (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h : cv p f M = 1) : ∃ x : K, x ^ (p ^ f) = x ∧ x ^ n = ((μ : K) • M.val).det := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (((μ : K) • M.val).det) hn
  refine ⟨x, ?_, hx⟩
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : x ^ (p ^ f - 1) = 1 := by
    rw [← Nat.mul_div_cancel' hdv, pow_mul, hx, ← detClass_eq_det_pow hn hdv h1, h]
  calc x ^ (p ^ f) = x ^ (p ^ f - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel q1]
    _ = x := by rw [e, one_mul]

lemma det_TH {n : ℕ} {K : Type} [Field K] (x : GL (Fin n) K) : (InverseTransposeHom₅ n K x).val.det = (x.val.det)⁻¹ := by
  rw [TH_val, Matrix.det_transpose]
  have h : (x⁻¹).val.det * x.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left h

lemma det_conj {n : ℕ} {K : Type} [Field K] (J y : GL (Fin n) K) : (J * y * J⁻¹).val.det = y.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

theorem polarised_rational_of_detClass_trivial (hOM : CyclotomicCharacterPowerExists) (N n p f : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) (hn : n.Prime)
    (hf : 0 < f) (hdv : n ∣ p ^ f - 1) (cm : CM (kp L) L) (ok : ResidualRepHypothesesFq N n p (p ^ f) L ρb)
    (hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g)) : PolarisationRationalOverFq N n p (p ^ f) L ρb := by
  have hp : p.Prime := Fact.out
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have E := general_linear_frobenius_pow_setting (n := n) (K := kl p) p f hf hn.pos
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  obtain ⟨om, hb, hom⟩ := hOM p N
  have hu : ∀ g (b : ZMod p), ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) = ((om g)⁻¹ : (kl p)ˣ) := fun g b h =>
    (Units.inv_eq_of_mul_eq_one_right (hom g b h)).symm
  have hup1 : ∀ g, (om g)⁻¹ ^ p = (om g)⁻¹ := fun g => by
    obtain ⟨b, h⟩ := hb g
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hu g b h, ← pow_mul, mul_comm, pow_mul]
    congr 1
    exact map_natCast (frobenius (kl p) p) _
  have hup : ∀ g, (om g)⁻¹ ^ (p ^ f) = (om g)⁻¹ := fun g => by
    have : ∀ k : ℕ, (om g)⁻¹ ^ (p ^ k) = (om g)⁻¹ := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hup1]
    exact this f
  have conv : ∀ (ρ : Rep n (kl p)) (s : G) (J : GL (Fin n) (kl p)),
      (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) • (ρ (s * g * s⁻¹)).val =
        J.val * ((ρ g)⁻¹.val)ᵀ * J⁻¹.val) ↔
      ∀ g ∈ Gal L, sc n _ (om g)⁻¹ * ρ (s * g * s⁻¹) = J * InverseTransposeHom₅ n _ (ρ g) * J⁻¹ := fun ρ s J => by
    constructor
    · intro h g hg
      obtain ⟨b, h'⟩ := hb g
      rw [← pol_iff, ← hu g b h']
      exact h g hg b h'
    · intro h g hg b h'
      rw [hu g b h', pol_iff]
      exact h g hg
  have le : Gal L ≤ Gal (PolarisedDeformation.kp L) := IntermediateField.fixingSubgroup_antitone cm.le
  obtain ⟨ρ₀, χ, h0, hfix, hχ⟩ := ok.fix
  have hχ' : ∀ g ∈ Gal L, ρb g = sc n _ (χ g) * ρ₀ g := fun g hg =>
    Units.ext (by rw [sc_mul_val]; exact hχ g hg)
  have hdet : ∀ g ∈ Gal L, ∃ x : kl p, x ≠ 0 ∧ x ^ (p ^ f) = x ∧
      (ρb g).val.det = (χ g : kl p) ^ n * x ^ n := by
    intro g hg
    have h1 : C.Fix (p ^ f) ((((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val) := by
      rw [hχ g hg, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]; exact hfix g hg
    obtain ⟨x, hx, hxn⟩ := exists_root_det_of_detClass_eq_one hn.pos hdv h1 (cv_eq_one_of_pSq hn.pos hdv (hps g hg))
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact det_smul_ne (M := ρb g) _ (by rw [← hxn, zero_pow hn.pos.ne'])
    refine ⟨x, hx0, hx, ?_⟩
    rw [hxn, Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_pow, one_mul]
  let a : G → (kl p)ˣ := fun g => χ g ^ (p ^ f) * (χ g)⁻¹
  have ha : ∀ g ∈ Gal L, EntrywisePowFrobeniusGL p f n (kl p) (ρb g) = sc n _ (a g) * ρb g := fun g hg => by
    rw [hχ' g hg, map_mul, E.hΦ, (fix_iff_entrywisePowFrobeniusGL_eq p f _).1 (hfix g hg), ← mul_assoc, ← map_mul,
      inv_mul_cancel_right]
  intro c hc hc'
  obtain ⟨J, hJ⟩ := ok.pol c hc hc'
  have hJ' := (conv ρb c J).1 hJ
  have h1 : ∀ g ∈ Gal L, a (c * g * c⁻¹) * a g = 1 := by
    intro g hg
    have hg' : c * g * c⁻¹ ∈ Gal L := nrm le cm.two hc hc' hg
    obtain ⟨x1, x10, hx1, e1⟩ := hdet _ hg'
    obtain ⟨x2, x20, hx2, e2⟩ := hdet _ hg
    have e : ((sc n _ (om g)⁻¹ * ρb (c * g * c⁻¹)).val).det = ((J * InverseTransposeHom₅ n _ (ρb g) * J⁻¹).val).det := by
      rw [hJ' g hg]
    rw [det_conj, det_TH, sc_mul_val, Matrix.det_smul, Fintype.card_fin] at e
    have hd2 : (ρb g).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (ρb g).isUnit).ne_zero
    have hk := key_q hn.pos hq1 hdv (Units.ne_zero _) x10 x20 hd2
      (by rw [← Units.val_pow_eq_pow_val, hup]) hx1 hx2 e e1 e2
    apply Units.ext
    simp only [a, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    have hc0 : ((χ (c * g * c⁻¹) : kl p) * χ g) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    have : (χ (c * g * c⁻¹) : kl p) ^ (p ^ f) * ((χ (c * g * c⁻¹))⁻¹ : (kl p)ˣ) *
        ((χ g : kl p) ^ (p ^ f) * ((χ g)⁻¹ : (kl p)ˣ)) =
        ((χ (c * g * c⁻¹) : kl p) * χ g) ^ (p ^ f) * ((χ (c * g * c⁻¹) : kl p) * χ g)⁻¹ := by
      simp only [Units.val_inv_eq_inv_val]; rw [mul_pow, mul_inv]; ring
    rw [this, hk, mul_inv_cancel₀ hc0]
  refine ⟨J, ?_, hJ⟩
  obtain ⟨μ, hμ⟩ := fin E (· ∈ Gal L) ρb (fun g => ρb (c * g * c⁻¹)) (fun g => (om g)⁻¹) a
    (fun g => a (c * g * c⁻¹)) J (fun g _ => hup g) ha
    (fun g hg => ha _ (nrm le cm.two hc hc' hg)) hJ' h1 (fun V hV => by
      obtain ⟨e, he⟩ := schur hn.pos ok.irr V.val fun g hg => congrArg Units.val (hV g hg)
      exact exists_sc_of_val hn.pos V e he)
  exact ⟨μ, by rw [← sc_mul_val]; exact (fix_iff_entrywisePowFrobeniusGL_eq p f _).2 hμ⟩
end DworkFamily.Q.R

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.R
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq

open DworkFamily.R.Z in
theorem res2c (hi1 : HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (N n u p f f' l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
    (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (c : Qb) (ρb : Rep n (kl p)) (Y : Fld) (hJ : PolarisationRationalOverFq N n p (p ^ f') L ρb) (par : Par N n u)
    (hl1 : l ≡ 1 [MOD N]) (hp2 : p ≠ 2) (fd' : f' ∣ f) (f0 : 0 < f')
    (auxiliary_condition : BigMonodromyGoursatFq Fp Fl (p ^ f')) (fam : FamSq Fp (p ^ f') L) (hdv : n ∣ p ^ f' - 1)
    (hps : ∀ g ∈ Gal L, PSq (p ^ f') (ρb g)) (fd : Fd L) (hK0 : K0 N n u ≤ L)
    (hout : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) (hc : c ∈ kp L) (hc0 : c ≠ 0)
    (rok : ResidualRepHypothesesFq N n p (p ^ f') L ρb) (hnp : n < p)
    (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
      (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (hLY : L ≤ Y) :
    ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
      ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have hodd' : Odd n := par.np.odd_of_ne_two par.n2
  have hq : 1 < p ^ f' := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := gm img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Y0, hrat0, hsl0, hcl0⟩ := fam
  obtain ⟨Ap0, tp0, hAp0⟩ := tf0 prx spc N n u p jp Jp Fp L c S Θ Y0 op par cm hK0 hout hc hc0 hop
    (polarisation_matrix_of_rank_lt C.brauerNesbittIrreducibleCase_holds par Fp hnp auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := tf0 prx spc N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (polarisation_matrix_form C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr0 := goursat_rational_of_conj Fp Fl L c S Θ par f0 hnp auxiliary_condition Y0 hrat0 hsl0 Ap0 Al hAp0 hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rq, jq⟩ := exists_target_rep_rational_Fq prx N n p (p ^ f') L S ρb op cm hop rok hJ
  obtain ⟨W, hWf, h₁, hWJ⟩ : ∃ W : GL (Fin n) (kl p), C.Fix (p ^ f') W.val ∧ ∃ h₁ : FunctionFieldGaloisGroup (kp L),
      ∀ h, S.σ h ∉ Gal L → S.σ h₁ ∉ Gal L ∧
        cv p f' (W * Ap0.J h₁ * (DworkFamily.R.B.InverseTransposeHom₅ n _ W)⁻¹) = cv p f' (Bp.J h₁) := by
    by_cases hex : ∃ h₁ : FunctionFieldGaloisGroup (kp L), S.σ h₁ ∉ Gal L
    · obtain ⟨h₁, hh₁⟩ := hex
      obtain ⟨μ₀, hμ₀⟩ := gr0.projFixedOutside h₁ hh₁
      obtain ⟨ν₀, hν₀⟩ := jq h₁ hh₁
      have hA0 : cv p f' (Ap0.J h₁) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hμ₀]; exact pow_ne_zero _ (det_smul_ne μ₀)
      set t := cv p f' (Bp.J h₁) * (cv p f' (Ap0.J h₁))⁻¹ with ht_def
      have ht : t ^ n = 1 := by
        rw [ht_def, mul_pow, inv_pow, cv_pow_eq_one hn hdv hν₀, cv_pow_eq_one hn hdv hμ₀, inv_one, one_mul]
      obtain ⟨r, hr⟩ := hodd'
      obtain ⟨w, hw0, hwq, hwt⟩ := exists_fixed_pow_eq_of_pow_eq_one hn hdv hq (t := t ^ (r + 1))
        (by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow])
      have hWf' := cornerDiagonal_frobenius_fixed hn (Units.mk0 w hw0) hwq
      refine ⟨dg hn (Units.mk0 w hw0), hWf', h₁, fun _ _ => ⟨hh₁, ?_⟩⟩
      have cW : cv p f' (dg hn (Units.mk0 w hw0)) = t ^ (r + 1) := by
        rw [cv_eq_det_pow_of_fix hn hdv hWf', det_cornerDiagonal]; exact hwt
      have fW1 : C.Fix (p ^ f') (((1 : (kl p)ˣ) : kl p) • (dg hn (Units.mk0 w hw0)).val) := by simpa using hWf'
      rw [detClass_mul hn hdv (fix_mul_smul fW1 hμ₀) (fix_inv_smul (fix_inv_smul_transposeInverse fW1)), detClass_mul hn hdv fW1 hμ₀,
        detClass_inv hn hdv (fix_inv_smul_transposeInverse fW1), cv_TH_eq_inv hn hdv fW1, inv_inv, cW]
      calc t ^ (r + 1) * cv p f' (Ap0.J h₁) * t ^ (r + 1) = t ^ (2 * (r + 1)) * cv p f' (Ap0.J h₁) := by ring
        _ = t ^ (n + 1) * cv p f' (Ap0.J h₁) := by rw [show 2 * (r + 1) = n + 1 by omega]
        _ = t * cv p f' (Ap0.J h₁) := by rw [pow_succ, ht, one_mul]
        _ = _ := by rw [ht_def, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
    · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p), 1,
        fun h hh => (hex ⟨h, hh⟩).elim⟩
  have irr0 := irr_fam Fp Fl L c S Θ auxiliary_condition Y0 Ap0 hAp0
  obtain ⟨Ap, hAρ, hAl', hAJ⟩ := exists_conj_polarisedRep prx cm Ap0 W irr0
  have tp : IsTransportedFamily Ap N c Fp.R op := isTransportedFamily_conj W hAρ hAl' tp0
  have hAp : ∀ h, Ap.ρ h = (Y0 * W⁻¹)⁻¹ * Fp.rhob (Θ.g h) * (Y0 * W⁻¹) := fun h => by
    rw [hAρ, hAp0]; group
  have hWi : C.Fix (p ^ f') W⁻¹.val := fix_inv W hWf
  have hratW : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val)) := by
    intro g hg
    obtain ⟨μ, hμ⟩ := hrat0 g hg
    refine ⟨μ, ?_⟩
    have e : (μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val) =
        W.val * ((μ : kl p) • (Y0⁻¹.val * (Fp.rhob g).val * Y0.val)) * W⁻¹.val := by
      simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e]; exact fix_mul (fix_mul hWf hμ) hWi
  have hslW : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f') A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn ((Y0 * W⁻¹).val * A.val * (Y0 * W⁻¹)⁻¹.val) := by
    intro A hA hd
    obtain ⟨g, hg, e⟩ := hsl0 (W⁻¹ * A * W) (by simp only [Units.val_mul]; exact fix_mul (fix_mul hWi hA) hWf)
      (by
        simp only [Units.val_mul, Matrix.det_mul]
        rw [hd, mul_one, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    refine ⟨g, hg, ?_⟩
    rw [e]
    congr 1
    simp only [← Units.val_mul]
    congr 1
    group
  have gr := goursat_rational_of_conj Fp Fl L c S Θ par f0 hnp auxiliary_condition (Y0 * W⁻¹) hratW hslW Ap Al hAp hAl
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  have hb0 : ∀ h, S.σ h ∈ Gal L → cv p f' (Bp.ρ h) = 1 := fun h hh => by
    rw [gp.hρ h hh]; exact cv_eq_one_of_pSq hn hdv (hps _ hh)
  have cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.ρ h) = cv p f' (Ap.ρ k) * cv p f' (Bp.ρ h) := by
    intro h hh
    obtain ⟨k', hk', hps'⟩ := hcl0 (Θ.g h) (S.σ h) (Θ.ovr h) hh (Θ.in0 h hh)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' k' hk'
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μ, hμ⟩ := gr.rat h hh
    obtain ⟨ν, hν⟩ := gr.rat k hkL
    have e : Ap.ρ h * (Ap.ρ k)⁻¹ = W * (Y0⁻¹ * Fp.rhob (Θ.g h) * (Fp.rhob (Θ.g k))⁻¹ * Y0) * W⁻¹ := by
      rw [hAp, hAp]; group
    have c1 : cv p f' (Ap.ρ h * (Ap.ρ k)⁻¹) = 1 := by
      rw [e]; exact cv_eq_one_of_pSq hn hdv (detClassTrivial_conj hWf hps')
    rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν] at c1
    have hk0 : cv p f' (Ap.ρ k) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hν]; exact pow_ne_zero _ (det_smul_ne ν)
    exact ⟨k, hk, by rw [hb0 h hh, mul_one]; exact (mul_inv_eq_one₀ hk0).1 c1⟩
  have cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.J h) = cv p f' (Ap.ρ k) * cv p f' (Bp.J h) := by
    intro h hh
    obtain ⟨hh₁, e₁⟩ := hWJ h hh
    have ht : S.σ (h₁⁻¹ * h) ∈ Gal L := by
      rw [map_mul, map_inv]
      exact cm.two _ ((Gal (kp L)).inv_mem (S.mem h₁)) _ (S.mem h)
        (fun e => hh₁ (by simpa using (Gal L).inv_mem e)) hh
    obtain ⟨k, hk, hck⟩ := cρ _ ht
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μA, hμA⟩ := gr.projFixedOutside h₁ hh₁
    obtain ⟨μB, hμB⟩ := jq h₁ hh₁
    obtain ⟨νA, hνA⟩ := gr.rat _ ht
    obtain ⟨νB, hνB⟩ := rq _ ht
    obtain ⟨νk, hνk⟩ := gr.rat k hkL
    have eA := cv_J_mul hn hdv Ap hh₁ ht hμA hνA
    have eB := cv_J_mul hn hdv Bp hh₁ ht hμB hνB
    rw [mul_inv_cancel_left] at eA eB
    have eJ : cv p f' (Ap.J h₁) = cv p f' (Bp.J h₁) := by rw [hAJ]; exact e₁
    refine ⟨k⁻¹, by rw [map_inv, hk, inv_one], ?_⟩
    rw [eA, eB, eJ, hck, rho_inv Ap hkL, detClass_inv hn hdv hνk]
    ring
  obtain ⟨k1, k2⟩ := exists_simultaneous_adjoint_conj hn hdv Ap Bp Al Bl p0 gr rq jq hBl cρ cJ
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have hSl : ∀ P ∈ Ss, (l : Zb) ∈ P := fun P h => (s1 P h).2.resolve_left (by simp)
  let Ad := Ap.Ad.prod Al.Ad
  let Bd := Bp.Ad.prod Bl.Ad
  have hKq : ∀ h ∈ K, Ad h = 1 ∧ Bd h = 1 := fun h hh => by
    obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
    simp [Ad, Bd, Prod.ext_iff, a1, a2, a3, a4]
  have hBg : ∀ k, S.σ k = 1 → Bd k = 1 := fun k hk => by
    simp [Bd, Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk]
  have hkk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * Bd h := fun h => by
    obtain ⟨k, e1, e2, e3⟩ := k1 h
    exact ⟨k, e1, Prod.ext e2 e3⟩
  let d : (kp L)[X] := Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩
  have hd0 : d ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
  obtain ⟨t0, pa, hdt, hina, hsur⟩ := exists_reference_point_hilbert_irreducibility S Ad Bd hi1 fi cm K Kn Ko Y fY gY hKq hBg hkk d hd0
  have ht0 : ((t0 : Qb)) ∈ kp L := t0.2
  have hta : (algebraMap (kp L) Qb t0) ^ N ≠ c := fun e => hdt (by
    have e' : t0 ^ N = ⟨c, hc⟩ := Subtype.ext (by simpa using e)
    simp [d, e'])
  obtain ⟨-, sp, Xp, hXp⟩ := tp.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨-, sl, Xl, hXl⟩ := tl.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨N1, f1, e1⟩ := rok.sm
  obtain ⟨N2, f2, e2⟩ := gl.sm
  obtain ⟨N3, f3, e3⟩ := sp
  obtain ⟨N4, f4, e4⟩ := sl
  obtain ⟨W, fW, hYW, w1, w2, w3, w4⟩ := five Y N1 N2 N3 N4 fY f1 f2 f3 f4
  have hLW : L ≤ W := hLY.trans hYW
  have hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ Bd h = 1 := fun h hs hm => by
    have hgL : S.σ h ∈ Gal L := Gal_anti hLW hm
    have a1 : ρb (S.σ h) = 1 := e1 _ hgL (Gal_anti w1 hm)
    have a2 := e2 _ hgL (Gal_anti w2 hm)
    have a3 := e3 _ hgL (Gal_anti w3 hm)
    have a4 := e4 _ hgL (Gal_anti w4 hm)
    have b1 : Ap.Ad h = 1 := ad_one Ap h hgL (by rw [hXp h hs hgL, a3, mul_one, mul_inv_cancel])
    have b2 : Al.Ad h = 1 := ad_one Al h hgL (by rw [hXl h hs hgL, a4, mul_one, mul_inv_cancel])
    have b3 : Bp.Ad h = 1 := ad_one Bp h hgL (by rw [gp.hρ h hgL, a1])
    have b4 : Bl.Ad h = 1 := ad_one Bl h hgL (by rw [gl.hρ h hgL]; exact a2)
    exact ⟨Prod.ext b1 b2, Prod.ext b3 b4⟩
  obtain ⟨T, t1, t2⟩ := exists_auxiliary_places_all_cosets S Ad Bd cheb cm pa ht0 Y W fW fY cm.fd hLW hYW hLY hW hsur {l}
  obtain ⟨Sa, sub, sa2, s4⟩ := exists_place_representatives₂ (kp L) T
  have hoff : ∀ P ∈ Sa, (l : Zb) ∉ P := fun P h => (t1 P (sub h)).2.1 l (by simp) Fact.out
  have hmx : ∀ P ∈ Ss ∪ Sa, P.IsMaximal := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (s1 P h).1
    · exact (t1 P (sub h)).1
  have hsm : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same (kp L) P P' → P = P' := fun P h P' h' e => by
    rcases Finset.mem_union.1 h with a | a <;> rcases Finset.mem_union.1 h' with b | b
    · exact s2 P a P' b e
    · obtain ⟨g, -, e⟩ := e
      refine absurd (nat_smul_mem (s := g⁻¹) ?_) (hoff P' b)
      rw [e, inv_smul_smul]
      exact hSl P a
    · obtain ⟨g, -, e⟩ := e
      exact absurd (nat_smul_mem (s := g) (e ▸ hSl P' b)) (hoff P a)
    · exact sa2 P a P' b e
  have hdis : ∀ P ∈ Ss, P ∉ Sa := fun P h h' => hoff P h' (hSl P h)
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP => (hL P (s1 P hP).1 (hSl P hP)).2.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : ConjugateByGeometricDetClass f' Ap Bp p0 (loc (kp L) P) := by
        have hsc := hL P (s1 P hP).1 (hSl P hP)
        refine ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p),
          ⟨1, map_one _, by rw [rho_one, detClass_one hn hdv]⟩, fun g hst hσ => ?_⟩
        have hm : S.σ g ∈ Gal L := hsc.2.1 hσ
        obtain ⟨⟨a, ha⟩, b, hb⟩ := hsc.2.2 _ (⟨hσ.1, hm⟩ : S.σ g ∈ Dec P ⊓ Gal L)
        obtain ⟨-, X', hX'⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tp hN hc0 cm p0
        have e1 : Ap.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Ap hm (a := b) ?_
          rw [hX' g hst hm]
          have : (X' * red (Fp.R c 0) (S.σ g) * X'⁻¹).val =
              X'.val * (red (Fp.R c 0) (S.σ g)).val * X'⁻¹.val := rfl
          rw [this, hb]
          simp
        have e2 : Bp.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Bp hm (a := a) ?_
          rw [gp.hρ g hm, ha]
        rw [e1, e2]
        rfl
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  have hodd : Odd n := par.np.odd_of_ne_two par.n2
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS, hSa⟩ := moret_bailly_adjoint_action_general img fi (kp L) S _ Ad Bd K p0 Ss Sa d k₀ t0 pa cm.tr hmx hsm
    hdis
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) hdt Kn Ko Ki hina hKq hBg hkk
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun P hP g h1 h2 => (t1 P (sub hP)).2.2.2 g h1 h2.1)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (conjugateByGeometricDetClass_singleton Ap Bp p0 s hN hc0 f0 hodd hp2 cm tp gp gr.projFixedOutside jq hs hn hdv gr.rat cJ)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    simp only [d]
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P :=
    fun P' hP' h => s3 P' hP' (Or.inr h)
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [Ad, Bd, (hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨M, a, η, η', ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp,
    ?_, by simp⟩, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    have h' := h.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  · refine disjointOfFrobeniusCosets_holds L M Y fY gY hLY fun g hg => ?_
    obtain ⟨P, hP, φ, hF, hφ⟩ := t2 g hg
    obtain ⟨P', hP', s, hs, e⟩ := s4 P hP
    obtain ⟨m1, -, m3, -⟩ := t1 P hP
    exact ⟨P, φ, m1, inf_le_left.trans m3, e ▸ hSa P' hP' s hs, hF, hφ⟩
end DworkFamily.Q.R
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q.R

theorem residualRealisationCongruent_of_chebotarev (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : ResidualRealisationCongruent := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L c ρb Y hPar hpN hlN hl1 hp2 hnp ⟨f', fd', f0, auxiliary_condition, hRho, hps, fam⟩
    hFd hK0 hA hc hc0 hPl fY gY hLY
  by_cases hq : p ^ f' ≡ 1 [MOD n]
  · have hdv : n ∣ p ^ f' - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).1 hq.symm
    have hJ := polarised_rational_of_detClass_trivial om N n p f' L ρb hPar.np f0 hdv hFd.1 hRho hps
    exact res2c hi1 cheb N n u p f f' l jp jl Jp Jl Fp Fl L c ρb Y hJ hPar hl1 hp2 fd' f0 auxiliary_condition fam hdv hps hFd
      hK0 hA hc hc0 hRho hnp hPl fY gY hLY
  · exact DworkFamily.F.residualMatchAnyImage_of_hilbert_chebotarev hi1 cheb N n u p f' l jp jl Jp Jl Fp Fl L c ρb Y hPar hpN hlN hl1 hq hp2 hnp
      ⟨f', dvd_refl _, f0, auxiliary_condition, hRho⟩ hFd hK0 hA hc hc0 hPl fY gY hLY
end DworkFamily.Q

end
end
