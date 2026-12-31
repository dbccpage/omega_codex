import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.BigCellIdentity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section gen
variable {x : LocalCorrespondence.LF} {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def HasEntriesNormLe (A : Matrix ι κ x.K) (R : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ R

theorem HasEntriesNormLe.mono {A : Matrix ι κ x.K} {a b : ℝ} (h : HasEntriesNormLe A a) (hab : a ≤ b) : HasEntriesNormLe A b := fun i j => (h i j).trans hab

theorem HasEntriesNormLe.mul {A : Matrix ι κ x.K} {B : Matrix κ τ x.K} {a b : ℝ} (ha : HasEntriesNormLe A a) (hb : HasEntriesNormLe B b) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) : HasEntriesNormLe (A * B) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  exact SymplecticTransfer.norm_sum_le_of_le_local _ _ (mul_nonneg ha0 hb0) fun l _ => by
    rw [norm_mul]; exact mul_le_mul (ha i l) (hb l j) (norm_nonneg _) ha0

theorem HasEntriesNormLe.add {A B : Matrix ι κ x.K} {a : ℝ} (ha : HasEntriesNormLe A a) (hb : HasEntriesNormLe B a) : HasEntriesNormLe (A + B) a :=
  fun i j => SymplecticTransfer.norm_add_le_of_le_local (ha i j) (hb i j)

theorem HasEntriesNormLe.neg {A : Matrix ι κ x.K} {a : ℝ} (ha : HasEntriesNormLe A a) : HasEntriesNormLe (-A) a := fun i j => by
  rw [Matrix.neg_apply, norm_neg]; exact ha i j

theorem HasEntriesNormLe.sub {A B : Matrix ι κ x.K} {a : ℝ} (ha : HasEntriesNormLe A a) (hb : HasEntriesNormLe B a) : HasEntriesNormLe (A - B) a := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem HasEntriesNormLe.smul {A : Matrix ι κ x.K} {a : ℝ} (ha : HasEntriesNormLe A a) (c : x.K) : HasEntriesNormLe (c • A) (‖c‖ * a) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (ha i j) (norm_nonneg _)

theorem HasEntriesNormLe.one [DecidableEq ι] {a : ℝ} (h : 1 ≤ a) : HasEntriesNormLe (1 : Matrix ι ι x.K) a := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp <;> linarith

theorem HasEntriesNormLe.det [DecidableEq ι] {A : Matrix ι ι x.K} {a : ℝ} (ha : HasEntriesNormLe A a) (h0 : 0 ≤ a) : ‖A.det‖ ≤ a ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (pow_nonneg h0 _) fun p _ => ?_
  rw [show ‖Equiv.Perm.sign p • ∏ i, A (p i) i‖ = ‖∏ i, A (p i) i‖ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simp [e], norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ha (p i) i).trans ?_
  simp

theorem HasEntriesNormLe.adj [DecidableEq ι] {A : Matrix ι ι x.K} {a : ℝ} (ha : HasEntriesNormLe A a) (h1 : 1 ≤ a) : HasEntriesNormLe A.adjugate (a ^ Fintype.card ι) := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine HasEntriesNormLe.det (fun p q => ?_) (zero_le_one.trans h1)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
  · exact ha p q

end gen

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

theorem HasEntriesNormLe.bar {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι κ Q.x.K} {a : ℝ} (ha : HasEntriesNormLe A a) :
    HasEntriesNormLe (A.map Q.σ) a := fun i j => by
  rw [Matrix.map_apply, ArtinGaloisProofs.InertUnramifiedVector.norm_σ]; exact ha i j

theorem le_of_map_conj_le {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι κ Q.x.K} {a : ℝ} (ha : HasEntriesNormLe (A.map Q.σ) a) :
    HasEntriesNormLe A a := fun i j => by
  have := ha i j
  rwa [Matrix.map_apply, ArtinGaloisProofs.InertUnramifiedVector.norm_σ] at this

theorem eqs {h : n = r + (M + r)} {a : Matrix (Fin r) (Fin r) Q.x.K} {P1 P2 A B Dd} (ha : a.det ≠ 0)
    (hA : A.det = 1) (hD : Dd.det = 1) (s : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K)
    (hs : Q.act (Q.sX n r (Q.eR n r)) (big Q h (ut Q a P1 P2 A B Dd)) = big Q h s) :
    blS Q M r * (ut Q a P1 P2 A B Dd).map Q.σ = ut Q a P1 P2 A B Dd * s := by
  have hg : IsUnit (big Q h (ut Q a P1 P2 A B Dd)).det := by
    rw [big_det, det_upperTriangularBlocks, hA, hD, one_mul, mul_one]; exact isUnit_iff_ne_zero.2 ha
  refine (Matrix.reindex (eI h) (eI h)).injective ?_
  show big Q h _ = big Q h _
  rw [big_mul, big_mul, ← hs, ← big_bar, ← sX_eR_eq_big Q h, QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hg, Matrix.one_mul]

variable {a : Matrix (Fin r) (Fin r) Q.x.K} {P1 : Matrix (Fin r) (Fin M) Q.x.K}
  {P2 : Matrix (Fin r) (Fin r) Q.x.K} {A : Matrix (Fin M) (Fin M) Q.x.K} {B : Matrix (Fin M) (Fin r) Q.x.K}
  {Dd : Matrix (Fin r) (Fin r) Q.x.K}

theorem alpha (hD : Dd.det = 1) {R : ℝ}
    {s : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K} (hR : HasEntriesNormLe s R)
    (e : blS Q M r * (ut Q a P1 P2 A B Dd).map Q.σ = ut Q a P1 P2 A B Dd * s) :
    HasEntriesNormLe (Dd⁻¹ * a.map Q.σ) (‖2 * Q.δv‖⁻¹ * R) := by
  have e31 : (2 * Q.δv) • a.map Q.σ = Dd * s.toBlocks₂₁.submatrix Sum.inr id := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inr i))) (Sum.inl j)
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₂₁] using this
  have h1 : Dd⁻¹ * ((2 * Q.δv) • a.map Q.σ) = s.toBlocks₂₁.submatrix Sum.inr id := by
    rw [e31, Matrix.nonsing_inv_mul_cancel_left _ _ (by rw [hD]; exact isUnit_one)]
  rw [← norm_inv, show Dd⁻¹ * a.map Q.σ = (2 * Q.δv)⁻¹ • s.toBlocks₂₁.submatrix Sum.inr id by
    rw [← h1, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ArtinGaloisProofs.InertUnramifiedVector.two_δ_ne Q), one_smul]]
  exact HasEntriesNormLe.smul (fun i j => hR _ _) _

theorem box (R C0 : ℝ) (hR1 : 1 ≤ R) (hC0 : 1 ≤ C0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (a : Matrix (Fin r) (Fin r) Q.x.K) (P1 : Matrix (Fin r) (Fin M) Q.x.K) (P2 : Matrix (Fin r) (Fin r) Q.x.K)
      (A : Matrix (Fin M) (Fin M) Q.x.K) (B : Matrix (Fin M) (Fin r) Q.x.K) (Dd : Matrix (Fin r) (Fin r) Q.x.K)
      (s : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K), a.det ≠ 0 → A.det = 1 → Dd.det = 1 →
      A.map Q.σ + A = (2 : Q.x.K) • 1 → HasEntriesNormLe a C0 → HasEntriesNormLe s R →
      blS Q M r * (ut Q a P1 P2 A B Dd).map Q.σ = ut Q a P1 P2 A B Dd * s →
      ∀ T : ℝ, 1 ≤ T → ‖a.det‖⁻¹ ≤ T →
        HasEntriesNormLe P1 (C * T ^ (M + 1)) ∧ HasEntriesNormLe P2 (C * T ^ (M + 1)) ∧ HasEntriesNormLe A (C * T ^ (M + 1)) ∧
          HasEntriesNormLe B (C * T ^ (M + 1)) ∧ HasEntriesNormLe Dd (C * T ^ (M + 1)) := by
  set L : ℝ := ‖2 * Q.δv‖ with hL
  have h2δ := ArtinGaloisProofs.InertUnramifiedVector.two_δ_ne Q
  have hL0 : 0 < L := norm_pos_iff.2 h2δ
  have hR0 : (0 : ℝ) ≤ R := by linarith
  obtain ⟨W0, hW0, hW0'⟩ : ∃ W0 : ℝ, 1 ≤ W0 ∧ (L ^ r)⁻¹ * R ^ r ≤ W0 := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h2 : (2 : Q.x.K) ≠ 0 := (mul_ne_zero_iff.1 h2δ).1
  obtain ⟨CA, hCA, hCA'⟩ : ∃ CA : ℝ, 1 ≤ CA ∧ ‖((2 : Q.x.K) ^ M)⁻¹ * 2‖ * (R * R * W0) ^ M ≤ CA :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CD, hCD, hCD'⟩ : ∃ CD : ℝ, 1 ≤ CD ∧ L * C0 * W0 ≤ CD := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CP, hCP, hCP'⟩ : ∃ CP : ℝ, 1 ≤ CP ∧ L⁻¹ * (CD * R) ≤ CP := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hpos : 0 ≤ CA * R * W0 := mul_nonneg (mul_nonneg (zero_le_one.trans hCA) hR0) (zero_le_one.trans hW0)
  refine ⟨CP + CD + CA * R * W0, by linarith, ?_⟩
  intro a P1 P2 A B Dd s ha hA hD hAA hLa hs e T hT hTa
  have hW : (0 : ℝ) ≤ W0 * T := by positivity
  set s21 : Matrix (Fin M) (Fin r) Q.x.K := s.submatrix (fun i => Sum.inr (Sum.inl i)) Sum.inl with e21
  set s22 : Matrix (Fin M) (Fin M) Q.x.K :=
    s.submatrix (fun i => Sum.inr (Sum.inl i)) (fun j => Sum.inr (Sum.inl j)) with e22
  set s31 : Matrix (Fin r) (Fin r) Q.x.K := s.submatrix (fun i => Sum.inr (Sum.inr i)) Sum.inl with e31
  set s32 : Matrix (Fin r) (Fin M) Q.x.K :=
    s.submatrix (fun i => Sum.inr (Sum.inr i)) (fun j => Sum.inr (Sum.inl j)) with e32
  set s33 : Matrix (Fin r) (Fin r) Q.x.K :=
    s.submatrix (fun i => Sum.inr (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)) with e33
  have q31 : (2 * Q.δv) • a.map Q.σ = Dd * s31 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inr i))) (Sum.inl j)
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e31] using this
  have q32 : (2 * Q.δv) • P1.map Q.σ = Dd * s32 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl j))
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e32] using this
  have q33 : (2 * Q.δv) • P2.map Q.σ + Dd.map Q.σ = Dd * s33 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e33] using this
  have q21 : A * s21 + B * s31 = 0 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inl i))) (Sum.inl j)
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e21, e31, eq_comm] using this
  have q22 : A.map Q.σ = A * s22 + B * s32 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j))
    simpa [upperTriangularBlocks_map_conj, ut, blS, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e22, e32] using this
  have b21 : HasEntriesNormLe s21 R := fun i j => hs _ _
  have b22 : HasEntriesNormLe s22 R := fun i j => hs _ _
  have b31 : HasEntriesNormLe s31 R := fun i j => hs _ _
  have b32 : HasEntriesNormLe s32 R := fun i j => hs _ _
  have b33 : HasEntriesNormLe s33 R := fun i j => hs _ _
  clear_value s21 s22 s31 s32 s33
  clear e hs e21 e22 e31 e32 e33
  have hd31 : ‖s31.det‖ = L ^ r * ‖a.det‖ := by
    have h := congrArg (fun X => ‖Matrix.det X‖) q31
    simp only [Matrix.det_smul, Matrix.det_mul, hD, one_mul, norm_mul, norm_pow, Fintype.card_fin] at h
    rw [← h, show (a.map Q.σ).det = Q.σ a.det from (RingHom.map_det (Q.σ : Q.x.K →+* Q.x.K) a).symm,
      ArtinGaloisProofs.InertUnramifiedVector.norm_σ, hL, norm_mul]
  have hu : IsUnit s31.det := isUnit_iff_ne_zero.2 (norm_ne_zero_iff.1 (by
    rw [hd31]; exact mul_ne_zero (pow_ne_zero _ hL0.ne') (norm_ne_zero_iff.2 ha)))
  have hi : HasEntriesNormLe s31⁻¹ (W0 * T) := by
    intro i j
    have h1 : ‖s31.adjugate i j‖ ≤ R ^ r := by
      have h := b31.adj hR1 i j
      rwa [Fintype.card_fin] at h
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv, norm_inv, hd31, mul_inv]
    calc (L ^ r)⁻¹ * ‖a.det‖⁻¹ * ‖s31.adjugate i j‖ ≤ (L ^ r)⁻¹ * ‖a.det‖⁻¹ * R ^ r :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (L ^ r)⁻¹ * R ^ r * ‖a.det‖⁻¹ := by ring
      _ ≤ W0 * T := mul_le_mul hW0' hTa (inv_nonneg.2 (norm_nonneg _)) (zero_le_one.trans hW0)
  have hDd : HasEntriesNormLe Dd (CD * T) := by
    have := (HasEntriesNormLe.smul (HasEntriesNormLe.bar Q hLa) (2 * Q.δv)).mul hi (by positivity) hW
    rw [q31, Matrix.mul_nonsing_inv_cancel_right _ _ hu] at this
    refine this.mono ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCD' (by positivity)
  have hsc : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (P : Matrix ι κ Q.x.K),
      HasEntriesNormLe ((2 * Q.δv) • P.map Q.σ) (CD * T * R) → HasEntriesNormLe P (CP * T) := by
    intro ι κ _ _ P h
    have := HasEntriesNormLe.smul h (2 * Q.δv)⁻¹
    rw [smul_smul, inv_mul_cancel₀ h2δ, one_smul, norm_inv] at this
    refine (le_of_map_conj_le Q this).mono ?_
    calc L⁻¹ * (CD * T * R) = L⁻¹ * (CD * R) * T := by ring
      _ ≤ CP * T := mul_le_mul_of_nonneg_right hCP' (by linarith)
  have hP1 : HasEntriesNormLe P1 (CP * T) := hsc P1 (by rw [q32]; exact hDd.mul b32 (by positivity) hR0)
  have hP2 : HasEntriesNormLe P2 (CP * T) := hsc P2 (by
    rw [eq_sub_of_add_eq q33]
    exact (hDd.mul b33 (by positivity) hR0).sub
      ((HasEntriesNormLe.bar Q hDd).mono (le_mul_of_one_le_right (by positivity) hR1)))
  have hB : B = -(A * (s21 * s31⁻¹)) := by
    rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left q21, Matrix.neg_mul, neg_neg,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  set X : Matrix (Fin M) (Fin M) Q.x.K := s22 - s21 * s31⁻¹ * s32 with hX
  have hAX : A * (1 + X) = (2 : Q.x.K) • 1 := by
    rw [← hAA, q22, hB, hX, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sub, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hXd : (1 + X).det = (2 : Q.x.K) ^ M := by
    have h := congrArg Matrix.det hAX
    rwa [Matrix.det_mul, hA, one_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
  have hRW : R ≤ R * R * (W0 * T) := by
    calc R = R * 1 * (1 * 1) := by ring
      _ ≤ R * R * (W0 * T) := by gcongr
  have hXb : HasEntriesNormLe (1 + X) (R * R * W0 * T) := by
    rw [mul_assoc (R * R)]
    refine (HasEntriesNormLe.one (by linarith)).add ((b22.mono hRW).sub ?_)
    refine ((b21.mul hi hR0 hW).mul b32 (mul_nonneg hR0 hW) hR0).mono ?_
    exact le_of_eq (by ring)
  have hA' : HasEntriesNormLe A (CA * T ^ M) := by
    have hadj := hXb.adj (by rw [mul_assoc (R * R)]; linarith)
    have e : A = (((2 : Q.x.K) ^ M)⁻¹ * 2) • (1 + X).adjugate := by
      have h := congrArg (· * (1 + X).adjugate) hAX
      simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hXd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.one_mul] at h
      rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h2), one_smul]
    rw [e]
    refine (hadj.smul _).mono ?_
    rw [Fintype.card_fin, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCA' (by positivity)
  have hB' : HasEntriesNormLe B (CA * R * W0 * T ^ (M + 1)) := by
    rw [hB]
    refine ((hA'.mul (b21.mul hi hR0 hW) (mul_nonneg (zero_le_one.trans hCA) (pow_nonneg (zero_le_one.trans hT) _))
      (mul_nonneg hR0 hW)).neg).mono ?_
    exact le_of_eq (by ring)
  have hT1 : T ≤ T ^ (M + 1) := le_self_pow₀ hT (by omega)
  have hT2 : T ^ M ≤ T ^ (M + 1) := pow_le_pow_right₀ hT (by omega)
  have hCA2 : CA ≤ CA * R * W0 := by
    calc CA = CA * 1 * 1 := by ring
      _ ≤ CA * R * W0 := by gcongr
  have h0 : 0 ≤ CA * R * W0 := by positivity
  refine ⟨hP1.mono ?_, hP2.mono ?_, hA'.mono ?_, hB'.mono ?_, hDd.mono ?_⟩
  · exact mul_le_mul (by linarith) hT1 (by linarith) (by linarith)
  · exact mul_le_mul (by linarith) hT1 (by linarith) (by linarith)
  · exact mul_le_mul (by linarith) hT2 (by positivity) (by linarith)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul (by linarith) hT1 (by linarith) (by linarith)

end ArtinGaloisProofs.InertUnfolding₂
