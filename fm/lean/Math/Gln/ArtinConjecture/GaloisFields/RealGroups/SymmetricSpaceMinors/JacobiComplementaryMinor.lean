import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ka3

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem jacobi (S : n → Prop) [DecidablePred S] (p q : Matrix n n ℂ) (h : p * q = 1) :
    (p.submatrix (fun i : {i // ¬ S i} => i.val) (fun i => i.val)).det =
      p.det * (q.submatrix (fun i : {i // S i} => i.val) (fun i => i.val)).det := by
  set e := Equiv.sumCompl S
  have hP : p.submatrix e e * q.submatrix e e = 1 := by
    rw [submatrix_mul_equiv, h, submatrix_one_equiv]
  set P := p.submatrix e e with hPdef
  set Q := q.submatrix e e with hQdef
  have hPQ := hP
  rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks Q, fromBlocks_multiply, ← fromBlocks_one] at hPQ
  obtain ⟨h1, -, h3, -⟩ := fromBlocks_inj.1 hPQ
  have key : P * fromBlocks Q.toBlocks₁₁ 0 Q.toBlocks₂₁ 1 =
      fromBlocks 1 P.toBlocks₁₂ 0 P.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks P]
    rw [fromBlocks_multiply]
    simp [h1, h3]
  have hd := congrArg det key
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, one_mul] at hd
  have hPd : P.det = p.det := det_submatrix_equiv_self e p
  have hD : P.toBlocks₂₂ = p.submatrix (fun i : {i // ¬ S i} => i.val) (fun i => i.val) := by
    ext i j; simp [P, e, toBlocks₂₂]
  have hE : Q.toBlocks₁₁ = q.submatrix (fun i : {i // S i} => i.val) (fun i => i.val) := by
    ext i j; simp [Q, e, toBlocks₁₁]
  rw [← hD, ← hd, hPd, hE]

theorem one_le_det_one_add (Q : Matrix n n ℂ) (hQ : Q.PosSemidef) : 1 ≤ (1 + Q).det := by
  have hs := hQ.1.spectral_theorem
  set U := hQ.1.eigenvectorUnitary
  set ν := hQ.1.eigenvalues
  have h1 : 1 + Q = (U : Matrix n n ℂ) * diagonal (fun i => 1 + (ν i : ℂ)) * star (U : Matrix n n ℂ) := by
    have : diagonal (fun i => 1 + (ν i : ℂ)) = 1 + diagonal (RCLike.ofReal ∘ ν) := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, one_apply, hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
    conv_lhs => rw [hs]
    simp
  have hU : det (U : Matrix n n ℂ) * det (star (U : Matrix n n ℂ)) = 1 := by
    rw [← det_mul, Unitary.mul_star_self_of_mem U.2, det_one]
  rw [h1, det_mul, det_mul, det_diagonal, mul_comm (det (U : Matrix n n ℂ)), mul_assoc, hU, mul_one]
  have : ∏ i, (1 + (ν i : ℂ)) = ((∏ i, (1 + ν i) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_one, Complex.real_le_real]
  calc (1:ℝ) = ∏ _i : n, (1:ℝ) := by simp
    _ ≤ ∏ i, (1 + ν i) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun i _ => by linarith [hQ.eigenvalues_nonneg i])

theorem det_mono (T X : Matrix n n ℂ) (hT : T.PosSemidef) (hX : X.PosSemidef) :
    T.det ≤ (T + X).det := by
  by_cases h0 : T.det = 0
  · rw [h0]; exact (hT.add hX).det_nonneg
  have hTd : T.PosDef := (hT.posDef_iff_det_ne_zero).2 h0
  have hs := hT.1.spectral_theorem
  set U := hT.1.eigenvectorUnitary
  set ev := hT.1.eigenvalues
  have hev : ∀ i, 0 < ev i := hTd.eigenvalues_pos
  set W : Matrix n n ℂ := (U : Matrix n n ℂ) * diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) with hW
  have hTW : T = W * Wᴴ := by
    conv_lhs => rw [hs]
    rw [hW, conjTranspose_mul, diagonal_conjTranspose]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (U : Matrix n n ℂ), ← Matrix.mul_assoc (diagonal _) (diagonal _),
      diagonal_mul_diagonal, star_eq_conjTranspose]
    congr 3
    ext i
    simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i).le]
    rfl
  have hWu : IsUnit W.det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    apply h0
    rw [hTW, det_mul, hz, zero_mul]
  set Q := W⁻¹ * X * W⁻¹ᴴ
  have hQ : Q.PosSemidef := hX.mul_mul_conjTranspose_same W⁻¹
  have hWW : W * W⁻¹ = 1 := mul_nonsing_inv W hWu
  have hWW' : W⁻¹ᴴ * Wᴴ = 1 := by rw [← conjTranspose_mul, hWW, conjTranspose_one]
  have hTX : T + X = W * (1 + Q) * Wᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← hTW]
    simp only [Q, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  have hdT : T.det = W.det * Wᴴ.det := by rw [hTW, det_mul]
  rw [hTX, det_mul, det_mul, mul_comm W.det, mul_assoc, ← hdT]
  have hT0 : 0 ≤ T.det := hT.det_nonneg
  calc T.det = T.det * 1 := (mul_one _).symm
    _ ≤ T.det * (1 + Q).det := mul_le_mul_of_nonneg_left (one_le_det_one_add Q hQ) hT0
    _ = (1 + Q).det * T.det := mul_comm _ _

def pm (p : Matrix n n ℂ) (S : n → Prop) [DecidablePred S] : ℂ :=
  (p.submatrix (fun i : {i // S i} => i.val) (fun i => i.val)).det

theorem det_sub_congr {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']
    (p : Matrix n n ℂ) (f : m → n) (g : m' → n) (e : m ≃ m') (h : ∀ x, g (e x) = f x) :
    (p.submatrix f f).det = (p.submatrix g g).det := by
  rw [← det_submatrix_equiv_self e (p.submatrix g g)]
  congr 1
  ext i j
  simp [h]

theorem principalMinor_congr (p : Matrix n n ℂ) (S T : n → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ i, S i ↔ T i) : pm p S = pm p T :=
  det_sub_congr p _ _ (Equiv.subtypeEquivRight h) (fun _ => rfl)

theorem fischer_inequality (S : n → Prop) [DecidablePred S] (p : Matrix n n ℂ) (hp : p.PosDef) :
    p.det ≤ pm p S * pm p (fun i => ¬ S i) := by
  set e := Equiv.sumCompl S
  have hP : (p.submatrix e e).PosDef := hp.submatrix e.injective
  set P := p.submatrix e e with hPdef
  have hAeq : P.toBlocks₁₁ = p.submatrix (fun i : {i // S i} => i.val) (fun i => i.val) := by
    ext i j; simp [P, e, toBlocks₁₁]
  have hDeq : P.toBlocks₂₂ = p.submatrix (fun i : {i // ¬ S i} => i.val) (fun i => i.val) := by
    ext i j; simp [P, e, toBlocks₂₂]
  have hA : P.toBlocks₁₁.PosDef := by rw [hAeq]; exact hp.submatrix Subtype.val_injective
  letI : Invertible P.toBlocks₁₁ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hC : P.toBlocks₂₁ = P.toBlocks₁₂ᴴ := by
    ext i j
    simp only [toBlocks₂₁, toBlocks₁₂, conjTranspose_apply, of_apply]
    exact (hP.1.apply _ _).symm
  have hPb : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [← hC]; exact (fromBlocks_toBlocks P).symm
  have hPs : (fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂).PosSemidef := by
    rw [← hPb]; exact hP.posSemidef
  have hT := (PosDef.fromBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ hA).1 hPs
  have hX : (P.toBlocks₁₂ᴴ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂).PosSemidef :=
    hA.posSemidef.inv.conjTranspose_mul_mul_same _
  have hdet : P.det = P.toBlocks₁₁.det *
      (P.toBlocks₂₂ - P.toBlocks₁₂ᴴ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂).det := by
    conv_lhs => rw [hPb]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hmono := det_mono _ _ hT hX
  rw [sub_add_cancel] at hmono
  calc p.det = P.det := (det_submatrix_equiv_self e p).symm
    _ = _ := hdet
    _ ≤ P.toBlocks₁₁.det * P.toBlocks₂₂.det := mul_le_mul_of_nonneg_left hmono hA.det_pos.le
    _ = pm p S * pm p (fun i => ¬ S i) := by rw [hAeq, hDeq]; rfl

theorem fischer_inequality_disjoint (S T : n → Prop) [DecidablePred S] [DecidablePred T] (hST : ∀ i, S i → ¬ T i)
    (p : Matrix n n ℂ) (hp : p.PosDef) :
    pm p (fun i => S i ∨ T i) ≤ pm p S * pm p T := by
  set q := p.submatrix (fun i : {i // S i ∨ T i} => i.val) (fun i : {i // S i ∨ T i} => i.val)
  have hq : q.PosDef := hp.submatrix Subtype.val_injective
  have h := fischer_inequality (fun x : {i // S i ∨ T i} => S x.val) q hq
  have e1 : pm q (fun x : {i // S i ∨ T i} => S x.val) = pm p S := by
    unfold pm
    exact det_sub_congr p _ _
      ⟨fun x => ⟨x.1.1, x.2⟩, fun k => ⟨⟨k.1, Or.inl k.2⟩, k.2⟩, fun _ => rfl, fun _ => rfl⟩
      (fun _ => rfl)
  have e2 : pm q (fun x : {i // S i ∨ T i} => ¬ S x.val) = pm p T := by
    unfold pm
    exact det_sub_congr p _ _
      ⟨fun x => ⟨x.1.1, x.1.2.resolve_left x.2⟩, fun k => ⟨⟨k.1, Or.inr k.2⟩, hST' k⟩,
        fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
  rw [e1, e2] at h
  exact h
where hST' (k : {i // T i}) : ¬ S k.1 := fun hs => hST _ hs k.2

theorem principalMinor_compl_eq_det_mul_conj (S : n → Prop) [DecidablePred S] (p : Matrix n n ℂ)
    (hq : p * p.map (starRingEnd ℂ) = 1) :
    pm p (fun i => ¬ S i) = p.det * starRingEnd ℂ (pm p S) := by
  unfold pm
  rw [jacobi S p _ hq, RingHom.map_det]
  rfl

theorem pm_pos_of_posDef (S : n → Prop) [DecidablePred S] (p : Matrix n n ℂ) (hp : p.PosDef) : 0 < pm p S :=
  (hp.submatrix Subtype.val_injective).det_pos

theorem conj_of_pos {z : ℂ} (hz : 0 < z) : starRingEnd ℂ z = z := by
  rw [Complex.conj_eq_iff_im]; exact (Complex.pos_iff.1 hz).2.symm

theorem pm_compl_eq_of_det_eq_one (S : n → Prop) [DecidablePred S] (p : Matrix n n ℂ) (hp : p.PosDef)
    (hq : p * p.map (starRingEnd ℂ) = 1) (hd : p.det = 1) :
    pm p (fun i => ¬ S i) = pm p S := by
  rw [principalMinor_compl_eq_det_mul_conj S p hq, hd, one_mul, conj_of_pos (pm_pos_of_posDef S p hp)]

theorem one_le_re_principalMinor (S : n → Prop) [DecidablePred S] (p : Matrix n n ℂ) (hp : p.PosDef)
    (hq : p * p.map (starRingEnd ℂ) = 1) (hd : p.det = 1) : 1 ≤ (pm p S).re := by
  have hf := fischer_inequality S p hp
  rw [pm_compl_eq_of_det_eq_one S p hp hq hd, hd] at hf
  have hz := Complex.pos_iff.1 (pm_pos_of_posDef S p hp)
  have h2 := (Complex.le_def.1 hf).1
  simp only [Complex.one_re, Complex.mul_re, ← hz.2] at h2
  nlinarith [hz.1]

end ArtinGaloisProofs.ka3
