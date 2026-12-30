import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.TensorLinearAlgebra

set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Kronecker

noncomputable section
namespace ArtinGaloisProofs.WeilDeligneProjectionFormula

def IsRestrictionIsomorphic {x y : LF} {n m : ℕ} (e : Ext x y) (V : WD x n) (U : WD y m) : Prop :=
  ∃ (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ), X * Y = 1 ∧ Y * X = 1 ∧
    U.N * X = X * V.N ∧ ∀ w' w, e.Im w' w → U.ρ w' * X = X * V.ρ w

section
variable {x y : LF} {n m : ℕ} {e : Ext x y}

theorem restriction_matrices_of_isRes {V : WD x n} {U : WD y m} (h : n = m) (hr : WD.IsRes e (h ▸ V : WD x m) U) : IsRestrictionIsomorphic e V U := by
  subst h
  obtain ⟨X, h1, h2⟩ := hr
  exact ⟨X.val, X⁻¹.val, X.mul_inv, X.inv_mul, h1, h2⟩

theorem isRes_of_restriction_matrices {V : WD x n} {U : WD y m} (h : n = m) (hr : IsRestrictionIsomorphic e V U) : WD.IsRes e (h ▸ V : WD x m) U := by
  subst h
  obtain ⟨X, Y, a, b, h1, h2⟩ := hr
  exact ⟨⟨X, Y, a, b⟩, h1, h2⟩

theorem flip_eq {X : Matrix (Fin m) (Fin n) ℂ} {Y : Matrix (Fin n) (Fin m) ℂ} (a : X * Y = 1) (b : Y * X = 1)
    {P : Mat m} {Q : Mat n} (h : P * X = X * Q) : Y * P = Q * Y := by
  calc Y * P = Y * (P * X) * Y := by simp [Matrix.mul_assoc, a]
    _ = _ := by rw [h, ← Matrix.mul_assoc, b, Matrix.one_mul]

end

theorem isTen_of_restriction {x y : LF} {e : Ext x y} {a b c a' b' c' : ℕ} {A : WD x a} {B : WD x b} {C : WD x c} {A' : WD y a'}
    {B' : WD y b'} {C' : WD y c'} (hI : ∀ w', ∃ w, e.Im w' w) (hd : c' = a' * b') (h : A.IsTensorProductWD B C) (hA : IsRestrictionIsomorphic e A A')
    (hB : IsRestrictionIsomorphic e B B') (hC : IsRestrictionIsomorphic e C C') : A'.IsTensorProductWD B' C' := by
  obtain ⟨-, T, S, hT⟩ := exists_tensor_matrices_of_isTensor h
  obtain ⟨Xa, Ya, a1, a2, a3, a4⟩ := hA
  obtain ⟨Xb, Yb, b1, b2, b3, b4⟩ := hB
  obtain ⟨Xc, Yc, c1, c2, c3, c4⟩ := hC
  refine isTensor_of_tensor_matrices (T := Xc * (T * (Ya ⊗ₖ Yb))) (S := (Xa ⊗ₖ Xb) * (S * Yc)) hd ⟨?_, ?_, ?_, fun w' => ?_⟩
  · simp only [Matrix.mul_assoc, km, a2, b2, Matrix.one_kronecker_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc T, hT.ts, Matrix.one_mul, c1]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yc, c2, Matrix.one_mul, ← Matrix.mul_assoc S, hT.st, Matrix.one_mul, ← Matrix.mul_kronecker_mul, a1, b1,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_assoc, c3, Matrix.mul_assoc, ← Matrix.mul_assoc C.N, hT.hN]
    simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      flip_eq a1 a2 a3, flip_eq b1 b2 b3]
  · obtain ⟨w, hw⟩ := hI w'
    rw [← Matrix.mul_assoc, c4 _ _ hw, Matrix.mul_assoc, ← Matrix.mul_assoc (C.ρ w), hT.hr]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, flip_eq a1 a2 (a4 _ _ hw), flip_eq b1 b2 (b4 _ _ hw)]

theorem isSum_restriction {x y : LF} {e : Ext x y} {ι : Type} [Fintype ι] {d d' : ι → ℕ} {c c' : ℕ} {V : ∀ i, WD x (d i)}
    {V' : ∀ i, WD y (d' i)} {C : WD x c} {C' : WD y c'} (hI : ∀ w', ∃ w, e.Im w' w) (hd : c' = ∑ i, d' i)
    (h : WD.IsSum V 0 C) (hV : ∀ i, IsRestrictionIsomorphic e (V i) (V' i)) (hC : IsRestrictionIsomorphic e C C') : WD.IsSum V' 0 C' := by
  obtain ⟨-, j, hs, hj⟩ := h
  choose X Y a1 a2 a3 a4 using hV
  obtain ⟨Xc, Yc, c1, c2, c3, c4⟩ := hC
  refine ⟨hd, fun i => Xc * (j i * Y i), ?_, fun i => ⟨?_, fun w' => ?_⟩⟩
  · refine (top_iff _).2 fun z hz => ?_
    have h0 := (top_iff _).1 hs (z ᵥ* Xc) fun i => by
      have := hz i
      have h5 := congrArg (fun u => u ᵥ* X i) this
      simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc, a2 i] using h5
    rw [← Matrix.vecMul_one z, ← c1, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
  · rw [← Matrix.mul_assoc, c3, Matrix.mul_assoc, ← Matrix.mul_assoc C.N, (hj i).1]
    simp only [Matrix.mul_assoc, flip_eq (a1 i) (a2 i) (a3 i)]
  · obtain ⟨w, hw⟩ := hI w'
    have h1 : C.ρ w * j i = j i * (V i).ρ w := by have := (hj i).2 w; simpa [nrm] using this
    have : C'.ρ w' * (Xc * (j i * Y i)) = Xc * (j i * Y i) * (V' i).ρ w' := by
      rw [← Matrix.mul_assoc, c4 _ _ hw, Matrix.mul_assoc, ← Matrix.mul_assoc (C.ρ w), h1]
      simp only [Matrix.mul_assoc, flip_eq (a1 i) (a2 i) (a4 i _ _ hw)]
    simpa [nrm] using this

theorem restriction_matrices_trans {x y z : LF} {e0 : Ext x y} {e1 : Ext y z} {e : Ext x z} {a b c : ℕ} {A : WD x a} {B : WD y b}
    {C : WD z c} (hlift : ∀ w' w, e.Im w' w → ∃ u, e1.Im w' u ∧ e0.Im u w) (h0 : IsRestrictionIsomorphic e0 A B) (h1 : IsRestrictionIsomorphic e1 B C) :
    IsRestrictionIsomorphic e A C := by
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := h0
  obtain ⟨X', Y', b1, b2, b3, b4⟩ := h1
  refine ⟨X' * X, Y * Y', ?_, ?_, ?_, fun w' w hw => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, a1, Matrix.one_mul, b1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', b2, Matrix.one_mul, a2]
  · rw [← Matrix.mul_assoc, b3, Matrix.mul_assoc, a3, Matrix.mul_assoc]
  · obtain ⟨u, hu, hu'⟩ := hlift w' w hw
    rw [← Matrix.mul_assoc, b4 _ _ hu, Matrix.mul_assoc, a4 _ _ hu', Matrix.mul_assoc]

theorem proj {x : LF} {ι : Type} [Fintype ι] {y : ι → LF} {e : ∀ i, Ext x (y i)} {a a' m l n z : ℕ} {A : WD x a}
    {A' : ∀ i, WD (y i) a'} {V : ∀ i, WD (y i) m} {B : ∀ i, WD (y i) l} {U : WD x n} {Z : WD x z} (ha : a = a')
    (hr : ∀ i, IsRestrictionIsomorphic (e i) A (A' i)) (hT : ∀ i, (A' i).IsTensorProductWD (V i) (B i)) (hI : WD.IsInd e V U) (hU : A.IsTensorProductWD U Z) :
    WD.IsInd e B Z := by
  obtain ⟨hn, j, hs, hj⟩ := hI
  obtain ⟨hz, T, S, hTU⟩ := exists_tensor_matrices_of_isTensor hU
  choose X Y a1 a2 a3 a4 using hr
  choose hl Ti Si hTi using fun i => exists_tensor_matrices_of_isTensor (hT i)
  refine ⟨?_, fun i => T * ((Y i ⊗ₖ j i) * Si i), ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · rw [hz, hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hl i, ha, mul_left_comm]
  · refine (iSup_range_eq_top_iff_vecMul _).2 fun c hc => vec_zero hTU ?_
    have h0 := (iSup_range_eq_top_iff_vecMul _).1 hs
    funext p
    refine congrFun (h0 (fun b => (c ᵥ* T) (p.1, b)) fun i w => ?_) p.2
    have h1 : c ᵥ* (T * ((A.ρ w * Y i) ⊗ₖ (U.ρ w * j i))) = 0 := by
      refine cancel (hTi i).st ?_
      have := hc i w
      rw [← Matrix.mul_assoc, hTU.hr] at this
      simpa only [Matrix.mul_assoc, km] using this
    rw [← Matrix.vecMul_vecMul, vecMul_kronecker] at h1
    have h2 : (A.ρ w * Y i)ᵀ * Matrix.of (fun u v => (c ᵥ* T) (u, v)) * (U.ρ w * j i) = 0 :=
      Matrix.ext fun u v => congrFun h1 (u, v)
    have h3 : (A.ρ w * Y i) * (X i * A.ρ w⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y i), a2, Matrix.one_mul, ← map_mul, mul_inv_cancel, map_one]
    have h4 := congrArg (fun M => (X i * A.ρ w⁻¹)ᵀ * M) h2
    rw [Matrix.mul_zero, ← Matrix.mul_assoc _ _ (U.ρ w * j i), ← Matrix.mul_assoc _ (A.ρ w * Y i)ᵀ, ← Matrix.transpose_mul, h3,
      Matrix.transpose_one,
      Matrix.one_mul] at h4
    funext k
    exact congrFun (congrFun h4 p.1) k
  · rw [← Matrix.mul_assoc, hTU.hN]
    simp only [Matrix.mul_assoc, (hTi i).sN, Matrix.add_mul, Matrix.mul_add, km, (hj i).1, Matrix.one_mul, Matrix.mul_one,
      flip_eq (a1 i) (a2 i) (a3 i)]
  · rw [← Matrix.mul_assoc, hTU.hr]
    simp only [Matrix.mul_assoc, (hTi i).sr, km, (hj i).2 _ _ hw, flip_eq (a1 i) (a2 i) (a4 i _ _ hw)]

def comp {x y z : LF} (e0 : Ext x y) (e1 : Ext y z) : Ext x z where
  f := e1.f.comp e0.f
  cont := e1.cont.comp e0.cont
  b := e0.b.trans e1.b
  comm a := by simp [e0.comm, e1.comm]

theorem comp_deg {x y z : LF} (e0 : Ext x y) (e1 : Ext y z) : (comp e0 e1).deg = e0.deg * e1.deg := by
  let _ := e0.f.toAlgebra
  let _ := e1.f.toAlgebra
  let _ : Algebra x.K z.K := (e1.f.comp e0.f).toAlgebra
  have : IsScalarTower x.K y.K z.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank x.K y.K z.K).symm

theorem lift_im {x y z : LF} {e0 : Ext x y} {e1 : Ext y z} {e : Ext x z} (hb : ∀ a, e.b a = e1.b (e0.b a))
    (hI : ∀ w', ∃ u, e1.Im w' u) {w' : z.W} {w : x.W} (hw : e.Im w' w) : ∃ u, e1.Im w' u ∧ e0.Im u w := by
  obtain ⟨u, hu⟩ := hI w'
  refine ⟨u, hu, fun a => e1.b.injective ?_⟩
  rw [hu, ← hb, ← hb, hw]

theorem ind_trans (hS : ∀ (x y : LF) (e : Ext x y) (w' : y.W), ∃ w, e.Im w' w) {x : LF} {ι : Type} [Fintype ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] {y : ι → LF} {z : ∀ i, κ i → LF} {e0 : ∀ i, Ext x (y i)}
    {e1 : ∀ i k, Ext (y i) (z i k)} {a b c : ℕ} {A : WD x a} {B : ∀ i, WD (y i) b} {C : ∀ i k, WD (z i k) c}
    (h0 : WD.IsInd e0 B A) (h1 : ∀ i, WD.IsInd (e1 i) (C i) (B i)) :
    WD.IsInd (fun p : Σ i, κ i => comp (e0 p.1) (e1 p.1 p.2)) (fun p => C p.1 p.2) A := by
  obtain ⟨hn, j, hs, hj⟩ := h0
  choose hb j' hs' hj' using h1
  refine ⟨?_, fun p => j p.1 * j' p.1 p.2, ?_, fun p => ⟨?_, fun w' w hw => ?_⟩⟩
  · rw [hn, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [comp_deg, mul_assoc]
  · refine (iSup_range_eq_top_iff_vecMul _).2 fun v hv => ?_
    refine (iSup_range_eq_top_iff_vecMul _).1 hs v fun i w0 => ?_
    refine (iSup_range_eq_top_iff_vecMul _).1 (hs' i) _ fun k u => ?_
    obtain ⟨w1, hw1⟩ := hS _ _ (e0 i) u
    have := hv ⟨i, k⟩ (w0 * w1)
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc (j i), ← (hj i).2 u w1 hw1,
      Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul]
    exact this
  · rw [← Matrix.mul_assoc, (hj _).1, Matrix.mul_assoc, (hj' _ _).1, Matrix.mul_assoc]
  · obtain ⟨u, hu, hu'⟩ := lift_im (e0 := e0 p.1) (e1 := e1 p.1 p.2) (fun a => rfl) (hS _ _ _) hw
    rw [← Matrix.mul_assoc, (hj _).2 _ _ hu', Matrix.mul_assoc, (hj' _ _).2 _ _ hu, Matrix.mul_assoc]

theorem ind_reindex {x : LF} {ι κ : Type} [Fintype ι] [Fintype κ] (σ : κ ≃ ι) {y : ι → LF} {e : ∀ i, Ext x (y i)}
    {m n : ℕ} {V : ∀ i, WD (y i) m} {U : WD x n} (h : WD.IsInd e V U) :
    WD.IsInd (fun k => e (σ k)) (fun k => V (σ k)) U := by
  obtain ⟨hn, j, hs, hj⟩ := h
  refine ⟨hn.trans (σ.sum_comp fun i => (e i).deg * m).symm, fun k => j (σ k), ?_, fun k => hj (σ k)⟩
  exact (σ.iSup_comp (g := fun i => ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin)).trans hs

theorem ind_iso {x : LF} {ι : Type} [Fintype ι] {y : ι → LF} {e : ∀ i, Ext x (y i)}
    {m n : ℕ} {V : ∀ i, WD (y i) m} {U U' : WD x n} (h : WD.IsInd e V U) (hi : U.Iso U') : WD.IsInd e V U' := by
  obtain ⟨hn, j, hs, hj⟩ := h
  obtain ⟨X, x1, x2⟩ := hi
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · refine (iSup_range_eq_top_iff_vecMul _).2 fun c hc => ?_
    have h0 := (iSup_range_eq_top_iff_vecMul _).1 hs (c ᵥ* X.val) fun i w => by
      have := hc i w
      rwa [← Matrix.mul_assoc, x2, Matrix.mul_assoc, ← Matrix.vecMul_vecMul] at this
    rw [← Matrix.vecMul_one c, ← X.mul_inv, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
  · rw [← Matrix.mul_assoc, x1, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, x2, Matrix.mul_assoc, (hj i).2 w' w hw, Matrix.mul_assoc]

end ArtinGaloisProofs.WeilDeligneProjectionFormula
end
