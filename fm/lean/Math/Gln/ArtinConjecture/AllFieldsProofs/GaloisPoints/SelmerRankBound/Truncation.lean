import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YCone
open ArtinAllFields.Gal Matrix Finset Polynomial
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin (n + 1) → R}

abbrev sub (y : Mat (n + 1) R) : Mat n R := y.submatrix Fin.castSucc Fin.castSucc

def T (c : R) (g : El (n + 1) R) : El n R := ⟨sub g.y, fun j => g.e j.castSucc * c⟩

theorem cst_cc (i m k : Fin (n + 1)) : cst t i.castSucc m.castSucc k.castSucc = cst (Fin.init t) i m k := by
  simp only [cst, Fin.prod_univ_castSucc, Fin.init, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by omega), mul_one]

theorem wt_cc (i k : Fin (n + 1)) : wt t i.castSucc k.castSucc = wt (Fin.init t) i k := by
  simp only [wt, Fin.prod_univ_castSucc, Fin.init, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by omega), mul_one]

theorem structureConstant_castSucc_castSucc_last (i m : Fin (n + 1)) : cst t i.castSucc m.castSucc (.last _) = wt (Fin.init t) i m := by
  simp only [cst, wt, Fin.prod_univ_castSucc, Fin.init, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by omega), mul_one]
  exact prod_congr rfl fun j _ => if_congr (by omega) rfl rfl

theorem cst_Lcc (i m : Fin (n + 1)) : cst t (.last _) i.castSucc m.castSucc = wt (Fin.init t) m i := by
  rw [cst_symm, structureConstant_castSucc_castSucc_last]

theorem wt_L_mul (i m : Fin (n + 1)) :
    wt (Fin.init t) (.last n) m * wt (Fin.init t) m i = wt (Fin.init t) (.last n) i * cst (Fin.init t) (.last n) m i := by
  rw [wt_mul, mul_comm]

section
variable (h0 : t (.last n) = 0)
include h0

theorem cst_cLc (i k : Fin (n + 1)) : cst t i.castSucc (.last _) k.castSucc = 0 :=
  prod_eq_zero (mem_univ (Fin.last n)) (by rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega), h0])

theorem structureConstant_last_castSucc_last (m : Fin (n + 1)) : cst t (.last _) m.castSucc (.last _) = 0 :=
  prod_eq_zero (mem_univ (Fin.last n)) (by rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega), h0])

theorem wt_Lc (m : Fin (n + 1)) : wt t (.last _) m.castSucc = 0 :=
  prod_eq_zero (mem_univ (Fin.last n)) (by rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega), h0])

theorem sub_twistedMul (y z : Mat (n + 1) R) : sub (triangularAlgebraMul t y z) = triangularAlgebraMul (Fin.init t) (sub y) (sub z) := by
  ext i k
  simp [sub, orderMul_apply, Fin.sum_univ_castSucc, cst_cc, cst_cLc h0]

theorem twistedMul_last_last (y z : Mat (n + 1) R) : triangularAlgebraMul t y z (.last _) (.last _) = y (.last _) (.last _) * z (.last _) (.last _) := by
  simp [orderMul_apply, Fin.sum_univ_castSucc, structureConstant_last_castSucc_last h0]

omit h0 in
theorem toMat_sub (y : Mat (n + 1) R) :
    toMat (Fin.init t) (sub y) = (toMat t y).submatrix Fin.castSucc Fin.castSucc := by
  ext i k; simp [toMat_apply, wt_cc]

theorem minor_cc (j : Fin n) (y : Mat (n + 1) R) :
    minor t j.castSucc y = minor (Fin.init t) j (sub y) * y (.last _) (.last _) := by
  let e : {i : Fin (n + 1) // j.1 < i.1} ⊕ Unit → {i : Fin (n + 1 + 1) // (j.castSucc : Fin (n + 1)).1 < i.1} :=
    Sum.elim (fun i => ⟨i.1.castSucc, by simpa using i.2⟩) fun _ => ⟨.last _, by simp⟩
  have he : Function.Bijective e := by
    constructor
    · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h <;>
        simp_all [e, Subtype.ext_iff, Fin.ext_iff] <;> omega
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact ⟨.inr (), rfl⟩
      | cast i => exact ⟨.inl ⟨i, by simpa using hi⟩, rfl⟩
  rw [minor, ← det_submatrix_equiv_self (Equiv.ofBijective e he)]
  have : (blk t j.castSucc y).submatrix (Equiv.ofBijective e he) (Equiv.ofBijective e he) =
      fromBlocks (blk (Fin.init t) j (sub y)) (of fun i _ => toMat t y i.1.castSucc (.last _)) 0
        (of fun _ _ => y (.last _) (.last _)) := by
    ext (i | i) (k | k) <;> simp [e, blk, toMat_apply, wt_cc, wt_Lc h0]
  rw [this, det_fromBlocks_zero₂₁, det_unique (n := Unit)]
  rfl

theorem defect_cc (j : Fin n) (y z : Mat (n + 1) R) : defect t j.castSucc y z =
    y (.last _) (.last _) * z (.last _) (.last _) * defect (Fin.init t) j (sub y) (sub z) := by
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.counit R
  let s : Fin (n + 1) → MvPolynomial R ℤ := Fin.lastCases 0 fun i => MvPolynomial.X (t i.castSucc)
  have hs : f ∘ s = t := by
    funext i
    induction i using Fin.lastCases <;> simp [f, s, h0]
  have hm (w : Mat (n + 1) R) : (w.map MvPolynomial.X).map f = w := by ext; simp [f]
  have key (Y Z : Mat (n + 1) (MvPolynomial R ℤ)) : defect s j.castSucc Y Z =
      Y (.last _) (.last _) * Z (.last _) (.last _) * defect (Fin.init s) j (sub Y) (sub Z) := by
    have hL : s (.last n) = 0 := by simp [s]
    have hj : s j.castSucc ≠ 0 := by simp [s, MvPolynomial.X_ne_zero]
    have e := minor_algebraMul_eq_mul_add_defect s j.castSucc Y Z
    rw [minor_cc hL, minor_cc hL, minor_cc hL, sub_twistedMul hL, twistedMul_last_last hL, minor_algebraMul_eq_mul_add_defect] at e
    apply mul_left_cancel₀ hj
    rw [show Fin.init s j = s j.castSucc from rfl] at e
    linear_combination -e
  have := congrArg f (key (y.map MvPolynomial.X) (z.map MvPolynomial.X))
  rw [map_defect, hs, hm, hm, map_mul, map_mul, map_defect] at this
  simp only [sub, ← submatrix_map, hm] at this
  rw [this]
  congr 1
  · simp [f]
  · exact congrArg (fun u => defect u j _ _) (funext fun i => congrFun hs i.castSucc)

theorem truncate_gmul {c d : R} {g h : El (n + 1) R} (hc : c * g.y (.last _) (.last _) = 1) (hd : d * h.y (.last _) (.last _) = 1) :
    T (c * d) (groupLaw₂ t g h) = groupLaw₂ (Fin.init t) (T c g) (T d h) := by
  refine El.ext (sub_twistedMul h0 _ _) (funext fun j => ?_)
  simp only [T, groupLaw₂, minor_cc h0, defect_cc h0]
  simp only [show Fin.init t j = t j.castSucc from rfl]
  linear_combination
    (defect (Fin.init t) j (sub g.y) (sub h.y) * h.y (.last _) (.last _) * d +
      minor (Fin.init t) j (sub g.y) * h.e j.castSucc * d) * hc +
    (defect (Fin.init t) j (sub g.y) (sub h.y) + g.e j.castSucc * minor (Fin.init t) j (sub h.y) * c) * hd

theorem sub_opow (y : Mat (n + 1) R) (i : ℕ) : sub (opow t y i) = opow (Fin.init t) (sub y) i := by
  induction i with
  | zero => simp [submatrix_one _ (Fin.castSucc_injective _)]
  | succ i ih => rw [opow_succ, opow_succ, sub_twistedMul h0, ih]

theorem sub_orderPolyShift (η : Fin (n + 1 + 1) → R) (y : Mat (n + 1) R) :
    sub (orderPolyShift t η y) = orderPolyShift (Fin.init t) (fun i : Fin (n + 1) => ((∑ a, Polynomial.C (η a) * X ^ a.1) %ₘ
      (toMat (Fin.init t) (sub y) - 1).charpoly).coeff i.1) (sub y) := by
  set t' := Fin.init t
  set q : R[X] := ∑ a, Polynomial.C (η a) * X ^ a.1
  have hsub : sub (y - 1) = sub y - 1 := by
    ext; simp [sub, one_apply]
  have hmat : toMat t' (sub y) - 1 = toMat t' (sub y - 1) := by
    ext i k; rcases eq_or_ne i k with rfl | h <;> simp [toMat_apply, mul_sub, *]
  apply (Ot.of t').injective
  rw [show sub (orderPolyShift t η y) = ∑ a, η a • opow t' (sub y - 1) a.1 by
    ext i k
    simp only [orderPolyShift, sub, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact sum_congr rfl fun a _ => by rw [← hsub, ← sub_opow h0]; rfl]
  rw [orderPolyShift, map_sum, map_sum]
  simp only [map_smul, Ot.of_opow]
  rw [hmat]
  set c := (toMat t' (sub y - 1)).charpoly
  have hc : c.Monic := charpoly_monic _
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (Ot t')
    exact Subsingleton.elim _ _
  have hd : (q %ₘ c).natDegree < n + 1 := by
    have := natDegree_modByMonic_lt q hc (by
      intro h; have := congrArg natDegree h; simp [c, charpoly_natDegree_eq_dim] at this)
    simpa [c, charpoly_natDegree_eq_dim] using this
  calc _ = aeval (Ot.of t' (sub y - 1)) q := by simp [q, Algebra.smul_def]
    _ = aeval (Ot.of t' (sub y - 1)) (q %ₘ c) := (aeval_modByMonic_eq_self_of_root (Ot.aeval_charpoly t' _)).symm
    _ = _ := by rw [aeval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range (fun i => (q %ₘ c).coeff i • Ot.of t' (sub y - 1) ^ i)]

omit h0 in
theorem T_one : T (1 : R) (1 : El (n + 1) R) = 1 :=
  El.ext (submatrix_one _ (Fin.castSucc_injective _)) (funext fun j => by simp [T])

omit h0 in
theorem IsUni.sub {up : Bool} {k : Mat (n + 1) R} (hk : IsUni up k) : IsUni up (sub k) :=
  ⟨fun i l h => hk.1 _ _ (by cases up <;> simpa [Out] using h), fun i => hk.2 _⟩

theorem truncate_unipotentInv {up : Bool} {k : Mat (n + 1) R} (hk : IsUni up k) :
    T 1 ⟨uinv t k, 0⟩ = ⟨uinv (Fin.init t) (sub k), 0⟩ ∧ uinv t k (.last _) (.last _) = 1 := by
  obtain ⟨u, a, -⟩ := IsUni.uinv t hk
  refine ⟨?_, u.2 _⟩
  have e := congrArg (T (1 * 1)) a
  rw [truncate_gmul h0 (by simp [u.2]) (by simp [hk.2]), mul_one, T_one] at e
  have h' : T 1 (⟨k, 0⟩ : El (n + 1) R) = ⟨sub k, 0⟩ := El.ext rfl (funext fun j => by simp [T])
  rw [h'] at e
  obtain ⟨-, -, b⟩ := IsUni.uinv (Fin.init t) (IsUni.sub hk)
  calc _ = groupLaw₂ (Fin.init t) (T 1 ⟨uinv t k, 0⟩) (groupLaw₂ (Fin.init t) ⟨sub k, 0⟩ ⟨uinv (Fin.init t) (sub k), 0⟩) := by
        rw [b, groupMul_one]
    _ = _ := by rw [← groupMul_assoc, e, one_groupMul]

theorem T_uconj {up : Bool} {k : Mat (n + 1) R} (hk : IsUni up k) {c : R} {g : El (n + 1) R}
    (hc : c * g.y (.last _) (.last _) = 1) :
    T c (unipotentConj t k g) = unipotentConj (Fin.init t) (sub k) (T c g) ∧
      (unipotentConj t k g).y (.last _) (.last _) = g.y (.last _) (.last _) := by
  obtain ⟨e, d⟩ := truncate_unipotentInv h0 hk
  have h' : T 1 (⟨k, 0⟩ : El (n + 1) R) = ⟨sub k, 0⟩ := El.ext rfl (funext fun j => by simp [T])
  refine ⟨?_, by simp [unipotentConj, twistedMul_last_last h0, d, hk.2]⟩
  rw [unipotentConj, unipotentConj, ← e, ← h', ← truncate_gmul h0 (by simp [d]) hc, ← truncate_gmul h0 (by simp [twistedMul_last_last h0, d, hc]) (by simp [hk.2]),
    one_mul, mul_one]

end

theorem map_sub_comm₂ (f : R →+* R') (y : Mat (n + 1) R) : (sub y).map f = sub (y.map f) := rfl

end ArtinAllFieldsProofs.YCone
