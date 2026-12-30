import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EulerPolynomials
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_7a
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

lemma O_le (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h : Valued.v (o : Ql B.p) ≤ 1 := o.2.2
  rw [PadicAlgCl.valuation_def] at h
  exact_mod_cast h

lemma fin_ord_norm {p : ℕ} [Fact p.Prime] {x : Ql p} (h : IsOfFinOrder x) : ‖x‖ = 1 := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn.ne').1 (by rw [← norm_pow, e, norm_one])

lemma mu_norm {χ : Arith D} (hμ : IsOfFinOrder χ.μ) (g : WeightGroup D) :
    ‖((χ.μ g : (Ql B.p)ˣ) : Ql B.p)‖ = 1 := by
  refine fin_ord_norm ?_
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, e]; simp

lemma ext_le {χ : Arith D} {f : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (hμ : IsOfFinOrder χ.μ) (x : WeightIwasawaAlgebra D c) :
    ‖f x‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  obtain ⟨y, hy, hn⟩ : ∃ y : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U y = ArtinSoluble.Iwasawa.proj U x ∧ ‖f y‖ ≤ 1 := by
    induction ArtinSoluble.Iwasawa.proj U x using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap c.O _ a * gl g, ?_, ?_⟩
      · rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of]; simp
      · rw [map_mul, norm_mul, hf.1, hf.2.1, mu_norm hμ, mul_one]; exact O_le a
    | add a b ha hb =>
      obtain ⟨y, hy, hn⟩ := ha
      obtain ⟨z, hz, hm⟩ := hb
      exact ⟨y + z, by rw [map_add, hy, hz], by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn hm)⟩
  have h := hU (x - y) (by rw [map_sub, hy, sub_self])
  have e : f x = f (x - y) + f y := by rw [← map_add, sub_add_cancel]
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using h) hn)

lemma norm_levelEvaluation_le_one {χ : Arith D} {n : ℕ} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hf : EvS χ n f) (hμ : IsOfFinOrder χ.μ)
    (x : LevelWeightDiamondAlgebra D c n) : ‖f x‖ ≤ 1 := by
  have hd : ∀ d : DiamondGroupModPow D n, ‖f (LevelWeightDiamondAlgebra.of D c d)‖ = 1 := fun d =>
    fin_ord_norm (f.toMonoidHom.isOfFinOrder
      ((MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)).isOfFinOrder (isOfFinOrder_of_finite d)))
  have : ∀ y : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n), ‖f (y : LevelWeightDiamondAlgebra D c n)‖ ≤ 1 := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ((congrArg norm (map_zero f)).trans norm_zero).le.trans zero_le_one
    | add a b ha hb =>
      exact ((congrArg norm (f.map_add a b)).le.trans (IsUltrametricDist.norm_add_le_max _ _)).trans (max_le ha hb)
    | single d s =>
      have e : (MonoidAlgebra.single d s : LevelWeightDiamondAlgebra D c n) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s * LevelWeightDiamondAlgebra.of D c d := by
        show MonoidAlgebra.single d s = algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) s *
          MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
        simp
      rw [e, map_mul, norm_mul, hd, mul_one]
      exact ext_le hf.1 hμ s
  exact this x

lemma eig_le {p : ℕ} [Fact p.Prime] {N : ℕ} (M : Matrix (Fin N) (Fin N) (Ql p)) (hM : ∀ a b, ‖M a b‖ ≤ 1)
    {t : Ql p} (ht : (M - t • 1).det = 0) : ‖t‖ ≤ 1 := by
  let V : Subring (Ql p) :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => (norm_mul a b).le.trans (mul_le_one₀ ha (norm_nonneg _) hb)
      one_mem' := norm_one.le
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := norm_zero.le.trans zero_le_one
      neg_mem' := fun {a} ha => (norm_neg a).le.trans ha }
  let M' : Matrix (Fin N) (Fin N) V := fun a b => ⟨M a b, hM a b⟩
  refine root_le M.charpoly_monic (fun k => ?_) (t := t) ?_
  · have : M = M'.map V.subtype := rfl
    rw [this, Matrix.charpoly_map, coeff_map]
    exact (M'.charpoly.coeff k).2
  · rw [Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ht,
      mul_zero]

lemma rankAtPoint_comp_levelProj_padic {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (rk : ℕ → ℕ) : rankAtPoint (f.comp (prT D c n)) rk = rk n := by
  have e : ∀ r, f.comp (prT D c n) (ind {m | rk m = r}) = if rk n = r then 1 else 0 := fun r => by
    by_cases hr : rk n = r
    · rw [if_pos hr]; exact (congrArg f (if_pos (c := n ∈ {m | rk m = r}) hr)).trans (map_one f)
    · rw [if_neg hr]; exact (congrArg f (if_neg (c := n ∈ {m | rk m = r}) hr)).trans (map_zero f)
  have h : ∃ r, f.comp (prT D c n) (ind {m | rk m = r}) = 1 := ⟨rk n, by rw [e, if_pos rfl]⟩
  rw [rankAtPoint, dif_pos h, Nat.find_eq_iff]
  exact ⟨by rw [e, if_pos rfl], fun r hr => by rw [e, if_neg (by omega)]; exact zero_ne_one⟩

lemma matrixAtPoint_comp_levelProj_padic {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint (f.comp (prT D c n)) M = ((M n).map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))).submatrix
      (finCongr (rankAtPoint_comp_levelProj_padic f rk')) (finCongr (rankAtPoint_comp_levelProj_padic f rk)) := by
  ext a b
  have h : a.val < rk' n ∧ b.val < rk n :=
    ⟨a.isLt.trans_eq (rankAtPoint_comp_levelProj_padic f rk'), b.isLt.trans_eq (rankAtPoint_comp_levelProj_padic f rk)⟩
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos h]
  rfl

lemma stable_pow {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (N : V →ₗ[L] V) (hN : Function.Injective N) (S : Submodule L V) (hS : ∀ v ∈ S, N v ∈ S) :
    ∀ (k : ℕ) (x : V), (N ^ k) x ∈ S → x ∈ S
  | 0, x, h => h
  | k + 1, x, h => by
    rw [pow_succ, Module.End.mul_apply] at h
    have h1 := stable_pow N hN S hS k (N x) h
    have hi : Function.Injective (N.restrict hS) := fun a b e => Subtype.ext (hN (congrArg Subtype.val e))
    obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 hi ⟨N x, h1⟩
    rw [← hN (congrArg Subtype.val hs)]
    exact s.2

lemma norm_le_one_of_occurs_finiteOrder {n : ℕ} {χ : Arith D} {H : Type} (C : Cx D c H) {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hμ : IsOfFinOrder χ.μ) (hf : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) {i : ℕ}
    (ho : C.OccursInDegree i (f.comp (prT D c n))) (t : AbstractLevelHeckeAlgebra D c n) : ‖f t‖ ≤ 1 := by
  obtain ⟨x, ⟨hx, hg⟩, hxB⟩ := ho
  let T : bT D c := Function.update (0 : ∀ k, AbstractLevelHeckeAlgebra D c k) n t
  have hT : f.comp (prT D c n) T = f t := congrArg f (Function.update_self (β := fun k => AbstractLevelHeckeAlgebra D c k) n t 0)
  obtain ⟨k, hk⟩ := hg T
  rw [hT] at hk
  refine eig_le (matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (T.at m) i) (fun a b => ?_) ?_
  · rw [matrixAtPoint_comp_levelProj_padic]; exact norm_levelEvaluation_le_one hf hμ _
  by_contra hd
  refine hxB (stable_pow (Matrix.mulVecLin ((matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (T.at m) i) - f t • 1))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd))) _ ?_ k x ?_)
  · intro v hv
    cases i with
    | zero =>
      rw [BoundariesAtPoint₂, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    | succ j =>
      rw [BoundariesAtPoint₂, LinearMap.mem_range] at hv ⊢
      obtain ⟨u, rfl⟩ := hv
      refine ⟨((matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (T.at m) j) - f t • 1) *ᵥ u, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        matrixAtPoint_comp_levelProj_padic, matrixAtPoint_comp_levelProj_padic, matrixAtPoint_comp_levelProj_padic, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.map_mul,
        ← Matrix.map_mul, C.opT_isChain n (T.at n) j]
  · rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, Matrix.toLin'_apply]
    exact hk

end ArtinGaloisProofs.F8E_7a
