import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.MatrixUnits
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.IdempotentLifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.TraceFormQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open ArtinAllFields.EF.RankInduction₂ Matrix Polynomial

section ConstTuplePoly
variable {k : Type} [Field k]
variable {B : Type} [Ring B] [Algebra (DualNumber k) B] (D : B →ₗ[(DualNumber k)] (DualNumber k)) (u : B)

noncomputable def ConstTuplePoly : ℕ → (DualNumber k)[X]
  | 0 => 1
  | m + 1 => C (D (u * aeval u (ConstTuplePoly m))) - C ((m + 1 : ℕ) : (DualNumber k)) * X * ConstTuplePoly m

theorem W_const (hD : ∀ x y, D (x * y) = D (y * x)) : ∀ m, W D m (fun _ => u) = aeval u (ConstTuplePoly D u m) := by
  intro m
  induction m with
  | zero => simp [W_zero, ConstTuplePoly]
  | succ m ih =>
    rw [W_succ]
    have h1 : frobSum D (m + 1) (fun _ => u) = D (u * W D m (fun _ => u)) := by
      rw [← hole D hD]; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [Fin.removeNth_fun_const, h1, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [ConstTuplePoly, map_sub, map_mul, aeval_C, aeval_X, nsmul_eq_mul, map_natCast, mul_assoc]

theorem constTuplePoly_deg : ∀ m, (ConstTuplePoly D u m).natDegree ≤ m ∧ (ConstTuplePoly D u m).coeff m = (-1) ^ m * (m.factorial : (DualNumber k)) := by
  intro m
  induction m with
  | zero => simp [ConstTuplePoly]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp only [ConstTuplePoly]
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [mul_assoc]
      refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]; omega
    · simp only [ConstTuplePoly, coeff_sub, coeff_C, mul_assoc, coeff_C_mul, coeff_X_mul, h2, Nat.succ_ne_zero, if_false]
      push_cast [Nat.factorial_succ]
      ring
end ConstTuplePoly

section Final
variable {G k : Type} [Group G] [Field k] [CharZero k]

theorem ringHom_ext_aeval {M : Type} [Ring M] [Algebra k M] {B : Type} [Ring B] [Algebra (DualNumber k) B]
    (ρ : B →+* M) (hρa : ∀ r : (DualNumber k), ρ (algebraMap (DualNumber k) B r) = algebraMap k M r.fst) (u : B) (p : (DualNumber k)[X]) :
    ρ (aeval u p) = aeval (ρ u) (polynomialFstHom (k := k) p) := by
  have : ρ.comp (aeval u).toRingHom = (aeval (ρ u)).toRingHom.comp (polynomialFstHom (k := k)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [hρa]
    · simp
  exact congrArg (fun f => f p) this

theorem aeval_diagonal {n : ℕ} (lam : Fin n → k) (q : k[X]) :
    aeval (diagonal lam) q = diagonal fun j => q.eval (lam j) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, diagonal_add]
    congr 1; funext j; simp
  | monomial d a =>
    rw [aeval_monomial, algebraMap_eq_diagonal, diagonal_pow, diagonal_mul_diagonal]
    congr 1; funext j; simp [eval_monomial]

theorem main_fin (m : ℕ) (ρ : G →* Matrix (Fin (m + 1)) (Fin (m + 1)) k)
    (s : Submodule.span k (Set.range ρ) = ⊤) (τ : G → k) (c : ∀ g h, τ (g * h) = τ (h * g))
    (H : ∀ g : Fin (m + 2) → G,
      frobSum (fun g => (TrivSqZeroExt.inl (ρ g).trace + TrivSqZeroExt.inr (τ g) : (DualNumber k))) (m + 2) g = 0)
    (h1 : τ 1 = 0) :
    ∃ d : G → Matrix (Fin (m + 1)) (Fin (m + 1)) k, (∀ g h, d (g * h) = d g * ρ h + ρ g * d h) ∧
      (∀ g, (d g).trace = τ g) ∧
      ∀ i j, (fun g => d g i j) ∈ Submodule.span k {f | ∃ x, f = (fun g => τ (x * g)) ∨ f = fun g => (ρ (x * g)).trace} := by
  classical
  set Dg : G → (DualNumber k) := fun g => TrivSqZeroExt.inl (ρ g).trace + TrivSqZeroExt.inr (τ g) with hDg
  have hc : ∀ g h, Dg (g * h) = Dg (h * g) := by
    intro g h; simp only [hDg, map_mul, Matrix.trace_mul_comm (ρ g), c]
  have hDc := Dh_mul_comm Dg hc
  have hFA := fs_vanish Dg hc (m + 1) H
  set ρε : G →* Matrix (Fin (m + 1)) (Fin (m + 1)) (DualNumber k) := (TrivSqZeroExt.inlHom k k).mapMatrix.toMonoidHom.comp ρ
  set ρh : MonoidAlgebra (DualNumber k) G →+* Matrix (Fin (m + 1)) (Fin (m + 1)) k :=
    (TrivSqZeroExt.fstHom k k k).toRingHom.mapMatrix.comp (MonoidAlgebra.lift (DualNumber k) (Matrix (Fin (m + 1)) (Fin (m + 1)) (DualNumber k)) G ρε).toRingHom with hρh
  have ρh_single : ∀ g r, ρh (MonoidAlgebra.single g r) = r.fst • ρ g := by
    intro g r; ext i j; simp [hρh, ρε, MonoidAlgebra.lift_single]
  have ρh_smul : ∀ (r : (DualNumber k)) (a : MonoidAlgebra (DualNumber k) G), ρh (r • a) = r.fst • ρh a := by
    intro r a; ext i j; simp [hρh, map_smul]
  have ρh_tr : ∀ a, (ρh a).trace = (GroupAlgebraLinearForm Dg a).fst := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [map_add, trace_add, ha, ha', map_add, TrivSqZeroExt.fst_add]
    | single g r =>
      rw [ρh_single, trace_smul, Dh_single_eq_mul]
      simp [hDg]
  have ρh_surj : Function.Surjective ρh := by
    intro M
    have hM : M ∈ Submodule.span k (Set.range ρ) := s ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ⟨MonoidAlgebra.single g 1, by rw [ρh_single]; simp⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx; exact ⟨TrivSqZeroExt.inl r • a, by rw [ρh_smul, ha]; simp⟩
  have hρker : ∀ a, (∀ x, GroupAlgebraLinearForm Dg (x * a) = 0) → ρh a = 0 := by
    intro a ha
    ext i j
    obtain ⟨x, hx⟩ := ρh_surj (single j i 1)
    have := congrArg TrivSqZeroExt.fst (ha x)
    rw [← ρh_tr, map_mul, hx, trace_single_mul] at this
    simpa using this
  set Db := QuotientTraceForm (GroupAlgebraLinearForm Dg) hDc
  have hDbc := Dq_mul_comm (GroupAlgebraLinearForm Dg) hDc
  have hW : ∀ v : Fin (m + 1) → (con (GroupAlgebraLinearForm Dg) hDc).Quotient, W Db (m + 1) v = 0 :=
    W_eq_zero_of Db hDbc (eq_zero_of_Dq_mul_eq_zero (GroupAlgebraLinearForm Dg) hDc) (m + 1) (frobSum_Dq_eq_zero (GroupAlgebraLinearForm Dg) hDc (m + 1) hFA)
  set mk := (con (GroupAlgebraLinearForm Dg) hDc).mkₐ (DualNumber k)
  set ρb := ρq (GroupAlgebraLinearForm Dg) hDc ρh hρker
  have ρb_mk : ∀ a, ρb (mk a) = ρh a := ρq_mk (GroupAlgebraLinearForm Dg) hDc ρh hρker
  have Db_mk : ∀ a, Db (mk a) = GroupAlgebraLinearForm Dg a := quotientTraceForm_mk (GroupAlgebraLinearForm Dg) hDc
  have hρbs : Function.Surjective ρb := by
    intro M; obtain ⟨a, rfl⟩ := ρh_surj M; exact ⟨mk a, ρb_mk a⟩
  have hρba : ∀ r : (DualNumber k), ρb (algebraMap (DualNumber k) _ r) = algebraMap k _ r.fst := by
    intro r
    rw [← AlgHom.commutes mk, ρb_mk, MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ρh_single, map_one, Algebra.algebraMap_eq_smul_one]
  have htrb : ∀ b, (ρb b).trace = (Db b).fst := by
    intro b; obtain ⟨a, rfl⟩ := RingCon.mkₐ_surjective (α := (DualNumber k)) (con (GroupAlgebraLinearForm Dg) hDc) b
    rw [ρb_mk, Db_mk, ρh_tr]
  have hD1 : Db 1 = ((m + 1 : ℕ) : (DualNumber k)) := by
    rw [← map_one mk, Db_mk, MonoidAlgebra.one_def, Dh_single_eq_mul, one_mul]
    simp only [hDg, map_one, trace_one, Fintype.card_fin, h1]
    ext <;> simp
  set lam : Fin (m + 1) → k := fun j => ((j : ℕ) : k) with hlam
  have hl : Function.Injective lam := fun a b h => Fin.ext (by simpa [hlam] using h)
  obtain ⟨u, hu⟩ := hρbs (diagonal lam)
  set P := ConstTuplePoly Db u (m + 1)
  have hP0 : aeval u P = 0 := by rw [← W_const Db u hDbc, hW]
  have hPe : ∀ j, (polynomialFstHom P).eval (lam j) = 0 := by
    intro j
    have := congrArg ρb hP0
    rw [ringHom_ext_aeval ρb hρba, hu, map_zero, aeval_diagonal] at this
    simpa using congrFun (congrFun this j) j
  have hdeg : (polynomialFstHom P).natDegree ≤ m + 1 := natDegree_map_le.trans (constTuplePoly_deg Db u (m + 1)).1
  have hcoef : (polynomialFstHom P).coeff (m + 1) = (-1) ^ (m + 1) * ((m + 1).factorial : k) := by
    simp only [polynomialFstHom, coe_mapRingHom, coeff_map]
    rw [show P.coeff (m + 1) = _ from (constTuplePoly_deg Db u (m + 1)).2]
    simp
  have hc0 : (-1) ^ (m + 1) * ((m + 1).factorial : k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hPn := eq_C_mul_nodal_of_eval_eq_zero hl (polynomialFstHom P) hdeg _ hcoef hc0 hPe
  obtain ⟨ho1, ho2⟩ := orth_of u hl P hP0 _ hc0 hPn
  set v : Fin m → (con (GroupAlgebraLinearForm Dg) hDc).Quotient := fun i => aeval u (eP lam i.succ)
  have hv : Orth v := ⟨fun i j hij => ho1 _ _ (fun e => hij (Fin.succ_injective _ e)), fun i => ho2 _⟩
  have hρv : ∀ i, ρb (v i) = single i.succ i.succ 1 := by
    intro i
    rw [ringHom_ext_aeval ρb hρba, hu, aeval_diagonal]
    simp only [eval_polyFst_eP hl]
    rw [← diagonal_single]
    congr 1
    funext l
    simp [Pi.single_apply]
  obtain ⟨E, hmul, hone, htrE, hfstE⟩ := exists_units Db hDbc m hW ρb hρbs hρba htrb v hv hρv hD1
  set ρt : G → Matrix (Fin (m + 1)) (Fin (m + 1)) (DualNumber k) :=
    fun g => Matrix.of fun j l => Db (mk (MonoidAlgebra.single g 1) * E l j) with hρt
  have ρt_mul : ∀ g h, ρt (g * h) = ρt g * ρt h := by
    intro g h
    have : mk (MonoidAlgebra.single (g * h) 1) = mk (MonoidAlgebra.single g 1) * mk (MonoidAlgebra.single h 1) := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
    simp only [hρt, this, hmul]
  have ρt_fst : ∀ g j l, (ρt g j l).fst = ρ g j l := by
    intro g j l
    simp only [hρt, of_apply, hfstE, ρb_mk, ρh_single]
    simp
  refine ⟨fun g => Matrix.of fun j l => (ρt g j l).snd, ?_, ?_, ?_⟩
  · intro g h
    ext j l
    simp only [of_apply, ρt_mul, Matrix.add_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      Finset.sum_add_distrib, ρt_fst]
    rw [add_comm]
  · intro g
    simp only [trace, diag, of_apply]
    rw [← TrivSqZeroExt.snd_sum]
    simp only [hρt, of_apply]
    rw [htrE, Db_mk, Dh_single_eq_mul, one_mul]
    simp [hDg]
  · intro i j
    obtain ⟨a, ha⟩ := RingCon.mkₐ_surjective (α := (DualNumber k)) (con (GroupAlgebraLinearForm Dg) hDc) (E j i)
    have e : (fun g => (ρt g i j).snd) = fun g => (GroupAlgebraLinearForm Dg (MonoidAlgebra.single g 1 * a)).snd := by
      funext g; simp only [hρt, of_apply]; rw [← ha, ← map_mul, Db_mk]
    simp only [of_apply]
    rw [e]
    clear e ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, map_zero, TrivSqZeroExt.snd_zero]; exact Submodule.zero_mem _
    | add a a' ha ha' =>
      have : (fun g => (GroupAlgebraLinearForm Dg (MonoidAlgebra.single g 1 * (a + a'))).snd) =
          (fun g => (GroupAlgebraLinearForm Dg (MonoidAlgebra.single g 1 * a)).snd) + fun g => (GroupAlgebraLinearForm Dg (MonoidAlgebra.single g 1 * a')).snd := by
        funext g; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ ha ha'
    | single x r =>
      have : (fun g => (GroupAlgebraLinearForm Dg (MonoidAlgebra.single g 1 * MonoidAlgebra.single x r)).snd) =
          r.fst • (fun g => τ (x * g)) + r.snd • fun g => (ρ (x * g)).trace := by
        funext g
        rw [MonoidAlgebra.single_mul_single, one_mul, Dh_single_eq_mul, DualNumber.snd_mul]
        simp only [hDg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, zero_add, add_zero,
          c g x, map_mul, Matrix.trace_mul_comm (ρ g)]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, .inl rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, .inr rfl⟩))

theorem tau_one (n : ℕ) (t : k) (h : ∏ i ∈ Finset.range (n + 1),
    ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (i : (DualNumber k))) = 0) : t = 0 := by
  rw [Finset.prod_range_succ] at h
  have hs := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_mul] at hs
  have hz : ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (n : (DualNumber k))).fst = 0 := by simp
  have hsn : ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (n : (DualNumber k))).snd = t := by simp
  rw [hz, hsn, mul_zero, add_zero, TrivSqZeroExt.snd_zero] at hs
  have hf : (∏ i ∈ Finset.range n, ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (i : (DualNumber k)))).fst ≠ 0 := by
    rw [show (∏ i ∈ Finset.range n, ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (i : (DualNumber k)))).fst =
      TrivSqZeroExt.fstHom k k k (∏ i ∈ Finset.range n, ((TrivSqZeroExt.inl (n : k) + TrivSqZeroExt.inr t : (DualNumber k)) - (i : (DualNumber k))))
      from rfl, map_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_natCast]
    rw [sub_ne_zero]
    exact fun e => (Nat.cast_injective e ▸ hi).false
  exact (mul_eq_zero.1 hs).resolve_left hf

theorem trace_reindex' {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (M : Matrix (Fin m) (Fin m) k) :
    (reindexAlgEquiv k k e.symm M).trace = M.trace := by
  simp only [coe_reindexAlgEquiv, reindex_apply, trace, diag, submatrix_apply, Equiv.symm_symm]
  exact Equiv.sum_comp e (fun j => M j j)

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι k)
    (s : Submodule.span k (Set.range ρ) = ⊤) (τ : G → k) (c : ∀ g h, τ (g * h) = τ (h * g))
    (H : frobSum (fun g => (TrivSqZeroExt.inl (ρ g).trace + TrivSqZeroExt.inr (τ g) : (DualNumber k))) (Fintype.card ι + 1) = 0)
    (hone : ∀ m, frobSum (fun g => (TrivSqZeroExt.inl (ρ g).trace + TrivSqZeroExt.inr (τ g) : (DualNumber k))) m 1 =
      ∏ i ∈ Finset.range m, ((TrivSqZeroExt.inl (ρ 1).trace + TrivSqZeroExt.inr (τ 1) : (DualNumber k)) - i)) :
    ∃ d : G → Matrix ι ι k, (∀ g h, d (g * h) = d g * ρ h + ρ g * d h) ∧ (∀ g, (d g).trace = τ g) ∧
      ∀ i j, (fun g => d g i j) ∈ Submodule.span k {f | ∃ x, f = (fun g => τ (x * g)) ∨ f = fun g => (ρ (x * g)).trace} := by
  classical
  have h1 : τ 1 = 0 := by
    have := (hone (Fintype.card ι + 1)).symm.trans (congrFun H 1)
    rw [map_one, trace_one] at this
    exact tau_one _ _ this
  rcases hcard : Fintype.card ι with _ | m
  ·
    have hτ : ∀ g, τ g = 0 := by
      intro g
      have := congrFun H (fun _ => g)
      rw [hcard, fs_succ, fs_zero] at this
      have := congrArg TrivSqZeroExt.snd this
      simpa using this
    refine ⟨fun _ => 0, fun g h => by simp, fun g => by simp [hτ], fun i => ?_⟩
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact isEmptyElim i
  · rw [hcard] at H
    set e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard
    set ρ' : G →* Matrix (Fin (m + 1)) (Fin (m + 1)) k := (reindexAlgEquiv k k e).toAlgHom.toRingHom.toMonoidHom.comp ρ
    have hρ' : ∀ g, reindexAlgEquiv k k e.symm (ρ' g) = ρ g := by
      intro g; simp [ρ', coe_reindexAlgEquiv]
    have htr : ∀ g, (ρ' g).trace = (ρ g).trace := by
      intro g; rw [← trace_reindex' e (ρ' g), hρ']
    have s' : Submodule.span k (Set.range ρ') = ⊤ := by
      have hr : Set.range ρ' = (reindexLinearEquiv k k e e).toLinearMap '' Set.range ρ := by
        rw [← Set.range_comp]; rfl
      rw [hr, ← Submodule.map_span, s, Submodule.map_top]
      exact LinearMap.range_eq_top.2 (reindexLinearEquiv k k e e).surjective
    have H' : ∀ g : Fin (m + 2) → G,
        frobSum (fun g => (TrivSqZeroExt.inl (ρ' g).trace + TrivSqZeroExt.inr (τ g) : (DualNumber k))) (m + 2) g = 0 := by
      intro g
      simp only [htr]
      exact congrFun H g
    obtain ⟨d', hd1, hd2, hd3⟩ := main_fin m ρ' s' τ c H' h1
    refine ⟨fun g => reindexAlgEquiv k k e.symm (d' g), fun g h => ?_, fun g => ?_, fun i j => ?_⟩
    · beta_reduce
      rw [hd1, map_add, map_mul, map_mul, hρ', hρ']
    · beta_reduce
      rw [trace_reindex', hd2]
    · have := hd3 (e i) (e j)
      have hx : ∀ x : G, (ρ' x).trace = (ρ x).trace := htr
      simp only [hx] at this
      convert this using 2
      simp [coe_reindexAlgEquiv]
end Final

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
