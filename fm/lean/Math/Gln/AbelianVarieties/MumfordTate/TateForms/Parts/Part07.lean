import Mathlib

open Matrix Fintype MvPolynomial
open scoped Kronecker
namespace MumfordTateTateForms.LU

lemma lmUl03_digits {E : ℕ} (hE : 1 < E) : ∀ (m : ℕ) (f g : Fin m → ℕ), (∀ i, f i < E) →
    (∀ i, g i < E) → ∑ i : Fin m, E ^ (i : ℕ) * f i = ∑ i : Fin m, E ^ (i : ℕ) * g i → f = g := by
  intro m
  induction m with
  | zero => intro f g _ _ _; funext i; exact i.elim0
  | succ m ih =>
    intro f g hf hg h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
    have e1 : ∀ u : Fin (m + 1) → ℕ, ∑ i : Fin m, E ^ (i : ℕ) * E * u i.succ =
        E * ∑ i : Fin m, E ^ (i : ℕ) * u i.succ := by
      intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1 f, e1 g] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % E) h
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)]
        using this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < E) (Nat.add_left_cancel h)
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun this j) i

section lmUl03S
variable {k S V : Type} [Field k] [CommRing S] [Fintype V]

noncomputable def partsDef46 (y : MvPolynomial V k →+* S) (E : ℕ) :
    MvPolynomial V k →+* Polynomial S :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (y.comp C))
    (fun v => Polynomial.C (y (X v)) + Polynomial.X ^ (E ^ (Fintype.equivFin V v : ℕ)))

lemma parts_lemma97 (y : MvPolynomial V k →+* S) (D : ℕ) (q : MvPolynomial V k) (hq : q ≠ 0)
    (hD : q.totalDegree < D) :
    ∃ d c, d ≤ (D + 2) * (D + 2) ^ card V ∧ c ≠ 0 ∧ (partsDef46 y (D + 2) q).coeff d = y (C c) ∧
      ∀ j, d < j → (partsDef46 y (D + 2) q).coeff j = 0 := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨0, 1, Nat.zero_le _, one_ne_zero, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  set E := D + 2 with hEdef
  have hE : 1 < E := by omega
  set idx := Fintype.equivFin V
  let w : (V →₀ ℕ) → ℕ := fun a => ∑ v, E ^ (idx v : ℕ) * a v
  let mo : (V →₀ ℕ) → Polynomial S := fun a =>
    ∏ v, (Polynomial.C (y (X v)) + Polynomial.X ^ (E ^ (idx v : ℕ))) ^ a v
  have hmon1 : ∀ v, (Polynomial.C (y (X v)) + Polynomial.X ^ (E ^ (idx v : ℕ))).Monic := by
    intro v; rw [add_comm]; exact Polynomial.monic_X_pow_add_C _ (pow_ne_zero _ (by omega))
  have hmon : ∀ a, (mo a).Monic := fun a =>
    Polynomial.monic_prod_of_monic _ _ (fun v _ => (hmon1 v).pow _)
  have hdeg : ∀ a, (mo a).natDegree = w a := by
    intro a
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v _ => (hmon1 v).pow _)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [(hmon1 v).natDegree_pow, add_comm, Polynomial.natDegree_X_pow_add_C, mul_comm]
  have hg : partsDef46 y E q = ∑ a ∈ q.support, Polynomial.C (y (C (q.coeff a))) * mo a := by
    simp only [partsDef46, coe_eval₂Hom, MvPolynomial.eval₂_eq', RingHom.coe_comp,
      Function.comp_apply, mo]
    rfl
  have hlt : ∀ a ∈ q.support, ∀ v, a v < E := by
    intro a ha v
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 : a v ≤ a.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      by_cases hv : v ∈ a.support
      · exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) hv
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
    omega
  have hinj : ∀ a ∈ q.support, ∀ b ∈ q.support, w a = w b → a = b := by
    intro a ha b hb h
    have e : ∀ u : V →₀ ℕ, w u = ∑ i : Fin (card V), E ^ (i : ℕ) * u (idx.symm i) := by
      intro u
      exact Fintype.sum_equiv idx _ _ (fun v => by simp)
    rw [e a, e b] at h
    have := lmUl03_digits hE _ _ _ (fun i => hlt a ha _) (fun i => hlt b hb _) h
    ext v
    simpa using congrFun this (idx v)
  have hne : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hq
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image q.support w hne
  refine ⟨w a0, q.coeff a0, ?_, MvPolynomial.mem_support_iff.mp ha0, ?_, ?_⟩
  · have h1 : ∑ v, a0 v ≤ q.totalDegree := by
      rw [← Finsupp.sum_fintype a0 (fun _ e => e) (fun _ => rfl)]
      exact MvPolynomial.le_totalDegree ha0
    calc w a0 ≤ ∑ v, E ^ card V * a0 v :=
          Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega) (le_of_lt (idx v).isLt)))
      _ = E ^ card V * ∑ v, a0 v := by rw [Finset.mul_sum]
      _ ≤ E ^ card V * E := Nat.mul_le_mul_left _ (by omega)
      _ = E * E ^ card V := mul_comm _ _
  · rw [hg, Polynomial.finset_sum_coeff, Finset.sum_eq_single a0]
    · rw [Polynomial.coeff_C_mul, ← hdeg a0, (hmon a0).coeff_natDegree, mul_one]
    · intro b hb hba
      have h1 : w b < w a0 := lt_of_le_of_ne (hmax b hb) (fun h => hba (hinj b hb a0 ha0 h))
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h1),
        mul_zero]
    · intro h; exact absurd ha0 h
  · intro j hj
    rw [hg, Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [hdeg]; exact lt_of_le_of_lt (hmax b hb) hj), mul_zero]

noncomputable def partsDef44 (k : Type) [Field k] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.of fun a a' => if (a : ℕ) = a' + 1 then 1 else 0

lemma parts_lemma92 (n i : ℕ) (a a' : Fin (n + 1)) :
    (partsDef44 k n ^ i) a a' = if (a : ℕ) = a' + i then 1 else 0 := by
  have hN : ∀ b b' : Fin (n + 1), partsDef44 k n b b' = if (b : ℕ) = b' + 1 then 1 else 0 :=
    fun _ _ => rfl
  induction i generalizing a a' with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ i ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, hN]
    by_cases h : (a : ℕ) = a' + (i + 1)
    · rw [if_pos h, Fintype.sum_eq_single (⟨(a' : ℕ) + i, by omega⟩ : Fin (n + 1))]
      · have h2 : (a : ℕ) = a' + i + 1 := by omega
        simp [h2]
      · intro b hb
        have : ¬ ((b : ℕ) = a' + i) := fun e => hb (Fin.ext e)
        rw [if_neg this, mul_zero]
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      by_cases h1 : (b : ℕ) = a' + i
      · rw [if_neg (show ¬ ((a : ℕ) = b + 1) by omega), zero_mul]
      · rw [if_neg h1, mul_zero]

variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def partsDef43 (ψ : S →+* Matrix ν ν k) (n : ℕ) :
    S →+* Matrix (Fin (n + 1) × ν) (Fin (n + 1) × ν) k where
  toFun s := ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ ψ s)
  map_one' := by rw [map_one]; exact Matrix.one_kronecker_one
  map_mul' a b := by rw [map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by rw [map_zero]; exact Matrix.kronecker_zero _
  map_add' a b := by rw [map_add]; exact Matrix.kronecker_add _ _ _

lemma parts_lemma99 (n i : ℕ) :
    ((partsDef44 k n ⊗ₖ (1 : Matrix ν ν k))) ^ i =
      ((partsDef44 k n ^ i) ⊗ₖ (1 : Matrix ν ν k)) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; exact Matrix.one_kronecker_one.symm
  | succ i ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, mul_one, pow_succ]

noncomputable def partsDef47 (ψ : S →+* Matrix ν ν k) (n : ℕ) :
    Polynomial S →+* Matrix (Fin (n + 1) × ν) (Fin (n + 1) × ν) k :=
  Polynomial.eval₂RingHom' (partsDef43 ψ n) ((partsDef44 k n ⊗ₖ (1 : Matrix ν ν k))) (fun s => by
    show ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ ψ s) *
      (partsDef44 k n ⊗ₖ (1 : Matrix ν ν k)) = (partsDef44 k n ⊗ₖ (1 : Matrix ν ν k)) *
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ ψ s)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul])

lemma parts_lemma95 (ψ : S →+* Matrix ν ν k) (n : ℕ) (p : Polynomial S) (a a' : Fin (n + 1))
    (q q' : ν) : partsDef47 ψ n p (a, q) (a', q') =
      if (a' : ℕ) ≤ a then ψ (p.coeff ((a : ℕ) - a')) q q' else 0 := by
  refine Polynomial.induction_on' p (fun p r hp hr => ?_) (fun i s => ?_)
  · rw [map_add, Matrix.add_apply, hp, hr, Polynomial.coeff_add, map_add]
    split_ifs <;> simp
  · have : partsDef47 ψ n (Polynomial.monomial i s) =
        ((partsDef44 k n ^ i) ⊗ₖ ψ s) := by
      show Polynomial.eval₂ (partsDef43 ψ n) ((partsDef44 k n ⊗ₖ (1 : Matrix ν ν k)))
        (Polynomial.monomial i s) = _
      rw [Polynomial.eval₂_monomial]
      show ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ ψ s) *
        ((partsDef44 k n ⊗ₖ (1 : Matrix ν ν k))) ^ i = _
      rw [parts_lemma99, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
    rw [this, Matrix.kronecker_apply, parts_lemma92, Polynomial.coeff_monomial]
    split_ifs <;> first | omega | simp

lemma parts_lemma96 (ψ : S →+* Matrix ν ν k) (n : ℕ) (p p' : Polynomial S)
    (h : ∀ j ≤ n, p.coeff j = p'.coeff j) : partsDef47 ψ n p = partsDef47 ψ n p' := by
  ext ⟨a, q⟩ ⟨a', q'⟩
  rw [parts_lemma95, parts_lemma95, h _ (by omega)]

noncomputable def partsDef45 (ψ : S →+* Matrix ν ν k) (n : ℕ) :
    PowerSeries S →+* Matrix (Fin (n + 1) × ν) (Fin (n + 1) × ν) k where
  toFun f := partsDef47 ψ n (PowerSeries.trunc (n + 1) f)
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    rw [← map_mul]
    apply parts_lemma96
    intro j hj
    rw [PowerSeries.coeff_trunc, if_pos (by omega), ← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (d := j) (n := n + 1) f g (by omega)]
  map_zero' := by simp
  map_add' f g := by simp only [map_add]

lemma parts_lemma93 (ψ : S →+* Matrix ν ν k) (n : ℕ) (p : Polynomial S) :
    partsDef45 ψ n (p : PowerSeries S) = partsDef47 ψ n p := by
  show partsDef47 ψ n (PowerSeries.trunc (n + 1) (p : PowerSeries S)) = _
  apply parts_lemma96
  intro j hj
  rw [PowerSeries.coeff_trunc, if_pos (by omega), Polynomial.coeff_coe]

lemma parts_lemma94 (ψ : S →+* Matrix ν ν k) (n : ℕ) :
    partsDef47 ψ n (Polynomial.X ^ (n + 1)) = 0 := by
  ext ⟨a, q⟩ ⟨a', q'⟩
  rw [parts_lemma95, Polynomial.coeff_X_pow]
  have : (a : ℕ) - a' ≠ n + 1 := by omega
  simp [this]

lemma parts_lemma98 (ψ : S →+* Matrix ν ν k) (n d : ℕ) (hd : d ≤ n) (p : Polynomial S) (c : k)
    (hc : c ≠ 0) (hpc : ψ (p.coeff d) = c • 1) (hp : ∀ j, d < j → p.coeff j = 0) :
    (n + 1 - d) * card ν ≤ (partsDef47 ψ n p).rank := by
  classical
  set m := n + 1 - d
  let r : Fin m × ν → Fin (n + 1) × ν := fun x => (⟨(x.1 : ℕ) + d, by omega⟩, x.2)
  let cc : Fin m × ν → Fin (n + 1) × ν := fun x => (⟨(x.1 : ℕ), by omega⟩, x.2)
  set A := (partsDef47 ψ n p).submatrix r cc with hA
  have hAe : ∀ x x' : Fin m × ν, A x x' = if (x'.1 : ℕ) ≤ x.1 + d then
      ψ (p.coeff ((x.1 : ℕ) + d - x'.1)) x.2 x'.2 else 0 := by
    intro x x'
    rw [hA, Matrix.submatrix_apply, parts_lemma95]
  have hT : A.BlockTriangular Prod.fst := by
    intro x x' h
    rw [hAe, hp _ (by rw [Fin.lt_iff_val_lt_val] at h; omega)]
    simp
  have hdet : A.det ≠ 0 := by
    rw [hT.det, Finset.prod_ne_zero_iff]
    intro b _
    have hb : A.toSquareBlock Prod.fst b = c • (1 : Matrix _ _ k) := by
      ext ⟨x, hx⟩ ⟨x', hx'⟩
      have e : x.1 = x'.1 := hx.trans hx'.symm
      have e' : (x.1 : ℕ) = x'.1 := by rw [e]
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
      rw [hAe, if_pos (by omega)]
      have e2 : (x.1 : ℕ) + d - x'.1 = d := by omega
      rw [e2, hpc]
      simp only [Matrix.smul_apply, Matrix.one_apply, Subtype.mk.injEq, smul_eq_mul]
      congr 1
      by_cases h : x.2 = x'.2
      · rw [if_pos h, if_pos (Prod.ext e h)]
      · rw [if_neg h, if_neg (fun h' => h (congrArg Prod.snd h'))]
    rw [hb, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  have hrank : A.rank = m * card ν := by
    rw [Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)),
      Fintype.card_prod, Fintype.card_fin]
  rw [← hrank]
  exact Matrix.rank_submatrix_le _ _ _

end lmUl03S

theorem jet_lift {k S V : Type} [Field k] [CommRing S] [Fintype V] (y : MvPolynomial V k →+* S) 
    (e : ∃ J : S →+* MvPowerSeries V S, (∀ f, MvPowerSeries.constantCoeff (J f) = f) ∧ (∀ r, J (y (.C r)) = .C (y (.C r))) ∧ ∀ v, J (y (.X v)) = .C (y (.X v)) + .X v) (D : ℕ) :
    ∃ δ : ℕ, ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : S →+* Matrix ν ν k) (n : ℕ), (∀ r, ψ (y (C r)) = r • 1) →
      ∃ ψ' : S →+* Matrix (Fin (n + 1) × ν) (Fin (n + 1) × ν) k, (∀ r, ψ' (y (C r)) = r • 1) ∧
        (∀ f a a', (a.1 < a'.1 → ψ' f a a' = 0) ∧ (a.1 = a'.1 → ψ' f a a' = ψ f a.2 a'.2)) ∧
        ∀ q ≠ 0, q.totalDegree < D → (n + 1) * card ν ≤ (ψ' (y q)).rank + δ * card ν := by
  classical
  obtain ⟨J, hJ0, hJC, hJX⟩ := e
  refine ⟨(D + 2) * (D + 2) ^ card V, ?_⟩
  intro ν _ _ ψ n hψ
  let sb : V → MvPowerSeries Unit S := fun v =>
    (PowerSeries.X ^ ((D + 2) ^ (Fintype.equivFin V v : ℕ)) : PowerSeries S)
  have hsb0 : ∀ v, MvPowerSeries.constantCoeff (sb v) = 0 := by
    intro v
    show PowerSeries.constantCoeff
      (PowerSeries.X ^ ((D + 2) ^ (Fintype.equivFin V v : ℕ)) : PowerSeries S) = 0
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ (by omega))]
  have hsb : MvPowerSeries.HasSubst sb := MvPowerSeries.hasSubst_of_constantCoeff_zero hsb0
  let σ0 : S →+* PowerSeries S := (MvPowerSeries.substAlgHom (R := S) hsb).toRingHom.comp J
  have hσe : ∀ f, σ0 f = MvPowerSeries.subst sb (J f) := by
    intro f
    show MvPowerSeries.substAlgHom (R := S) hsb (J f) = _
    rw [MvPowerSeries.coe_substAlgHom]
  have hcc : ∀ F : MvPowerSeries V S,
      MvPowerSeries.constantCoeff (MvPowerSeries.subst sb F) = MvPowerSeries.constantCoeff F := by
    intro F
    have h1 : F = MvPowerSeries.C (MvPowerSeries.constantCoeff F) +
        (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) := by ring
    have h2 : MvPowerSeries.constantCoeff
        (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) = 0 := by simp
    conv_lhs => rw [h1]
    rw [MvPowerSeries.subst_add hsb, map_add, MvPowerSeries.subst_C,
      MvPowerSeries.constantCoeff_subst_eq_zero hsb hsb0 h2, add_zero, MvPowerSeries.constantCoeff_C]
  have hcomp : σ0.comp y = Polynomial.coeToPowerSeries.ringHom.comp (partsDef46 y (D + 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, hσe, hJC, MvPowerSeries.subst_C, RingHom.comp_apply]
      simp only [partsDef46, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    · intro v
      rw [RingHom.comp_apply, hσe, hJX, MvPowerSeries.subst_add hsb, MvPowerSeries.subst_C,
        MvPowerSeries.subst_X hsb, RingHom.comp_apply]
      simp only [partsDef46, coe_eval₂Hom, eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, sb]
      rfl
  have hyq : ∀ q, σ0 (y q) = ((partsDef46 y (D + 2) q : Polynomial S) : PowerSeries S) :=
    fun q => congrArg (fun F : MvPolynomial V k →+* PowerSeries S => F q) hcomp
  have hψ'e : ∀ f, ((partsDef45 ψ n).comp σ0) f = partsDef47 ψ n (PowerSeries.trunc (n + 1) (σ0 f)) :=
    fun f => rfl
  refine ⟨(partsDef45 ψ n).comp σ0, ?_, ?_, ?_⟩
  · intro r
    rw [RingHom.comp_apply, hyq, parts_lemma93]
    have h1 : partsDef46 y (D + 2) (C r) = Polynomial.C (y (C r)) := by simp [partsDef46]
    rw [h1]
    show Polynomial.eval₂ (partsDef43 ψ n) ((partsDef44 k n ⊗ₖ (1 : Matrix ν ν k)))
      (Polynomial.C (y (C r))) = _
    rw [Polynomial.eval₂_C]
    show ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ ψ (y (C r))) = _
    rw [hψ, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  · intro f a a'
    rcases a with ⟨a1, a2⟩
    rcases a' with ⟨a1', a2'⟩
    have h0 : (PowerSeries.trunc (n + 1) (σ0 f)).coeff 0 = f := by
      rw [PowerSeries.coeff_trunc, if_pos (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hσe]
      show MvPowerSeries.constantCoeff (MvPowerSeries.subst sb (J f)) = f
      rw [hcc, hJ0]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hψ'e, parts_lemma95, if_neg (by simp only at h; rw [Fin.lt_iff_val_lt_val] at h; omega)]
    · simp only at h
      rw [hψ'e, parts_lemma95, if_pos (by rw [h]), h, Nat.sub_self, h0]
  · intro q hq hqD
    obtain ⟨d, c, hdδ, hc, hcd, htop⟩ := parts_lemma97 y D q hq hqD
    rw [RingHom.comp_apply, hyq, parts_lemma93]
    by_cases hdn : d ≤ n
    · have h1 := parts_lemma98 ψ n d hdn _ c hc (by rw [hcd, hψ]) htop
      have h2 : (n + 1) * card ν = (n + 1 - d) * card ν + d * card ν := by
        rw [← add_mul]; congr 1; omega
      have h3 : d * card ν ≤ (D + 2) * (D + 2) ^ card V * card ν := Nat.mul_le_mul_right _ hdδ
      omega
    · have h3 : (n + 1) * card ν ≤ (D + 2) * (D + 2) ^ card V * card ν :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end MumfordTateTateForms.LU
