import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
open ArtinGalois.Fam
variable {L : Type} [Field L] {n m : ℕ}

def pr (d : Fin m → Fin n) : ∀ j, TensorModelFactor L n m j →ₗ[L] L
  | .inl q => (LinearMap.proj (d q) : (Fin n → L) →ₗ[L] L)
  | .inr _ => (LinearMap.id : L →ₗ[L] L)

def co (d : Fin m → Fin n) : TensorPowerDetModel L n m →ₗ[L] L :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L (Fin m ⊕ Unit) L).compLinearMap (pr d))

lemma co_tprod (d : Fin m → Fin n) (f : ∀ j, TensorModelFactor L n m j) :
    co d (PiTensorProduct.tprod L f) =
      (∏ q, (show Fin n → L from f (.inl q)) (d q)) * (show L from f (.inr ())) := by
  simp [co, Fintype.prod_sum_type, pr]
  rfl

def StandardTensorFactors (d : Fin m → Fin n) : ∀ j, TensorModelFactor L n m j
  | .inl q => (Pi.single (d q) 1 : Fin n → L)
  | .inr _ => (1 : L)

def StandardTensor (d : Fin m → Fin n) : TensorPowerDetModel L n m := PiTensorProduct.tprod L (StandardTensorFactors d)

lemma co_Et (d e : Fin m → Fin n) : co d (StandardTensor (L := L) e) = if d = e then 1 else 0 := by
  rw [StandardTensor, co_tprod]
  rcases eq_or_ne d e with rfl | h
  · simp [StandardTensorFactors]
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ q)]
    · exact zero_mul _
    · exact Pi.single_eq_of_ne hq _

abbrev Kix (n m : ℕ) (j : Fin m ⊕ Unit) : Type := Sum.elim (fun _ => Fin n) (fun _ => Unit) j

def bs : ∀ j, Module.Basis (Kix n m j) L (TensorModelFactor L n m j)
  | .inl _ => Pi.basisFun L (Fin n)
  | .inr _ => Module.Basis.singleton Unit L

lemma expand (x : TensorPowerDetModel L n m) : x = ∑ d, co d x • StandardTensor d := by
  have : (LinearMap.id : TensorPowerDetModel L n m →ₗ[L] _) = ∑ d, (co d).smulRight (StandardTensor d) := by
    apply PiTensorProduct.ext
    apply Module.Basis.ext_multilinear (e := bs (L := L) (n := n) (m := m))
    intro v
    obtain ⟨d0, hd0⟩ : ∃ d0 : Fin m → Fin n, ∀ q, d0 q = v (.inl q) := ⟨fun q => v (.inl q), fun _ => rfl⟩
    have hv : (fun j => bs (L := L) j (v j)) = StandardTensorFactors d0 := by
      funext j
      rcases j with q | u
      · change (Pi.basisFun L (Fin n)) (v (.inl q)) = (Pi.single (d0 q) 1 : Fin n → L)
        rw [hd0 q]
        exact Pi.basisFun_apply L (Fin n) _
      · exact Module.Basis.singleton_apply Unit L ()
    simp only [LinearMap.compMultilinearMap_apply, hv, LinearMap.id_coe, id_eq, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    change StandardTensor _ = ∑ _, co _ (StandardTensor _) • StandardTensor _
    simp [co_Et, ite_smul]
  simpa using congrArg (fun T : TensorPowerDetModel L n m →ₗ[L] _ => T x) this

lemma co_int {O : Subring L} {x : TensorPowerDetModel L n m} (hx : x ∈ TensorPowerLattice L n m O) (d : Fin m → Fin n) : co d x ∈ O := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨f, h1, h2, rfl⟩
    rw [co_tprod]
    exact O.mul_mem (O.prod_mem fun q _ => h1 q _) h2
  · simp
  · intro y z _ _ hy hz
    rw [map_add]
    exact O.add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul]
    exact O.mul_mem r.2 hy

lemma int_co {O : Subring L} {x : TensorPowerDetModel L n m} (h : ∀ d, co d x ∈ O) : x ∈ TensorPowerLattice L n m O := by
  rw [expand x]
  refine Submodule.sum_mem _ fun d _ => ?_
  change (⟨co d x, h d⟩ : O) • StandardTensor d ∈ _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨StandardTensorFactors d, ?_, O.one_mem, rfl⟩)
  intro q r
  change (Pi.single (d q) 1 : Fin n → L) r ∈ O
  rw [Pi.single_apply]
  split
  · exact O.one_mem
  · exact O.zero_mem

lemma tensorPowerDetRep_tprod (k : ℕ) (g : GL (Fin n) L) (f : ∀ j, TensorModelFactor L n m j) :
    tensorPowerDetRep L n m k g (PiTensorProduct.tprod L f) = PiTensorProduct.tprod L (fun j => match j with
      | .inl q => (g.val *ᵥ (show Fin n → L from f (.inl q)) : Fin n → L)
      | .inr _ => (g.val.det ^ (-(k : ℤ)) * (show L from f (.inr ())) : L)) := by
  simp only [tensorPowerDetRep, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod]
  congr 1
  funext j
  rcases j with q | u
  · rfl
  · change (((Matrix.GeneralLinearGroup.det g) ^ (-(k : ℤ)) : Lˣ) : L) • (show L from f (.inr ())) = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl

lemma co_rep (k : ℕ) (g : GL (Fin n) L) (x : TensorPowerDetModel L n m) (d : Fin m → Fin n) :
    co d (tensorPowerDetRep L n m k g x) =
      g.val.det ^ (-(k : ℤ)) * ∑ d', (∏ q, g.val (d q) (d' q)) * co d' x := by
  conv_lhs => rw [expand x]
  simp only [map_sum, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [StandardTensor, tensorPowerDetRep_tprod, co_tprod]
  have : ∀ q, (g.val *ᵥ (Pi.single (d' q) 1 : Fin n → L)) (d q) = g.val (d q) (d' q) := by
    intro q; simp
  simp only [StandardTensorFactors, this, smul_eq_mul]
  ring

def DiagonalWithOneAt (l : Fin n) (t : L) : Matrix (Fin n) (Fin n) L := Matrix.diagonal fun i => if i = l then 1 else t

lemma det_diagonal_eq_pow_pred (l : Fin n) (t : L) : (DiagonalWithOneAt l t).det = t ^ (n - 1) := by
  simp [DiagonalWithOneAt, Matrix.det_diagonal, Finset.prod_ite, Finset.filter_ne']

def wt (k : ℕ) (l : Fin n) (d : Fin m → Fin n) : ℤ :=
  ((Finset.univ.filter fun q => d q ≠ l).card : ℤ) - (k : ℤ) * ((n - 1 : ℕ) : ℤ)

lemma co_diag (k : ℕ) (l : Fin n) {t : L} (ht : t ≠ 0) (g : GL (Fin n) L) (hg : g.val = DiagonalWithOneAt l t) (x : TensorPowerDetModel L n m)
    (d : Fin m → Fin n) : co d (tensorPowerDetRep L n m k g x) = t ^ wt k l d * co d x := by
  rw [co_rep, hg, det_diagonal_eq_pow_pred, Finset.sum_eq_single d]
  · simp [DiagonalWithOneAt, Finset.prod_ite, wt, zpow_sub₀ ht, div_eq_mul_inv, ← zpow_natCast, ← _root_.zpow_mul]
    rw [mul_comm ((n - 1 : ℕ) : ℤ) (k : ℤ)]
    ring_nf
  · intro d' _ h
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
    exact Matrix.diagonal_apply_ne _ (Ne.symm hq)
  · simp

variable [CharZero L]

lemma support {a : Fin n → ℤ} (W : WeylData L n a) (l : Fin n) (hl : ∀ i : Fin n, i ≤ l) (x : TensorPowerDetModel L n W.m)
    (hx : x ∈ W.S) (d : Fin W.m → Fin n) (hd : co d x ≠ 0) :
    (∑ i, if i = l then 0 else a i) ≤ wt W.k l d := by
  set e : ℤ := ∑ i, if i = l then 0 else a i with he
  have hv : ∀ d, co d W.v ≠ 0 → wt W.k l d = e := by
    intro d hd
    have hdet : (DiagonalWithOneAt l (2 : L)).det ≠ 0 := by rw [det_diagonal_eq_pow_pred]; simp
    let b : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
    have h1 := congrArg (co d) (W.lw b fun i j h => Matrix.diagonal_apply_ne _ h.ne)
    rw [co_diag W.k l two_ne_zero b rfl, map_smul, smul_eq_mul] at h1
    have h2 : (∏ i, b.val i i ^ a i) = (2 : L) ^ e := by
      have key : ∀ s : Finset (Fin n), (2 : L) ^ (∑ i ∈ s, if i = l then 0 else a i) = ∏ i ∈ s, b.val i i ^ a i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ two_ne_zero, ih]
          congr 1
          by_cases h : i = l <;> simp [b, DiagonalWithOneAt, h]
      exact (key _).symm
    rw [h2] at h1
    have h3 : (((2 : ℚ) ^ wt W.k l d : ℚ) : L) = (((2 : ℚ) ^ e : ℚ) : L) := by
      push_cast
      exact mul_right_cancel₀ hd h1
    exact zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) (Rat.cast_injective h3)
  have h0 : ∀ g : GL (Fin n) L, g.val l l ≠ 0 → ∀ d, wt W.k l d < e → co d (tensorPowerDetRep L n W.m W.k g W.v) = 0 := by
    intro g hg d hd
    let N : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => if i = l ∧ j ≠ l then g.val l j / g.val l l else 0
    have hN : N * N = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ => by simp [N]; tauto
    let u : GL (Fin n) L := ⟨1 + N, 1 - N, by simp [mul_sub, add_mul, hN], by simp [mul_add, sub_mul, hN]⟩
    have huv : tensorPowerDetRep L n W.m W.k u W.v = W.v := by
      rw [W.lw u fun i j h => ?_]
      · simp [u, N]
      · have : i ≠ l := fun e => absurd (hl j) (not_le.2 (e ▸ h))
        simp [u, N, this, h.ne]
    have hgv : tensorPowerDetRep L n W.m W.k g W.v = tensorPowerDetRep L n W.m W.k (g * u⁻¹) W.v := by
      conv_rhs => rw [← huv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    have hq : ∀ j, j ≠ l → (g * u⁻¹).val l j = 0 := by
      intro j hj
      change (g.val * (1 - N)) l j = 0
      simp [mul_sub, Matrix.mul_apply, N, hj, mul_div_cancel₀ _ hg, Matrix.one_apply]
    rw [hgv, co_rep, Finset.sum_eq_zero, mul_zero]
    intro d' _
    by_cases hd' : co d' W.v = 0
    · rw [hd', mul_zero]
    · rw [← hv d' hd'] at hd
      have hlt : (Finset.univ.filter fun q => d q ≠ l).card < (Finset.univ.filter fun q => d' q ≠ l).card := by
        simp only [wt] at hd; omega
      obtain ⟨q, hq1, hq2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq1 hq2
      rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
      rw [hq2]; exact hq _ hq1
  have h1 : ∀ g : GL (Fin n) L, ∀ d, wt W.k l d < e → co d (tensorPowerDetRep L n W.m W.k g W.v) = 0 := by
    intro g d hd
    by_cases hg : g.val l l ≠ 0
    · exact h0 g hg d hd
    push Not at hg
    obtain ⟨j, hj⟩ : ∃ j, g.val l j ≠ 0 := by
      by_contra h
      push Not at h
      exact (Matrix.GeneralLinearGroup.det g).ne_zero (Matrix.det_eq_zero_of_row_eq_zero l h)
    have hjl : j ≠ l := fun h => hj (h ▸ hg)
    let H : Matrix (Fin n) (Fin n) L := g.val * Matrix.single j l 1
    let P : Polynomial L := ∑ d' : Fin W.m → Fin n,
      (∏ q, (Polynomial.C (g.val (d q) (d' q)) + Polynomial.X * Polynomial.C (H (d q) (d' q)))) *
        Polynomial.C (co d' W.v)
    have hP : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono (s := {s : L | s ≠ 0})
      · intro s hs
        have hdet : (Matrix.transvection j l s).det = 1 := Matrix.det_transvection_of_ne j l hjl s
        let T : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by rw [hdet]; exact one_ne_zero)
        have hval : (g * T).val = g.val + s • H := by
          change g.val * Matrix.transvection j l s = _
          rw [Matrix.transvection, mul_add, mul_one]
          simp only [H, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
        have hll : (g * T).val l l ≠ 0 := by
          rw [hval]; simp [H, hg, hj]; exact hs
        have := h0 _ hll d hd
        rw [co_rep, mul_eq_zero] at this
        rcases this with h | h
        · exact absurd h (zpow_ne_zero _ (Matrix.GeneralLinearGroup.det (g * T)).ne_zero)
        · rw [hval] at h
          simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_comm s] using h
      · exact (Set.finite_singleton 0).infinite_compl
    have h := congrArg (Polynomial.eval 0) hP
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
    rw [co_rep, h, mul_zero]
  let S' : Submodule L (TensorPowerDetModel L n W.m) := W.S ⊓ ⨅ g : GL (Fin n) L, ⨅ (d : Fin W.m → Fin n) (_ : wt W.k l d < e),
    LinearMap.ker ((co d).comp (tensorPowerDetRep L n W.m W.k g))
  have hst : ∀ g, ∀ y ∈ S', tensorPowerDetRep L n W.m W.k g y ∈ S' := by
    intro g y hy
    simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hy ⊢
    refine ⟨W.stab g y hy.1, fun g' d hd => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact hy.2 _ d hd
  rcases W.irr S' inf_le_left hst with h | h
  · have : W.v ∈ S' := by
      simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
      exact ⟨W.vS, h1⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd this W.ne
  · by_contra hlt
    have h2 : x ∈ S' := h.symm ▸ hx
    simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact hd (by simpa using h2.2 1 d (not_le.1 hlt))

lemma lat_diag {a : Fin n → ℤ} (W : WeylData L n a) (l : Fin n) (hl : ∀ i : Fin n, i ≤ l) (O : Subring L)
    {t : L} (ht : t ≠ 0) (htO : t ∈ O) (g : GL (Fin n) L) (hg : g.val = DiagonalWithOneAt l t) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.lat O) :
    (t ^ (∑ i, if i = l then 0 else a i))⁻¹ • W.ξ g x ∈ W.lat O := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨hS, hI⟩
    refine Submodule.subset_span ⟨W.S.smul_mem _ (W.stab g y hS), int_co fun d => ?_⟩
    rw [map_smul, smul_eq_mul, WeylData.ξ, co_diag W.k l ht g hg, ← mul_assoc, ← _root_.zpow_neg, ← zpow_add₀ ht]
    by_cases hd : co d y = 0
    · rw [hd, mul_zero]; exact O.zero_mem
    · obtain ⟨r, hr⟩ := Int.le.dest (support W l hl y hS d hd)
      rw [← hr, neg_add_cancel_left, zpow_natCast]
      exact O.mul_mem (O.pow_mem htO r) (co_int hI d)
  · simp
  · intro y z _ _ hy hz
    rw [map_add, smul_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

end ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
