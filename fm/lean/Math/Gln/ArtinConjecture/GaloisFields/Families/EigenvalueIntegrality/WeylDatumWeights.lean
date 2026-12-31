import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
variable {L : Type} [Field L] {n m : ℕ}

def low (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun r => r.val < i

def BlockScalingMatrix (i : ℕ) (t : L) : Matrix (Fin n) (Fin n) L := Matrix.diagonal fun r => if r.val < i then t else 1

lemma det_blockScalingMatrix (i : ℕ) (t : L) : (BlockScalingMatrix (n := n) i t).det = t ^ (low (n := n) i).card := by
  simp [BlockScalingMatrix, low, Matrix.det_diagonal, Finset.prod_ite]

def wti (k i : ℕ) (d : Fin m → Fin n) : ℤ :=
  ((Finset.univ.filter fun q => (d q).val < i).card : ℤ) - (k : ℤ) * ((low (n := n) i).card : ℤ)

lemma coord_blockScalingMatrix (k i : ℕ) {t : L} (ht : t ≠ 0) (g : GL (Fin n) L) (hg : g.val = BlockScalingMatrix i t) (x : TensorPowerDetModel L n m)
    (d : Fin m → Fin n) : co d (tensorPowerDetRep L n m k g x) = t ^ wti k i d * co d x := by
  rw [co_rep, hg, det_blockScalingMatrix, Finset.sum_eq_single d]
  · simp [BlockScalingMatrix, Finset.prod_ite, wti, zpow_sub₀ ht, div_eq_mul_inv, ← zpow_natCast, ← _root_.zpow_mul]
    rw [mul_comm (((low (n := n) i).card : ℕ) : ℤ) (k : ℤ)]
    ring_nf
  · intro d' _ h
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
    exact Matrix.diagonal_apply_ne _ (Ne.symm hq)
  · simp

def TerminalIndexProjection (i : ℕ) : Matrix (Fin n) (Fin n) L := Matrix.diagonal fun r => if r.val < i then 0 else 1
def InitialIndexProjection (i : ℕ) : Matrix (Fin n) (Fin n) L := Matrix.diagonal fun r => if r.val < i then 1 else 0

lemma PP (i : ℕ) : (TerminalIndexProjection i : Matrix (Fin n) (Fin n) L) * TerminalIndexProjection i = TerminalIndexProjection i := by
  rw [TerminalIndexProjection, Matrix.diagonal_mul_diagonal]; congr 1; funext r; split <;> simp
lemma initialIndexProjection_mul_self (i : ℕ) : (InitialIndexProjection i : Matrix (Fin n) (Fin n) L) * InitialIndexProjection i = InitialIndexProjection i := by
  rw [InitialIndexProjection, Matrix.diagonal_mul_diagonal]; congr 1; funext r; split <;> simp
lemma terminalProjection_mul_initialProjection (i : ℕ) : (TerminalIndexProjection i : Matrix (Fin n) (Fin n) L) * InitialIndexProjection i = 0 := by
  rw [TerminalIndexProjection, InitialIndexProjection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext r; split <;> simp
lemma initialIndexProjection_mul_complement (i : ℕ) : (InitialIndexProjection i : Matrix (Fin n) (Fin n) L) * TerminalIndexProjection i = 0 := by
  rw [TerminalIndexProjection, InitialIndexProjection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext r; split <;> simp
lemma complement_add_initialIndexProjection (i : ℕ) : (TerminalIndexProjection i : Matrix (Fin n) (Fin n) L) + InitialIndexProjection i = 1 := by
  rw [TerminalIndexProjection, InitialIndexProjection, Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; funext r; split <;> simp

lemma block_entry (i : ℕ) (M : Matrix (Fin n) (Fin n) L) (r s : Fin n) :
    (TerminalIndexProjection i * M * InitialIndexProjection i : Matrix (Fin n) (Fin n) L) r s = if ¬ r.val < i ∧ s.val < i then M r s else 0 := by
  rw [TerminalIndexProjection, InitialIndexProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : r.val < i <;> by_cases h' : s.val < i <;> simp [h, h']

variable [CharZero L]

lemma v_weight {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (d : Fin W.m → Fin n) (hd : co d W.v ≠ 0) :
    wti W.k i d = ∑ r ∈ low i, a r := by
  have hdet : (BlockScalingMatrix (n := n) i (2 : L)).det ≠ 0 := by rw [det_blockScalingMatrix]; simp
  let b : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have h1 := congrArg (co d) (W.lw b fun r s h => Matrix.diagonal_apply_ne _ h.ne)
  rw [coord_blockScalingMatrix W.k i two_ne_zero b rfl, map_smul, smul_eq_mul] at h1
  have h2 : (∏ r, b.val r r ^ a r) = (2 : L) ^ (∑ r ∈ low i, a r) := by
    have key : ∀ s : Finset (Fin n), (2 : L) ^ (∑ r ∈ s, a r) = ∏ r ∈ s, (2 : L) ^ a r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih => rw [Finset.sum_insert hr, Finset.prod_insert hr, zpow_add₀ two_ne_zero, ih]
    rw [key, low, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases h : r.val < i <;> simp [b, BlockScalingMatrix, h]
  rw [h2] at h1
  have h3 : (((2 : ℚ) ^ wti W.k i d : ℚ) : L) = (((2 : ℚ) ^ (∑ r ∈ low i, a r) : ℚ) : L) := by
    push_cast
    exact mul_right_cancel₀ hd h1
  exact zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) (Rat.cast_injective h3)

lemma orbit_weight {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (g : GL (Fin n) L) (d : Fin W.m → Fin n)
    (hd : wti W.k i d < ∑ r ∈ low i, a r) : co d (tensorPowerDetRep L n W.m W.k g W.v) = 0 := by
  have h0 : ∀ g : GL (Fin n) L, IsUnit (TerminalIndexProjection i * g.val * TerminalIndexProjection i + InitialIndexProjection i) → co d (tensorPowerDetRep L n W.m W.k g W.v) = 0 := by
    intro g hg
    obtain ⟨DD, hDD⟩ := hg
    let N : Matrix (Fin n) (Fin n) L := TerminalIndexProjection i * (DD⁻¹).val * TerminalIndexProjection i * g.val * InitialIndexProjection i
    have hN : N * N = 0 := by
      have : (InitialIndexProjection i : Matrix (Fin n) (Fin n) L) * (TerminalIndexProjection i * ((DD⁻¹).val * (TerminalIndexProjection i * (g.val * InitialIndexProjection i)))) = 0 := by
        rw [← mul_assoc, initialIndexProjection_mul_complement, zero_mul]
      simp only [N, mul_assoc, this, mul_zero]
    have hNQ : N * InitialIndexProjection i = N := by simp only [N, mul_assoc, initialIndexProjection_mul_self]
    have hPN : TerminalIndexProjection i * g.val * N = TerminalIndexProjection i * g.val * InitialIndexProjection i := by
      have e1 : TerminalIndexProjection i * g.val * TerminalIndexProjection i = TerminalIndexProjection i * DD.val := by
        rw [hDD, mul_add, terminalProjection_mul_initialProjection, add_zero, ← mul_assoc, ← mul_assoc, PP]
      calc TerminalIndexProjection i * g.val * N = TerminalIndexProjection i * g.val * TerminalIndexProjection i * (DD⁻¹).val * (TerminalIndexProjection i * g.val * InitialIndexProjection i) := by
            simp only [N, mul_assoc]
        _ = TerminalIndexProjection i * (DD.val * (DD⁻¹).val) * (TerminalIndexProjection i * g.val * InitialIndexProjection i) := by rw [e1, mul_assoc (TerminalIndexProjection i)]
        _ = TerminalIndexProjection i * g.val * InitialIndexProjection i := by rw [Units.mul_inv, mul_one, ← mul_assoc, ← mul_assoc, PP]
    let u : GL (Fin n) L := ⟨1 + N, 1 - N, by simp [mul_sub, add_mul, hN], by simp [mul_add, sub_mul, hN]⟩
    have hNe : ∀ r s, ¬ (¬ r.val < i ∧ s.val < i) → N r s = 0 := by
      intro r s h
      have : N = TerminalIndexProjection i * ((DD⁻¹).val * TerminalIndexProjection i * g.val) * InitialIndexProjection i := by simp only [N, mul_assoc]
      rw [this, block_entry, if_neg h]
    have huv : tensorPowerDetRep L n W.m W.k u W.v = W.v := by
      rw [W.lw u fun r s h => ?_]
      · have : ∀ r, N r r = 0 := fun r => hNe r r (fun h => h.1 h.2)
        simp [u, this]
      · have h' : r.val < s.val := h
        simp [u, h.ne, hNe r s (fun e => e.1 (by omega))]
    have hgv : tensorPowerDetRep L n W.m W.k g W.v = tensorPowerDetRep L n W.m W.k (g * u⁻¹) W.v := by
      conv_rhs => rw [← huv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    have hq : ∀ r s : Fin n, ¬ r.val < i → s.val < i → (g * u⁻¹).val r s = 0 := by
      intro r s hr hs
      have h : TerminalIndexProjection i * (g * u⁻¹).val * InitialIndexProjection i = 0 := by
        change TerminalIndexProjection i * (g.val * (1 - N)) * InitialIndexProjection i = 0
        rw [mul_sub, mul_one, mul_sub, sub_mul, mul_assoc _ (g.val * N), mul_assoc g.val, hNQ, ← mul_assoc,
          hPN, sub_self]
      have := congrFun (congrFun h r) s
      rwa [block_entry, if_pos ⟨hr, hs⟩] at this
    rw [hgv, co_rep, Finset.sum_eq_zero, mul_zero]
    intro d' _
    by_cases hd' : co d' W.v = 0
    · rw [hd', mul_zero]
    · have hd2 := hd
      rw [← v_weight W i d' hd'] at hd2
      have hlt : (Finset.univ.filter fun q => (d q).val < i).card < (Finset.univ.filter fun q => (d' q).val < i).card := by
        simp only [wti] at hd2; omega
      obtain ⟨q, hq1, hq2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
      exact hq _ _ hq2 hq1
  let R : Polynomial L := ∑ d' : Fin W.m → Fin n,
    (∏ q, (Polynomial.C (g.val (d q) (d' q)) + Polynomial.X * Polynomial.C ((1 : Matrix (Fin n) (Fin n) L) (d q) (d' q)))) *
      Polynomial.C (co d' W.v)
  have hR : R = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let E : Polynomial L := Polynomial.X * ((-g.val).charpoly * (-(TerminalIndexProjection i * g.val * TerminalIndexProjection i)).charpoly)
    have hE : E ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)
    apply Set.Infinite.mono (s := {s : L | ¬ E.IsRoot s})
    · intro s hs
      simp only [Set.mem_setOf_eq, E, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, Matrix.eval_charpoly,
        mul_eq_zero, not_or, sub_neg_eq_add] at hs
      obtain ⟨hs0, hs1, hs2⟩ := hs
      have e : Matrix.scalar (Fin n) s = s • (1 : Matrix (Fin n) (Fin n) L) := by
        rw [Matrix.smul_one_eq_diagonal]; rfl
      rw [e] at hs1 hs2
      let T : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero (g.val + s • 1) (by rwa [add_comm])
      have hu : IsUnit (TerminalIndexProjection i * T.val * TerminalIndexProjection i + InitialIndexProjection i) := by
        have e2 : TerminalIndexProjection i * T.val * TerminalIndexProjection i + InitialIndexProjection i = (s • 1 + TerminalIndexProjection i * g.val * TerminalIndexProjection i) * (TerminalIndexProjection i + s⁻¹ • InitialIndexProjection i) := by
          change TerminalIndexProjection i * (g.val + s • 1) * TerminalIndexProjection i + InitialIndexProjection i = _
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, PP, terminalProjection_mul_initialProjection, mul_zero]
          simp [smul_smul, hs0]
          abel
        rw [e2]
        refine IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hs2)) ?_
        refine isUnit_iff_exists.2 ⟨TerminalIndexProjection i + s • InitialIndexProjection i, ?_, ?_⟩ <;>
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, PP, initialIndexProjection_mul_self, terminalProjection_mul_initialProjection, initialIndexProjection_mul_complement, smul_zero, add_zero,
            zero_add, mul_inv_cancel₀ hs0, inv_mul_cancel₀ hs0, one_smul, complement_add_initialIndexProjection]
      have := h0 T hu
      rw [co_rep, mul_eq_zero] at this
      rcases this with h | h
      · exact absurd h (zpow_ne_zero _ (Matrix.GeneralLinearGroup.det T).ne_zero)
      · simpa [R, T, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_comm s] using h
    · exact (Polynomial.finite_setOfPred_isRoot hE).infinite_compl
  have h := congrArg (Polynomial.eval 0) hR
  simp [R, Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
  rw [co_rep, h, mul_zero]

lemma support {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.S)
    (d : Fin W.m → Fin n) (hd : co d x ≠ 0) : (∑ r ∈ low i, a r) ≤ wti W.k i d := by
  let S' : Submodule L (TensorPowerDetModel L n W.m) := W.S ⊓ ⨅ g : GL (Fin n) L, ⨅ (d : Fin W.m → Fin n)
    (_ : wti W.k i d < ∑ r ∈ low i, a r), LinearMap.ker ((co d).comp (tensorPowerDetRep L n W.m W.k g))
  have hst : ∀ g, ∀ y ∈ S', tensorPowerDetRep L n W.m W.k g y ∈ S' := by
    intro g y hy
    simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hy ⊢
    refine ⟨W.stab g y hy.1, fun g' d hd => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact hy.2 _ d hd
  rcases W.irr S' inf_le_left hst with h | h
  · have : W.v ∈ S' := by
      simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
      exact ⟨W.vS, fun g d hd => orbit_weight W i g d hd⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd this W.ne
  · by_contra hlt
    have h2 : x ∈ S' := h.symm ▸ hx
    simp only [S', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact hd (by simpa using h2.2 1 d (not_le.1 hlt))

lemma smul_blockScaling_mem_lattice {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (O : Subring L)
    {t : L} (ht : t ≠ 0) (htO : t ∈ O) (g : GL (Fin n) L) (hg : g.val = BlockScalingMatrix i t) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.lat O) :
    (t ^ (∑ r ∈ low i, a r))⁻¹ • W.ξ g x ∈ W.lat O := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨hS, hI⟩
    refine Submodule.subset_span ⟨W.S.smul_mem _ (W.stab g y hS), int_co fun d => ?_⟩
    rw [map_smul, smul_eq_mul, WeylData.ξ, coord_blockScalingMatrix W.k i ht g hg, ← mul_assoc, ← _root_.zpow_neg, ← zpow_add₀ ht]
    by_cases hd : co d y = 0
    · rw [hd, mul_zero]; exact O.zero_mem
    · obtain ⟨r, hr⟩ := Int.le.dest (support W i y hS d hd)
      rw [← hr, neg_add_cancel_left, zpow_natCast]
      exact O.mul_mem (O.pow_mem htO r) (co_int hI d)
  · simp
  · intro y z _ _ hy hz
    rw [map_add, smul_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

lemma support_rev {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.S)
    (d : Fin W.m → Fin n) (hd : co d x ≠ 0) :
    wti W.k i d ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n => n ≤ r.val + i), a r := by
  rcases le_or_gt i n with hi | hi
  swap
  ·
    have hcard : ∀ j : ℕ, n ≤ j → wti (n := n) W.k j d = wti W.k n d := by
      intro j hj
      have h1 : ∀ j, n ≤ j → (low (n := n) j) = Finset.univ := fun j hj =>
        Finset.filter_true_of_mem fun r _ => lt_of_lt_of_le r.isLt hj
      simp only [wti, h1 j hj, h1 n le_rfl]
      rw [Finset.filter_true_of_mem fun q _ => lt_of_lt_of_le (d q).isLt hj,
        Finset.filter_true_of_mem fun q _ => (d q).isLt]
    obtain ⟨d', hd'⟩ : ∃ d' : Fin W.m → Fin n, co d' W.v ≠ 0 := by
      by_contra h
      push Not at h
      exact W.ne (by rw [expand W.v]; simp [h])
    have h2 := v_weight W n d' hd'
    have h3 : wti W.k n d = wti W.k n d' := by
      simp [wti, low]
    rw [hcard i hi.le, h3, h2]
    refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
    ext r; simp [low]; omega
  let M : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero ((Fin.revPerm (n := n)).permMatrix L) (by
    rw [Matrix.det_permutation]; rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;>
      simp [h])
  have hne : co (fun q => (d q).rev) (tensorPowerDetRep L n W.m W.k M x) ≠ 0 := by
    rw [co_rep, Finset.sum_eq_single d]
    · refine mul_ne_zero (zpow_ne_zero _ (Matrix.GeneralLinearGroup.det M).ne_zero) (mul_ne_zero ?_ hd)
      exact Finset.prod_ne_zero_iff.2 fun q _ => by simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    · intro d' _ h
      obtain ⟨q, hq⟩ := Function.ne_iff.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
      simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hq]
    · simp
  have h := support W (n - i) _ (W.stab M x hx) _ hne
  obtain ⟨d', hd'⟩ : ∃ d' : Fin W.m → Fin n, co d' W.v ≠ 0 := by
    by_contra h
    push Not at h
    exact W.ne (by rw [expand W.v]; simp [h])
  have h2 := v_weight W n d' hd'
  have hall : low (n := n) n = Finset.univ := Finset.filter_true_of_mem fun r _ => r.isLt
  have hlow : ∀ j, j ≤ n → (low (n := n) j).card = j := by
    intro j hj
    rw [low]
    simpa [Fin.card_filter_val_lt] using hj
  have hc : (Finset.univ.filter fun q => ((d q).rev).val < n - i).card =
      W.m - (Finset.univ.filter fun q => (d q).val < i).card := by
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin W.m))) (fun q => (d q).val < i)
    rw [Finset.card_univ, Fintype.card_fin] at h4
    rw [show W.m - (Finset.univ.filter fun q => (d q).val < i).card =
      (Finset.univ.filter fun q => ¬ (d q).val < i).card by omega]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    have := (d q).isLt
    rw [Fin.val_rev]; omega
  have hle : (Finset.univ.filter fun q => (d q).val < i).card ≤ W.m := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun q => (d q).val < i)
  have hsplit : (∑ r ∈ low (n - i), a r) + ∑ r ∈ Finset.univ.filter (fun r : Fin n => n ≤ r.val + i), a r = ∑ r, a r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.val < n - i)]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun _ _ => rfl
    omega
  simp only [hall] at h2
  simp only [wti, hlow _ (Nat.sub_le n i), hlow n le_rfl, hlow i hi, hc, Nat.cast_sub hle, Nat.cast_sub hi,
    Finset.filter_true_of_mem fun q _ => (d' q).isLt, Finset.card_univ, Fintype.card_fin, mul_sub] at h h2 ⊢
  linarith

lemma smul_blockScaling_inv_mem_lattice {a : Fin n → ℤ} (W : WeylData L n a) (i : ℕ) (O : Subring L)
    {t : L} (ht : t ≠ 0) (htO : t ∈ O) (g : GL (Fin n) L) (hg : g.val = BlockScalingMatrix i t⁻¹) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.lat O) :
    (t ^ (∑ r ∈ Finset.univ.filter (fun r : Fin n => n ≤ r.val + i), a r)) • W.ξ g x ∈ W.lat O := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨hS, hI⟩
    refine Submodule.subset_span ⟨W.S.smul_mem _ (W.stab g y hS), int_co fun d => ?_⟩
    rw [map_smul, smul_eq_mul, WeylData.ξ, coord_blockScalingMatrix W.k i (inv_ne_zero ht) g hg, ← mul_assoc, _root_.inv_zpow', ← zpow_add₀ ht]
    by_cases hd : co d y = 0
    · rw [hd, mul_zero]; exact O.zero_mem
    · obtain ⟨r, hr⟩ := Int.le.dest (support_rev W i y hS d hd)
      rw [← hr, add_assoc, add_comm (r : ℤ), ← add_assoc, add_neg_cancel, zero_add, zpow_natCast]
      exact O.mul_mem (O.pow_mem htO r) (co_int hI d)
  · simp
  · intro y z _ _ hy hz
    rw [map_add, smul_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

end ArtinGaloisProofs.EigenvalueIntegrality
