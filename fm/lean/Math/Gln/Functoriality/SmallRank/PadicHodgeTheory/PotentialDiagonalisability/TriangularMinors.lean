import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge.TriangularMinors
noncomputable section
variable {T T' : Type} [CommRing T] [CommRing T'] {n N : ℕ}

theorem cb {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix ι κ T) (B : Matrix κ ι T) :
    (A * B).det = ∑ f : ι → κ, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring

abbrev Up {ι : Type} [LinearOrder ι] (M : Matrix ι ι T) : Prop := M.BlockTriangular id
theorem Up.inv {g : GL (Fin n) T} (h : Up g.val) : Up g⁻¹.val := by
  letI := g.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h
theorem Up.diag {M M' : Matrix (Fin n) (Fin n) T} (h : Up M) (h' : Up M') (l) :
    (M * M') l l = M l l * M' l l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l _ (by simp)]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with e | e
  · rw [h e, zero_mul]
  · rw [h' e, mul_zero]
theorem Up.unit {g : GL (Fin n) T} (h : Up g.val) (l) : IsUnit (g.val l l) :=
  IsUnit.of_mul_eq_one (g⁻¹.val l l) (by rw [← h.diag h.inv]; simp)
theorem Up.isUnit {M : Matrix (Fin n) (Fin n) T} (h : Up M) (e : ∀ l, IsUnit (M l l)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular h]
  exact IsUnit.prod_univ_iff.2 e
theorem Up.of_map {f : T →+* T'} (hf : Function.Injective f) {M : Matrix (Fin n) (Fin n) T}
    (h : Up (M.map f)) : Up M := fun _ _ e => hf ((h e).trans (map_zero f).symm)

def tw (M : Matrix (Fin n) (Fin n) T) : Matrix (Fin n) (Fin n) T[X] :=
  Matrix.of fun i j => C (M i j) * X ^ (j.val - i.val)
theorem tw_mul {M M' : Matrix (Fin n) (Fin n) T} (h : Up M) (h' : Up M') :
    tw (M * M') = tw M * tw M' := by
  ext1 i j
  simp only [tw, Matrix.mul_apply, Matrix.of_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : k < i
  · simp [h e]
  by_cases e' : j < k
  · simp [h' e']
  have : j.val - i.val = (k.val - i.val) + (j.val - k.val) := by
    simp only [Fin.lt_def] at e e'; omega
  rw [this, map_mul]; ring
theorem tw_diag (v : Fin n → T) : tw (Matrix.diagonal v) = Matrix.diagonal fun l => C (v l) := by
  ext1 i j
  by_cases e : i = j <;> simp [tw, e]
theorem tw_one : tw (1 : Matrix (Fin n) (Fin n) T) = 1 := by
  rw [← Matrix.diagonal_one, tw_diag]; simp
theorem tw_map (f : T →+* T') (M : Matrix (Fin n) (Fin n) T) :
    (tw M).map (mapRingHom f) = tw (M.map f) := by
  ext1 i j; simp [tw]
theorem torusTwist_map_eval_one (M : Matrix (Fin n) (Fin n) T) : (tw M).map (evalRingHom 1) = M := by
  ext1 i j; simp [tw]
theorem torusTwist_map_eval_zero_of_upper {M : Matrix (Fin n) (Fin n) T} (h : Up M) :
    (tw M).map (evalRingHom 0) = Matrix.diagonal fun l => M l l := by
  ext1 i j
  rcases lt_trichotomy i j with e | e | e
  · have : j.val - i.val ≠ 0 := by simp only [Fin.lt_def] at e; omega
    simp [tw, this, e.ne]
  · simp [tw, e]
  · simp [tw, h e, e.ne']
def twU (g : GL (Fin n) T) (h : Up g.val) : GL (Fin n) T[X] :=
  ⟨tw g.val, tw g⁻¹.val, by rw [← tw_mul h h.inv]; simp [tw_one], by rw [← tw_mul h.inv h]; simp [tw_one]⟩
theorem up_tup_and_tw_tup (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D : Fin N → Matrix (Fin n) (Fin n) T)
    (a : ∀ i, Up (h i)) (b : ∀ i, Up (D i)) :
    Up (tup h D) ∧ tw (tup h D) = tup (fun i => tw (h i)) fun i => tw (D i) := by
  induction N with
  | zero => simp [tup_fin_one_eq_apply_zero, a]
  | succ N ih =>
    obtain ⟨i1, i2⟩ := ih (fun i => h i.succ) (fun i => D i.succ) (fun _ => a _) fun _ => b _
    rw [tupleProduct_succ, tupleProduct_succ, tw_mul ((a _).mul (b _)) i1, tw_mul (a _) (b _), i2]
    exact ⟨((a _).mul (b _)).mul i1, rfl⟩

theorem tup_conj_eq_inv_mul_tup_mul (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D D') (c e : GL (Fin n) T)
    (q q' : Fin N → GL (Fin n) T) (hq : ∀ i, (q' i).val * D' i = D i * (q i).val) :
    tup (fun i => ((Fin.cons c q : Fin (N + 1) → _) i)⁻¹.val * h i *
      ((Fin.snoc q' e : Fin (N + 1) → _) i).val) D' = c⁻¹.val * tup h D * e.val := by
  induction N generalizing c with
  | zero => simp [tup_fin_one_eq_apply_zero, Fin.snoc_zero]
  | succ N ih =>
    have := ih (fun i => h i.succ) (fun i => D i.succ) (fun i => D' i.succ) (q 0) (fun i => q i.succ)
      (fun i => q' i.succ) fun i => hq _
    rw [tupleProduct_succ, tupleProduct_succ]
    simp only [cons_succ', snoc_succ']
    rw [this, Fin.cons_zero, show (0 : Fin (N + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
      Matrix.mul_assoc _ (q' 0).val, hq]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
theorem apply_last_eq_mul_tup_of_succ (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (D : Fin N → Matrix (Fin n) (Fin n) T)
    (G : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (g) (h0 : G 0 = g * h 0)
    (e : ∀ i : Fin N, G i.succ = G i.castSucc * (D i * h i.succ)) : G (Fin.last N) = g * tup h D := by
  induction N generalizing g with
  | zero => simpa [tup_fin_one_eq_apply_zero] using h0
  | succ N ih =>
    have := ih (fun i => h i.succ) (fun i => D i.succ) (fun i => G i.succ) (g * h 0 * D 0)
      (by rw [e, Fin.castSucc_zero, h0]; simp only [Matrix.mul_assoc]) fun i => e i.succ
    rw [tupleProduct_succ, ← Fin.succ_last, this]; simp only [Matrix.mul_assoc]

def PermutedDiagonal (d : T) (a : ℕ) (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) T :=
  Matrix.diagonal fun l => if (w⁻¹ l).val < a then d else 1
theorem pmU_mul_Dm_eq_Dw_mul_pmU (d : T) (a : ℕ) (w : Equiv.Perm (Fin n)) :
    (pmU T w).val * Dm n d a = PermutedDiagonal d a w * (pmU T w).val := permMatrix_mul_diagonal _ _
theorem permUnit_mul₂ (w w' : Equiv.Perm (Fin n)) : pmU T (w * w') = pmU T w * pmU T w' :=
  Units.ext (permMatrix_map_mul₂ _ _)
theorem permUnit_inv₂ (w : Equiv.Perm (Fin n)) : pmU T w⁻¹ = (pmU T w)⁻¹ := Units.ext rfl
theorem permUnit_one : pmU T (1 : Equiv.Perm (Fin n)) = 1 := Units.ext pm_one
def cj (w : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T) (i : Fin (N + 1)) :
    GL (Fin n) T := ((Fin.cons 1 fun t => pmU T (w t) : Fin (N + 1) → _) i)⁻¹ * m i *
      (Fin.snoc (fun t => pmU T (w t)) 1 : Fin (N + 1) → _) i
theorem tup_cj_Dm_eq_tup_Dw (w : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T) (d : Fin N → T)
    (a : Fin N → ℕ) :
    tup (fun i => (cj w m i).val) (fun i => Dm n (d i) (a i)) =
      tup (fun i => (m i).val) fun i => PermutedDiagonal (d i) (a i) (w i) := by
  have := tup_conj_eq_inv_mul_tup_mul (fun i => (m i).val) (fun i => PermutedDiagonal (d i) (a i) (w i)) (fun i => Dm n (d i) (a i)) 1 1
    (fun t => pmU T (w t)) (fun t => pmU T (w t)) fun i => pmU_mul_Dm_eq_Dw_mul_pmU _ _ _
  simpa [cj] using this
theorem permTwist_eq_inv_mul_mul (w : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T) (i) :
    cj w m i = pmU T ((Fin.cons 1 w : Fin (N + 1) → _) i)⁻¹ * m i *
      pmU T ((Fin.snoc w 1 : Fin (N + 1) → _) i) := by
  unfold cj
  congr 2
  · rw [permUnit_inv₂]; induction i using Fin.cases <;> simp [permUnit_one]
  · induction i using Fin.lastCases <;> simp [permUnit_one]
theorem permTwist_map (f : T →+* T') (w : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T)
    (m' : Fin (N + 1) → GL (Fin n) T') (i) (e : (m i).val.map f = (m' i).val) :
    (cj w m i).val.map f = (cj w m' i).val := by
  simp only [permTwist_eq_inv_mul_mul, Units.val_mul, Matrix.map_mul, e, pmU, permMatrix_map_ringHom]

variable {V : Type} [CommRing V] [IsDomain V] (S : SpecialFibreDatum V n N)
theorem exists_isDg_eqT_cj_dgU (w : S.J → Fin N → Equiv.Perm (Fin n)) (v : S.J → Fin (N + 1) → Fin n → Vˣ) :
    ∃ h', S.IsDiagonalChain w h' ∧ S.SameLatticeChain (fun ψ => cj (w ψ) fun i => dgU (v ψ i)) h' :=
  S.mono_eq w _ fun ψ i => ⟨_, by rw [permTwist_eq_inv_mul_mul, permUnit_mul_diagonalUnit, permUnit_mul₂, mul_assoc]⟩
def EqC (c : S.J → GL (Fin n) V) (h h' : S.Tp V) : Prop := ∃ (q q' : S.J → Fin N → GL (Fin n) V),
  (∀ ψ i, (q' ψ i).val * Dm n (S.d ψ i) (S.a i) = Dm n (S.d ψ i) (S.a i) * (q ψ i).val) ∧
  ∀ ψ i, h' ψ i = ((Fin.cons (c ψ) (q ψ) : Fin (N + 1) → _) i)⁻¹ * h ψ i *
    (Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) : Fin (N + 1) → _) i
theorem eqT_mk (h : S.Tp V) (γ : S.Tp V) (c : S.J → GL (Fin n) V) (x y : S.J → Fin N → GL (Fin n) V)
    (e : ∀ ψ i, (γ ψ i.castSucc * x ψ i).val * Dm n (S.d ψ i) (S.a i) * (y ψ i).val =
      Dm n (S.d ψ i) (S.a i) * (h ψ i.succ * γ ψ i.succ).val) :
    EqC S c h fun ψ i => (Fin.cons ((c ψ)⁻¹ * h ψ 0 * γ ψ 0) (y ψ) : Fin (N + 1) → _) i *
      (Fin.snoc (x ψ) ((γ ψ (Fin.last N))⁻¹ * Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) :
        Fin (N + 1) → _) i := by
  refine ⟨fun ψ t => h ψ t.succ * γ ψ t.succ * (y ψ t)⁻¹, fun ψ t => γ ψ t.castSucc * x ψ t,
    fun ψ t => ?_, fun ψ i => ?_⟩
  · rw [Units.val_mul (_ * _) (y ψ t)⁻¹, ← Matrix.mul_assoc, ← e, Units.mul_inv_cancel_right]
  · have e1 : ∀ z, (Fin.snoc (fun t => γ ψ t.castSucc * x ψ t) z : Fin (N + 1) → _) i =
        γ ψ i * (Fin.snoc (x ψ) ((γ ψ (Fin.last N))⁻¹ * z) : Fin (N + 1) → _) i := fun z => by
      induction i using Fin.lastCases <;> simp
    rw [e1, ← mul_assoc]
    congr 1
    induction i using Fin.cases <;> simp [mul_assoc]
theorem mat_eq {h h' : S.Tp V} {c : S.J → GL (Fin n) V} {q q' : S.J → Fin N → GL (Fin n) V}
    (h1 : ∀ ψ i, (q' ψ i).val * Dm n (S.d ψ i) (S.a i) = Dm n (S.d ψ i) (S.a i) * (q ψ i).val)
    (h2 : ∀ ψ i, h' ψ i = ((Fin.cons (c ψ) (q ψ) : Fin (N + 1) → _) i)⁻¹ * h ψ i *
    (Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) : Fin (N + 1) → _) i) (ψ) :
    S.mat h' ψ = (c ψ)⁻¹.val * S.mat h ψ * (c (S.prev ψ)).val.map S.φ := by
  refine Eq.trans ?_ (tupleProduct_conj (fun i => (h ψ i).val) _ (c ψ)
    (Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))) (q ψ) (q' ψ) (h1 ψ))
  simp only [SpecialFibreDatum.mat, h2, Units.val_mul]

theorem fac {B C : Matrix (Fin n) (Fin n) V} {d : V} (hd : d ≠ 0) (hB : Up B) (hC : Up C)
    (e : B * C = d • 1) (P : Fin n → Prop) (h1 : ∀ l, P l → Associated (B l l) d)
    (h0 : ∀ l, ¬ P l → IsUnit (B l l)) : ∃ n1 n2 : GL (Fin n) V, Up n1.val ∧ Up n2.val ∧
      B = n1.val * (Matrix.diagonal fun l => if P l then d else 1) * n2.val := by
  let E : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun l => if P l then 0 else 1
  let Q : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun l => if P l then 1 else 0
  have dg : ∀ v : Fin n → V, Up (Matrix.diagonal v) := fun v => Matrix.blockTriangular_diagonal v
  have EE : E * E = E := by simp only [E, Matrix.diagonal_mul_diagonal]; congr 1; ext l; split_ifs <;> simp
  have QQ : Q * Q = Q := by simp only [Q, Matrix.diagonal_mul_diagonal]; congr 1; ext l; split_ifs <;> simp
  have QE : Q * E = 0 := by simp [Q, E, Matrix.diagonal_mul_diagonal]; ext l; split_ifs <;> simp
  have EQ : E * Q = 0 := by simp [Q, E, Matrix.diagonal_mul_diagonal]; ext l; split_ifs <;> simp
  have s : E + Q = 1 := by
    simp only [Q, E, Matrix.diagonal_add]; rw [← Matrix.diagonal_one]; congr 1; ext l; split_ifs <;> simp
  have u1 : Up (B * E + Q) := (hB.mul (dg _)).add (dg _)
  obtain ⟨n1, hn1⟩ := u1.isUnit fun l => by by_cases p : P l <;> simp [E, Q, p, h0]
  rw [← hn1] at u1
  have b1 : n1⁻¹.val * B * E = E := by
    rw [Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul, hn1, add_mul, QE, Matrix.mul_assoc, EE, add_zero]
  have bc : n1⁻¹.val * B * (C * n1.val) = d • 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, e]; simp
  have ub : Up (n1⁻¹.val * B) := u1.inv.mul hB
  have uc : Up (C * n1.val) := hC.mul u1
  have db : ∀ l, Associated ((n1⁻¹.val * B) l l) (B l l) := fun l => by
    rw [u1.inv.diag hB]; exact associated_unit_mul_left _ _ (u1.inv.unit l)
  rw [show B = n1.val * (n1⁻¹.val * B) by simp]
  generalize n1⁻¹.val * B = B1 at *
  generalize C * n1.val = C1 at *
  have u3 : Up (E + Q * C1 * Q) := (dg _).add (((dg _).mul uc).mul (dg _))
  obtain ⟨n3, hn3⟩ := u3.isUnit fun l => by
    by_cases p : P l
    · have := ub.diag uc l
      rw [bc] at this
      obtain ⟨w, hw⟩ := (db l).trans (h1 l p)
      have e2 : C1 l l = w := mul_left_cancel₀ (((db l).trans (h1 l p)).ne_zero_iff.2 hd)
        (by rw [← this, hw]; simp)
      simp [E, Q, p, e2]
    · simp [E, Q, p]
  rw [← hn3] at u3
  have k1 : Q * B1 * Q = Q * B1 := by
    rw [show Q * B1 * Q = Q * B1 * (E + Q) - Q * (B1 * E) by noncomm_ring, s, b1, QE]; simp
  have k2 : Q * B1 = d • Q * n3⁻¹.val := by
    rw [Units.eq_mul_inv_iff_mul_eq, hn3,
      show Q * B1 * (E + Q * C1 * Q) = Q * (B1 * E) + Q * B1 * Q * C1 * Q by noncomm_ring, k1, b1, QE,
      Matrix.mul_assoc Q, bc]
    simp [QQ]
  have u2 : Up (E * B1 + Q * n3⁻¹.val) := ((dg _).mul ub).add ((dg _).mul u3.inv)
  obtain ⟨n2, hn2⟩ := u2.isUnit fun l => by
    by_cases p : P l
    · simpa [E, Q, p] using u3.inv.unit l
    · simpa [E, Q, p] using (db l).isUnit_iff.2 (h0 l p)
  refine ⟨n1, n2, u1, hn2 ▸ u2, ?_⟩
  have : (Matrix.diagonal fun l => if P l then d else 1) = E + d • Q := by
    simp only [E, Q, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1; ext l; by_cases p : P l <;> simp [p]
  rw [Matrix.mul_assoc, this, hn2]
  congr 1
  simp only [add_mul, mul_add, ← Matrix.mul_assoc, smul_mul_assoc, EE, EQ, QE, QQ] at k2 ⊢
  rw [← k2]
  simp [← add_mul, s]
end
end PadicHodge.TriangularMinors
end
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge.TriangularMinors
noncomputable section
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {n N : ℕ}

theorem iwasawa_decomposition_fractionRing (g : GL (Fin n) (FractionRing V)) : ∃ (b : GL (Fin n) (FractionRing V)) (k : GL (Fin n) V),
    Up b.val ∧ g = b * Matrix.GeneralLinearGroup.map (algebraMap _ _) k := by
  obtain ⟨k, hk⟩ := LiftingRingComputation.iwasawa (O := V) g⁻¹
  refine ⟨_, k⁻¹, Up.inv hk, ?_⟩
  simp
def IsUnitMulZpow (u : V) (x : FractionRing V) : Prop :=
  ∃ (a b : ℕ) (w : Vˣ), x * algebraMap V _ (u ^ a) = algebraMap V _ (w * u ^ b)
theorem IsUnitMulZpow.div {u : V} {x y : FractionRing V} (hx : IsUnitMulZpow u x) (h : IsUnitMulZpow u (x * y)) : IsUnitMulZpow u y := by
  obtain ⟨a, b, w, e⟩ := hx
  obtain ⟨a', b', w', e'⟩ := h
  refine ⟨a' + b, a + b', w' * w⁻¹, ?_⟩
  have := congrArg (algebraMap V (FractionRing V)) w.mul_inv
  simp only [map_mul, map_pow, pow_add, Units.val_mul, map_one] at *
  generalize algebraMap V (FractionRing V) u = U at *
  generalize algebraMap V (FractionRing V) w = W at *
  generalize algebraMap V (FractionRing V) w⁻¹.val = W1 at *
  linear_combination (-(y * U ^ a' * W1)) * e + (U ^ a * W1) * e' - y * U ^ a' * U ^ b * this
theorem IsUnitMulZpow.unit {u : V} (w : Vˣ) : IsUnitMulZpow u (algebraMap V _ w) := ⟨0, 0, w, by simp⟩
theorem disc_prod_diagonal_upperSet {u : V} {b : Matrix (Fin n) (Fin n) (FractionRing V)} (hb : Up b) (h0 : ∀ l, b l l ≠ 0)
    (k : GL (Fin n) V) (h : ∀ (j : ℕ) (r c : Fin j → Fin n),
      T.Disc u ((b * k.val.map (algebraMap _ _)).submatrix r c).det) (P : Fin n → Prop)
    [DecidablePred P] (hP : ∀ i j, i ≤ j → P i → P j) : IsUnitMulZpow u (∏ l with P l, b l l) := by
  have e1 : (k.val.submatrix (Subtype.val : {l // P l} → _) id * k⁻¹.val.submatrix id Subtype.val) =
      (1 : Matrix {l // P l} {l // P l} V) := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp [Matrix.submatrix_one _ Subtype.val_injective]
  have e2 := cb (k.val.submatrix (Subtype.val : {l // P l} → _) id) (k⁻¹.val.submatrix id Subtype.val)
  rw [e1, Matrix.det_one] at e2
  obtain ⟨c, -, hc⟩ := IsLocalRing.exists_of_isUnit_sum (e2 ▸ isUnit_one)
  obtain ⟨w, hw⟩ := isUnit_of_mul_isUnit_right hc
  have e3 : (b * k.val.map (algebraMap _ _)).submatrix (Subtype.val : {l // P l} → _) c =
      b.submatrix Subtype.val Subtype.val *
        (k.val.submatrix (Subtype.val : {l // P l} → _) c).map (algebraMap _ _) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype P, add_eq_left]
    exact Finset.sum_eq_zero fun l _ => by
      rw [hb (lt_of_not_ge fun e => l.2 (hP _ _ e i.2)), zero_mul]
  have e4 : (b.submatrix (Subtype.val : {l // P l} → _) Subtype.val).det = ∏ l with P l, b l l := by
    rw [Matrix.det_of_upperTriangular (M := b.submatrix (Subtype.val : {l // P l} → _) Subtype.val)
      fun _ _ e => hb e]
    exact (Finset.prod_subtype _ (by simp) fun l => b l l).symm
  have e5 := h _ (Subtype.val ∘ (Fintype.equivFin {l // P l}).symm) (c ∘ (Fintype.equivFin {l // P l}).symm)
  rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self, e3, Matrix.det_mul, e4,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e5
  rw [Matrix.submatrix_submatrix] at hw
  simp only [Function.comp_id, Function.id_comp] at hw
  rw [← hw, mul_comm] at e5
  refine (IsUnitMulZpow.unit w).div (e5.resolve_left (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun l _ => h0 l)))
  exact (w.isUnit.map _).ne_zero
theorem disc_diagonal_of_minors {u : V} {b : Matrix (Fin n) (Fin n) (FractionRing V)} (hb : Up b) (h0 : ∀ l, b l l ≠ 0)
    (k : GL (Fin n) V) (h : ∀ (j : ℕ) (r c : Fin j → Fin n),
      T.Disc u ((b * k.val.map (algebraMap _ _)).submatrix r c).det) (l) : IsUnitMulZpow u (b l l) := by
  have a := disc_prod_diagonal_upperSet hb h0 k h (l ≤ ·) fun _ _ e e' => e'.trans e
  have a' := disc_prod_diagonal_upperSet hb h0 k h (l < ·) fun _ _ e e' => e'.trans_le e
  refine a'.div ?_
  convert a using 1
  rw [show (Finset.univ.filter (l ≤ ·)) = insert l (Finset.univ.filter (l < ·)) by
    ext; simp [le_iff_lt_or_eq, eq_comm, or_comm], Finset.prod_insert (by simp), mul_comm]
theorem isUnit_or_associated_of_disc_of_dvd {u x : V} (h0 : u ≠ 0) (h1 : ¬ IsUnit u) (h : IsUnitMulZpow u (algebraMap _ _ x)) (e : x ∣ u) :
    IsUnit x ∨ Associated x u := by
  obtain ⟨a, b, w, h⟩ := h
  rw [← map_mul, (IsFractionRing.injective V _).eq_iff] at h
  have ab : a ≤ b := by
    by_contra c
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 c)
    have : x * u ^ k * u = w := mul_right_cancel₀ (pow_ne_zero b h0) (by rw [← h]; ring)
    exact h1 (isUnit_of_mul_isUnit_right (this ▸ w.isUnit))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ab
  have : x = w * u ^ k := mul_right_cancel₀ (pow_ne_zero a h0) (by rw [h]; ring)
  rcases k with _ | k
  · left; simp [this]
  · right; exact associated_of_dvd_dvd e ⟨w * u ^ k, by rw [this]; ring⟩
theorem perm_of_card (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : (Finset.univ.filter P).card = (Finset.univ.filter Q).card) :
    ∃ w : Equiv.Perm (Fin n), ∀ l, P l ↔ Q (w⁻¹ l) := by
  have e : {l // P l} ≃ {l // Q l} := Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h)
  refine ⟨e.extendSubtype⁻¹, fun l => ⟨fun a => ?_, fun a => ?_⟩⟩
  · simpa using e.extendSubtype_mem l a
  · by_contra c
    exact e.extendSubtype_not_mem l c (by simpa using a)
theorem pow_inj' {d : V} (h0 : d ≠ 0) (h1 : ¬ IsUnit d) {a b : ℕ} (h : Associated (d ^ a) (d ^ b)) :
    a = b := le_antisymm ((pow_dvd_pow_iff h0 h1).1 h.dvd) ((pow_dvd_pow_iff h0 h1).1 h.symm.dvd)
theorem step {u d : V} (h0 : u ≠ 0) (h1 : ¬ IsUnit u) (hd : Associated d u ∨ IsUnit d) (a : ℕ)
    (b b' : GL (Fin n) (FractionRing V)) (ub : Up b.val) (ub' : Up b'.val) (db : ∀ l, IsUnitMulZpow u (b.val l l))
    (db' : ∀ l, IsUnitMulZpow u (b'.val l l)) (k k' : GL (Fin n) V)
    (e : b'.val = b.val * (k.val * Dm n d a * k'.val).map (algebraMap _ _)) :
    ∃ (w : Equiv.Perm (Fin n)) (n1 n2 : GL (Fin n) V), Up n1.val ∧ Up n2.val ∧
      k.val * Dm n d a * k'.val = n1.val * PermutedDiagonal d a w * n2.val := by
  have inj := IsFractionRing.injective V (FractionRing V)
  have d0 : d ≠ 0 := hd.elim (fun h => h.ne_zero_iff.2 h0) IsUnit.ne_zero
  have eC : k.val * Dm n d a * k'.val *
      (k'⁻¹.val * (Matrix.diagonal fun l : Fin n => if l.val < a then 1 else d) * k⁻¹.val) = d • 1 := by
    have : Dm n d a * (Matrix.diagonal fun l : Fin n => if l.val < a then 1 else d) = d • 1 := by
      rw [Dm, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      congr 1; ext l; split_ifs <;> simp
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc (Dm n d a), this]; simp
  have eD : Associated (k.val * Dm n d a * k'.val).det
      (d ^ (Finset.univ.filter fun l : Fin n => l.val < a).card) := by
    rw [Matrix.det_mul, Matrix.det_mul, Dm, Matrix.det_diagonal, Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact (associated_mul_unit_left _ _ k'.det.isUnit).trans (associated_unit_mul_left _ _ k.det.isUnit)
  generalize k.val * Dm n d a * k'.val = B at *
  generalize k'⁻¹.val * (Matrix.diagonal fun l : Fin n => if l.val < a then 1 else d) * k⁻¹.val = C at *
  have uB : Up B := Up.of_map inj (by
    rw [← Units.inv_mul_eq_iff_eq_mul] at e; exact e ▸ ub.inv.mul ub')
  have uC : Up C := Up.of_map inj (by
    have := congrArg (fun M => b'⁻¹.val * b.val * M.map (algebraMap V (FractionRing V))) eC
    simp only [Matrix.map_mul] at this
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b.val, ← e, Units.inv_mul_cancel_left] at this
    rw [this]
    refine (ub'.inv.mul ub).mul (Matrix.BlockTriangular.map _ ?_)
    rw [Matrix.smul_one_eq_diagonal]; exact Matrix.blockTriangular_diagonal _)
  have dv : ∀ l, B l l ∣ d := fun l => ⟨C l l, by rw [← uB.diag uC, eC]; simp⟩
  have : ∃ w : Equiv.Perm (Fin n), ∀ l, ((w⁻¹ l).val < a → Associated (B l l) d) ∧
      (¬ (w⁻¹ l).val < a → IsUnit (B l l)) := by
    rcases hd with hd | hd
    · have k1 : ∀ l, ¬ IsUnit (B l l) → Associated (B l l) d := fun l c => by
        have := db' l
        rw [e, ub.diag (uB.map _)] at this
        exact ((isUnit_or_associated_of_disc_of_dvd h0 h1 ((db l).div this) ((dv l).trans hd.dvd)).resolve_left c).trans hd.symm
      have k2 : Associated B.det (d ^ (Finset.univ.filter fun l => ¬ IsUnit (B l l)).card) := by
        rw [Matrix.det_of_upperTriangular uB, ← Finset.prod_const, Finset.prod_filter]
        refine Associated.prod _ _ _ fun l _ => ?_
        split_ifs with c
        · exact associated_one_iff_isUnit.2 c
        · exact k1 l c
      obtain ⟨w, hw⟩ := perm_of_card _ _ (pow_inj' d0 (hd.isUnit_iff.not.2 h1) (k2.symm.trans eD))
      exact ⟨w, fun l => ⟨fun c => k1 l ((hw l).2 c), fun c => by_contra fun c' => c ((hw l).1 c')⟩⟩
    · have := fun l => isUnit_of_dvd_unit (dv l) hd
      exact ⟨1, fun l => ⟨fun _ => (associated_one_iff_isUnit.2 (this l)).trans
        (associated_one_iff_isUnit.2 hd).symm, fun _ => this l⟩⟩
  obtain ⟨w, hw⟩ := this
  obtain ⟨n1, n2, a1, a2, a3⟩ := fac d0 uB uC eC _ (fun l => (hw l).1) fun l => (hw l).2
  exact ⟨w, n1, n2, a1, a2, by convert a3 using 3; unfold PermutedDiagonal; congr!⟩
end
end PadicHodge.TriangularMinors
end
section

open scoped Matrix Classical
open Polynomial

namespace PadicHodge
open TriangularMinors
theorem TriangularMinors.sol_of_fam {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (S : SpecialFibreDatum V n N) {H : S.Tp V[X]}
    (hH : S.SolX H) (s : V) (h : S.Tp V) (hs : S.φ s = s)
    (e : ∀ ψ i, (H ψ i).val.map (eval s) = (h ψ i).val) : S.Sol h := by
  obtain ⟨g, hg⟩ := hH
  let t := algebraMap V (FractionRing V) s
  refine ⟨fun ψ => Matrix.GeneralLinearGroup.map (evalRingHom t) (g ψ), fun ψ => ?_⟩
  have e1 : S.mat h ψ = (S.familyFrobeniusMatrix H ψ).map (evalRingHom s) := by
    rw [SpecialFibreDatum.familyFrobeniusMatrix, tupleProduct_map, SpecialFibreDatum.mat]
    simp only [partialDiagonal_map]
    simp only [coe_evalRingHom, e, eval_C]
  have e2 : S.φF t = t := by simp [t, SpecialFibreDatum.φF, IsFractionRing.map, hs]
  have := congrArg (·.map (evalRingHom t)) (hg ψ)
  simp only [Matrix.map_mul] at this
  rw [e1]
  convert this using 1
  · ext1 i j
    simp only [Matrix.map_apply, coe_evalRingHom, coe_mapRingHom]
    conv_rhs => rw [← e2, eval_map, eval₂_hom]
    rfl
  · congr 1; ext1 i j
    simp only [Matrix.map_apply, coe_evalRingHom, coe_mapRingHom, t, eval_map, eval₂_hom]

theorem sf1 : T.TorusDegeneration := by
  intro V _ _ _ n N S u act ⟨u0, u1, hA⟩ h g G hg G0 GS hm
  have inj := IsFractionRing.injective V (FractionRing V)
  have hd : ∀ ψ i, Associated (S.d ψ i) u ∨ IsUnit (S.d ψ i) := fun ψ i =>
    (em (act ψ i)).imp (hA ψ i).1 (hA ψ i).2
  have GU : ∀ ψ i, IsUnit (G ψ i) := fun ψ i => by
    induction i using Fin.induction with
    | zero => rw [G0]; exact (g ψ).isUnit.mul ((h ψ 0).isUnit.map (RingHom.mapMatrix _))
    | succ i ih =>
      rw [GS, Matrix.map_mul, partialDiagonal_map]
      refine ih.mul (IsUnit.mul ?_ ((h ψ _).isUnit.map (RingHom.mapMatrix _)))
      rw [Dm, Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro l
      split_ifs
      · exact ((map_ne_zero_iff _ inj).2
          ((hd ψ i).elim (fun h => h.ne_zero_iff.2 u0) IsUnit.ne_zero)).isUnit
      · exact isUnit_one
  choose b k ub hb using fun ψ i => iwasawa_decomposition_fractionRing (GU ψ i).unit
  choose β c uβ hβ using fun ψ => iwasawa_decomposition_fractionRing (g ψ)
  replace hb : ∀ ψ i, G ψ i = (b ψ i).val * (k ψ i).val.map (algebraMap _ _) :=
    fun ψ i => congrArg Units.val (hb ψ i)
  replace hβ : ∀ ψ, (g ψ).val = (β ψ).val * (c ψ).val.map (algebraMap _ _) :=
    fun ψ => congrArg Units.val (hβ ψ)
  have mi : ∀ x : GL (Fin n) V, x.val.map (algebraMap V (FractionRing V)) * x⁻¹.val.map (algebraMap _ _) = 1 :=
    fun x => by rw [← Matrix.map_mul]; simp
  have db : ∀ ψ i l, IsUnitMulZpow u ((b ψ i).val l l) := fun ψ i =>
    disc_diagonal_of_minors (ub ψ i) (fun l => ((ub ψ i).unit l).ne_zero) (k ψ i) (hb ψ i ▸ hm ψ i)
  choose w n1 n2 a1 a2 a3 using fun ψ (i : Fin N) => step u0 u1 (hd ψ i) (S.a i) _ _ (ub ψ i.castSucc)
    (ub ψ i.succ) (db ψ _) (db ψ _) (k ψ i.castSucc) (h ψ i.succ * (k ψ i.succ)⁻¹) (by
      have := GS ψ i
      rw [hb, hb] at this
      simp only [Matrix.map_mul, Units.val_mul, ← Matrix.mul_assoc] at this ⊢
      rw [← this, Matrix.mul_assoc, mi, Matrix.mul_one])
  have eφ : ∀ x : Matrix (Fin n) (Fin n) V, (x.map (algebraMap V (FractionRing V))).map S.φF =
      (x.map S.φ).map (algebraMap _ _) := fun x => by
    ext i j; simp [SpecialFibreDatum.φF, IsFractionRing.map]
  let z0 : S.J → GL (Fin n) V := fun ψ => (c ψ)⁻¹⁻¹ * h ψ 0 * (k ψ 0)⁻¹
  let z1 : S.J → GL (Fin n) V := fun ψ =>
    (k ψ (Fin.last N))⁻¹⁻¹ * Matrix.GeneralLinearGroup.map S.φ (c (S.prev ψ))⁻¹
  have uz0 : ∀ ψ, Up (z0 ψ).val := fun ψ => Up.of_map inj (by
    have := G0 ψ
    rw [hb, hβ, Matrix.mul_assoc, ← Units.inv_mul_eq_iff_eq_mul, ← Matrix.mul_assoc] at this
    simp only [z0, inv_inv, Units.val_mul, Matrix.map_mul]
    rw [← this, Matrix.mul_assoc, mi, Matrix.mul_one]
    exact (uβ ψ).inv.mul (ub ψ 0))
  have GN : ∀ ψ, G ψ (Fin.last N) = (g ψ).val * (S.mat h ψ).map (algebraMap _ _) := fun ψ => by
    rw [SpecialFibreDatum.mat, tupleProduct_map]
    exact apply_last_eq_mul_tup_of_succ _ _ (G ψ) _ (G0 ψ) fun i => by rw [GS, Matrix.map_mul]
  have cc : ∀ ψ, (c ψ).val.map S.φ * (c ψ)⁻¹.val.map S.φ = 1 := fun ψ => by
    rw [← Matrix.map_mul]; simp
  have uz1 : ∀ ψ, Up (z1 ψ).val := fun ψ => Up.of_map inj (by
    have := GN ψ
    rw [← hg, hb, hβ, ← Units.eq_inv_mul_iff_mul_eq, Matrix.map_mul, eφ] at this
    simp only [z1, inv_inv, Units.val_mul, Matrix.map_mul]
    change Up (_ * ((c (S.prev ψ))⁻¹.val.map S.φ).map _)
    rw [this, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, cc]
    simpa using (ub ψ _).inv.mul ((uβ _).map S.φF))
  let m : S.Tp V := fun ψ i => (Fin.cons (z0 ψ) (n2 ψ) : Fin (N + 1) → _) i *
    (Fin.snoc (n1 ψ) (z1 ψ) : Fin (N + 1) → _) i
  have um : ∀ ψ i, Up (m ψ i).val := fun ψ i => by
    refine Matrix.BlockTriangular.mul ?_ ?_
    · induction i using Fin.cases <;> simp [uz0, a2]
    · induction i using Fin.lastCases <;> simp [uz1, a1]
  have E1 := eqT_mk S h (fun ψ i => (k ψ i)⁻¹) (fun ψ => (c ψ)⁻¹)
    (fun ψ i => n1 ψ i * pmU V (w ψ i)) (fun ψ i => (pmU V (w ψ i))⁻¹ * n2 ψ i) fun ψ i => by
      have := a3 ψ i
      rw [Matrix.mul_assoc, ← Units.eq_inv_mul_iff_mul_eq] at this
      rw [this]
      simp only [Units.val_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (pmU V _).val, pmU_mul_Dm_eq_Dw_mul_pmU, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have E2 : EqC S (fun ψ => (c ψ)⁻¹) h fun ψ => cj (w ψ) (m ψ) := by
    convert E1 using 3 with ψ i
    rw [cj, ← mul_assoc, mul_assoc]
    congr 1
    · induction i using Fin.cases <;> simp [z0]
    · induction i using Fin.lastCases <;> simp [z1]
  have E3 : ∀ ψ, (β (S.prev ψ)).val.map S.φF =
      (β ψ).val * (S.mat (fun ψ => cj (w ψ) (m ψ)) ψ).map (algebraMap _ _) := fun ψ => by
    obtain ⟨q, q', h1, h2⟩ := E2
    have := hg ψ
    rw [hβ, hβ, Matrix.map_mul, eφ] at this
    rw [mat_eq S h1 h2, inv_inv, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← this, Matrix.mul_assoc, ← Matrix.map_mul, cc]
    simp
  choose v hv using fun ψ i l => (um ψ i).unit l
  obtain ⟨h', d1, d2⟩ := exists_isDg_eqT_cj_dgU S w v
  have F : S.IsFamilyEndpoints (fun ψ => cj (w ψ) fun i => dgU (v ψ i)) fun ψ => cj (w ψ) (m ψ) := by
    refine ⟨fun ψ => cj (w ψ) fun i => twU (m ψ i) (um ψ i), ⟨fun ψ => twU (β ψ) (uβ ψ), fun ψ => ?_⟩,
      fun ψ i => ⟨permTwist_map (evalRingHom (0 : V)) _ _ _ _ ?_,
        permTwist_map (evalRingHom (1 : V)) (w ψ) (fun i => twU (m ψ i) (um ψ i)) (m ψ) i (torusTwist_map_eval_one _)⟩⟩
    · obtain ⟨t1, t2⟩ := up_tup_and_tw_tup (fun i => (m ψ i).val) (fun i => PermutedDiagonal (S.d ψ i) (S.a i) (w ψ i)) (um ψ)
        fun _ => Matrix.blockTriangular_diagonal _
      have := E3 ψ
      rw [SpecialFibreDatum.mat, tup_cj_Dm_eq_tup_Dw] at this
      rw [SpecialFibreDatum.familyFrobeniusMatrix, tup_cj_Dm_eq_tup_Dw]
      simp only [twU]
      rw [tw_map, this, tw_mul (uβ ψ) (t1.map _), ← tw_map, t2]
      simp only [PermutedDiagonal, tw_diag, apply_ite C, map_one]
    · simp only [twU, dgU, hv]; exact torusTwist_map_eval_zero_of_upper (um ψ i)
  obtain ⟨Hx, s1, s2⟩ := id F
  exact ⟨w, h', d1, d2.sol S (sol_of_fam S s1 0 _ (map_zero _) fun ψ i => (s2 ψ i).1),
    ((Relation.ReflTransGen.single (.inl ⟨_, E2⟩)).tail (.inr (.inr F))).tail (.inl d2)⟩
end PadicHodge
end
section

open scoped Classical Matrix
open Polynomial Matrix

namespace PadicHodge.Z
open TriangularMinors
noncomputable section
variable {L T : Type} [Field L] [CommRing T] {n : ℕ}

def NilpotentJordanBlock (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := fun i j => if j.val = i + 1 then 1 else 0
theorem map_Jn_eq_Jn {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (NilpotentJordanBlock R n).map f = NilpotentJordanBlock S n := by
  ext i j; simp [NilpotentJordanBlock, apply_ite f]
theorem mul_nilpotentJordanBlock_apply (M : Matrix (Fin n) (Fin n) T) (i j : Fin n) :
    (M * NilpotentJordanBlock T n) i j = if h : 0 < j.val then M i ⟨j - 1, by omega⟩ else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩ (fun k _ hk => by
      rw [NilpotentJordanBlock, if_neg (fun e => hk (Fin.ext (by simp; omega))), mul_zero]) (by simp), NilpotentJordanBlock,
      if_pos (by simp; omega), mul_one]
  · exact Finset.sum_eq_zero fun k _ => by rw [NilpotentJordanBlock, if_neg (by omega), mul_zero]
theorem nilpotentJordanBlock_mul_apply (M : Matrix (Fin n) (Fin n) T) (i k j : Fin n) (h : k.val = i + 1) : (NilpotentJordanBlock T n * M) i j = M k j := by
  rw [mul_apply, Finset.sum_eq_single k (fun l _ hl => by
      rw [NilpotentJordanBlock, if_neg (fun e => hl (Fin.ext (by omega))), zero_mul]) (by simp), NilpotentJordanBlock, if_pos h, one_mul]
theorem up_and_diag_eq_pow_of_Jn_mul_eq_smul {M : Matrix (Fin n) (Fin n) T} {a : T} (h : NilpotentJordanBlock T n * M = a • (M * NilpotentJordanBlock T n)) :
    Up M ∧ ∀ i z : Fin n, z.val = 0 → M i i = a ^ i.val * M z z := by
  have e : ∀ i k j : Fin n, k.val = i + 1 → M k j = a * if h : 0 < j.val then M i ⟨j - 1, by omega⟩ else 0 :=
    fun i k j hk => by rw [← nilpotentJordanBlock_mul_apply M i k j hk, h, Matrix.smul_apply, mul_nilpotentJordanBlock_apply, smul_eq_mul]
  constructor
  · suffices ∀ m (j i : Fin n), j.val = m → j < i → M i j = 0 from fun i j h => this _ j i rfl h
    intro m
    induction m with
    | zero => intro j i h1 h2; rw [e ⟨i - 1, by omega⟩ i j (by simp; omega), dif_neg (by omega), mul_zero]
    | succ m ih =>
      intro j i h1 h2
      rw [e ⟨i - 1, by omega⟩ i j (by simp; omega), dif_pos (by omega), ih _ _ (by simp; omega)
        (by simp [Fin.lt_def]; omega), mul_zero]
  · rintro ⟨i, hi⟩ z hz
    induction i with
    | zero => rw [show z = ⟨0, hi⟩ from Fin.ext hz]; simp
    | succ i ih =>
      rw [e ⟨i, by omega⟩ _ _ rfl, dif_pos (by simp), pow_succ', mul_assoc, ← ih (by omega)]; rfl
theorem jordan (N : Matrix (Fin (n + 1)) (Fin (n + 1)) L) (h : IsNilpotent N) (h1 : N ^ n ≠ 0) :
    ∃ Y : GL (Fin (n + 1)) L, N * Y.val = Y.val * NilpotentJordanBlock L (n + 1) := by
  have h0 : N ^ (n + 1) = 0 := by
    have := (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    have h2 := aeval_self_charpoly N
    rw [sub_eq_zero.1 this] at h2
    simpa using h2
  obtain ⟨v, hv⟩ : ∃ v, N ^ n *ᵥ v ≠ 0 := not_forall.1 fun e => h1 (ext_of_mulVec_single fun j => by rw [e, zero_mulVec])
  let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) L := of fun i j => (N ^ (n - j) *ᵥ v) i
  have hY : IsUnit Y := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero Y.mulVecLin).2 fun c hc => by
    have e : ∑ j : Fin (n + 1), c j • (N ^ (n - j) *ᵥ v) = 0 := by
      rw [← hc]; ext i; simp [Y, mulVec, dotProduct, mul_comm]
    by_contra h2
    obtain ⟨j, j1, j2⟩ := Finset.exists_max_image (Finset.univ.filter fun j => c j ≠ 0) id
      (by simpa [Finset.Nonempty, funext_iff] using h2)
    have e2 := congrArg (N ^ j.val *ᵥ ·) e
    simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_add, mulVec_zero] at e2
    rw [Finset.sum_eq_single j (fun k _ hk => by
      by_cases h3 : c k = 0
      · rw [h3, zero_smul]
      · have : k < j := lt_of_le_of_ne (j2 k (by simpa using h3)) hk
        rw [pow_eq_zero_of_le (by have := Fin.lt_def.1 this; have := j.2; omega) h0, zero_mulVec, smul_zero]) (by simp),
      show j + (n - j) = n by omega] at e2
    exact (smul_ne_zero (by simpa using j1) hv) e2)
  obtain ⟨Y', hY'⟩ := hY
  refine ⟨Y', ?_⟩
  rw [hY']
  ext i j
  rw [mul_nilpotentJordanBlock_apply]
  change (N *ᵥ (N ^ (n - j) *ᵥ v)) i = _
  rw [mulVec_mulVec, ← pow_succ']
  split_ifs with h
  · simp only [Y, of_apply]; congr 3; omega
  · rw [show n - j + 1 = n + 1 by omega, h0]; simp
theorem der_zero [Algebra L T] [CharZero L] {f : T[X]} (h : derivative f = 0) : f = C (f.coeff 0) := by
  ext i
  rcases i with _ | i
  · simp
  have := congrArg (coeff · i) h
  simp only [coeff_derivative, coeff_zero] at this
  rw [coeff_C_succ]
  refine (IsUnit.mul_left_eq_zero ?_).1 this
  simpa using (IsUnit.mk0 ((i + 1 : ℕ) : L) (by exact_mod_cast i.succ_ne_zero)).map (algebraMap L T)
theorem upper_and_diag_const_of_derivative_eq_mul_jordan (L : Type) [Field L] [Algebra L T] [CharZero L] {V : Matrix (Fin n) (Fin n) T[X]}
    (h : V.map (fun f => -derivative f) = V * NilpotentJordanBlock _ n) (h0 : Up (V.map constantCoeff)) :
    Up V ∧ ∀ i, V i i = C ((V i i).coeff 0) := by
  have e : ∀ i j : Fin n, -derivative (V i j) = if h : 0 < j.val then V i ⟨j - 1, by omega⟩ else 0 :=
    fun i j => by rw [← mul_nilpotentJordanBlock_apply, ← h]; rfl
  have u : ∀ m (j i : Fin n), j.val = m → j < i → V i j = 0 := fun m => by
    induction m with
    | zero =>
      intro j i h1 h2
      rw [der_zero (L := L) (neg_eq_zero.1 ((e i j).trans (dif_neg (by omega)))),
        show (V i j).coeff 0 = 0 from h0 h2, map_zero]
    | succ m ih =>
      intro j i h1 h2
      rw [der_zero (L := L) (neg_eq_zero.1 ((e i j).trans ((dif_pos (by omega)).trans (ih _ _ (by simp; omega)
        (by simp [Fin.lt_def]; omega))))), show (V i j).coeff 0 = 0 from h0 h2, map_zero]
  refine ⟨fun i j h => u _ j i rfl h, fun i => der_zero (L := L) (neg_eq_zero.1 ((e i i).trans ?_))⟩
  split_ifs with h
  · exact u _ _ _ rfl (by simp [Fin.lt_def]; omega)
  · rfl

def LeadingColumnMinorsBound (F : Subring T) (t : T) (W : Matrix (Fin n) (Fin n) T) : Prop :=
  ∀ k (hk : k ≤ n) (r : Fin k → Fin n), ∃ x ∈ F, (W.submatrix r (Fin.castLE hk)).det = t ^ k.choose 2 * x
theorem LeadingColumnMinorsBound.left {F : Subring T} {t : T} {W X : Matrix (Fin n) (Fin n) T} (h : LeadingColumnMinorsBound F t W) (hX : ∀ i j, X i j ∈ F) :
    LeadingColumnMinorsBound F t (X * W) := fun k hk r => by
  choose x h1 h2 using h k hk
  refine ⟨∑ f : Fin k → Fin n, (∏ j, X (r j) (f j)) * x f,
    sum_mem fun f _ => mul_mem (prod_mem fun _ _ => hX _ _) (h1 f), ?_⟩
  rw [← det_transpose, submatrix_mul _ _ _ id _ Function.bijective_id, transpose_mul, cb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_left_comm, ← h2, ← det_transpose (W.submatrix f _)]; rfl
theorem minor_right {W E : Matrix (Fin n) (Fin n) T} (h : Up E) (h1 : ∀ i, E i i = 1) {k} (hk : k ≤ n)
    (r : Fin k → Fin n) : ((W * E).submatrix r (Fin.castLE hk)).det = (W.submatrix r (Fin.castLE hk)).det := by
  have : (W * E).submatrix r (Fin.castLE hk) =
      W.submatrix r (Fin.castLE hk) * E.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j
    simp only [submatrix_apply, mul_apply]
    refine (Finset.sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn (by simp) (fun l _ hl => ?_)
      fun _ _ => rfl).symm
    refine (congrArg _ (h (show Fin.castLE hk j < l from ?_))).trans (mul_zero _)
    by_contra c
    exact hl ⟨⟨l, by have := j.2; simp [Fin.lt_def] at c; omega⟩, by simp, rfl⟩
  rw [this, det_mul, det_of_isUpperTriangular (M := E.submatrix (Fin.castLE hk) (Fin.castLE hk))
    fun i j e => h e]
  simp [h1]
theorem sum_inj {k : ℕ} (f : Fin k → ℕ) (h : Function.Injective f) : k.choose 2 ≤ ∑ i, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i, hi⟩ := Finite.exists_max f
    have h1 : k + 1 ≤ f i + 1 := by
      simpa using Fintype.card_le_of_injective (fun j => (⟨f j, Nat.lt_succ_of_le (hi j)⟩ : Fin (f i + 1)))
        fun a b e => h (congrArg Fin.val e)
    have := ih (f ∘ i.succAbove) (h.comp Fin.succAbove_right_injective)
    rw [Fin.sum_univ_succAbove _ i, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    exact add_le_add (by omega) this
theorem sum_val (k : ℕ) : ∑ i : Fin k, i.val = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]
theorem LeadingColumnMinorsBound.shape {F : Subring T} {t : T} (ht : t ∈ F) {M G : Matrix (Fin n) (Fin n) T} (hM : ∀ i j, M i j ∈ F)
    (hG : ∀ i j, G i j ∈ F) {l : Fin n → ℕ} (hl : Function.Injective l) :
    LeadingColumnMinorsBound F t (M * (diagonal (fun i => t ^ l i) * G)) := fun k hk r => by
  have : ∀ f : Fin k → Fin n, ∃ x ∈ F, (∏ j, t ^ l (f j) * G (f j) (Fin.castLE hk j)) * (M.submatrix r f).det =
      t ^ k.choose 2 * x := fun f => by
    by_cases h : Function.Injective f
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (sum_inj _ (hl.comp h))
      refine ⟨t ^ d * (∏ j, G (f j) (Fin.castLE hk j)) * (M.submatrix r f).det, mul_mem (mul_mem (pow_mem ht _)
        (prod_mem fun _ _ => hG _ _)) ?_, ?_⟩
      · rw [det_apply']
        exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hM _ _)
      · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ j, l (f j) = _ from hd, pow_add]; ring
    · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 h
      exact ⟨0, zero_mem _, by rw [det_zero_of_column_eq ne fun _ => by simp [e]]; simp⟩
  choose x h1 h2 using this
  refine ⟨∑ f, x f, sum_mem fun f _ => h1 f, ?_⟩
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, cb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [← h2]; simp

theorem flag [Algebra L T] [Nontrivial T] (φ : T →ₐ[L] T) (F : Subring T) (hF : ∀ a, algebraMap L T a ∈ F)
    (t : Tˣ) (q : T) (ht : φ t = q * t) (hfs : ∀ x ∈ F, φ x = x → ∃ a, x = algebraMap L T a)
    (W : GL (Fin n) T) (Φ : Matrix (Fin n) (Fin n) T) (h1 : Up Φ) (h2 : ∀ i, Φ i i = q ^ i.val)
    (h3 : W.val.map φ = W.val * Φ) (h4 : LeadingColumnMinorsBound F t W.val) (k : ℕ) (hk : k ≤ n) :
    ∃ X : GL (Fin n) L, ∀ i j : Fin n, j.val < k → j ≤ i →
      (X.val.map (algebraMap L T) * W.val) i j = if i = j then t.val ^ j.val else 0 := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih (by omega)
    have h5 := h4.left (X := X.val.map (algebraMap L T)) fun i j => hF _
    have h6 : (X.val.map (algebraMap L T) * W.val).map φ = X.val.map (algebraMap L T) * W.val * Φ := by
      rw [Matrix.map_mul (f := φ), h3, mul_assoc, Matrix.map_map]; congr 2; ext; simp
    have h7 : IsUnit (X.val.map (algebraMap L T) * W.val) :=
      (X.isUnit.map (algebraMap L T).mapMatrix).mul W.isUnit
    obtain ⟨V, hV⟩ : ∃ V, V = X.val.map (algebraMap L T) * W.val := ⟨_, rfl⟩
    rw [← hV] at hX h5 h6 h7
    let κ : Fin n := ⟨k, hk⟩
    have hb : ∀ i, ∃ b, κ ≤ i → V i κ = t.val ^ k * algebraMap L T b := fun i => by
      by_cases hi : κ ≤ i
      swap; · exact ⟨0, fun h => absurd h hi⟩
      obtain ⟨x, x1, x2⟩ := h5 (k + 1) hk (Fin.lastCases i fun j => Fin.castLE hk j.castSucc)
      rw [det_of_isUpperTriangular (fun a b hab => by
          replace hab : b.val < a.val := hab
          have hb : b.val < k := by have := a.2; omega
          replace hi : k ≤ i.val := hi
          refine (hX _ _ hb ?_).trans (if_neg ?_) <;> induction a using Fin.lastCases <;>
            simp [Fin.le_def, Fin.ext_iff] at hab ⊢ <;> omega),
        Fin.prod_univ_castSucc] at x2
      simp only [submatrix_apply, Fin.lastCases_castSucc, Fin.lastCases_last] at x2
      rw [Finset.prod_congr rfl fun j _ => (hX _ _ (by simp) le_rfl).trans (if_pos rfl),
        Finset.prod_pow_eq_pow_sum, Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm k (k.choose _), pow_add,
        mul_assoc, show ∑ j : Fin k, (Fin.castLE hk j.castSucc).val = k.choose 2 from sum_val k] at x2
      have x3 : V i κ = t.val ^ k * x := (t.isUnit.pow _).mul_left_cancel x2
      have x4 := congrFun (congrFun h6 i) κ
      rw [map_apply, mul_apply, Finset.sum_eq_single κ (fun j _ hj => by
        rcases lt_or_gt_of_ne hj with e | e
        · rw [hX i j e (e.le.trans hi), if_neg (e.trans_le hi).ne', zero_mul]
        · rw [h1 e, mul_zero]) (by simp), h2, x3, map_mul, map_pow, ht] at x4
      have hq : IsUnit q := isUnit_of_mul_isUnit_left (ht ▸ t.isUnit.map φ)
      obtain ⟨a, rfl⟩ := hfs x x1 (((hq.mul t.isUnit).pow k).mul_left_cancel (x4.trans (by ring)))
      exact ⟨a, fun _ => x3⟩
    choose b hb using hb
    obtain ⟨i0, i1, i2⟩ : ∃ i, κ ≤ i ∧ b i ≠ 0 := by
      by_contra! c
      have := (isUnit_iff_isUnit_det _).1 h7
      rw [twoBlockTriangular_det V (· < κ) fun i hi j hj => (hX i j hj (hj.le.trans (not_lt.1 hi))).trans
        (if_neg fun e : i = j => hi (e ▸ hj)), det_eq_zero_of_column_eq_zero (A := toSquareBlockProp V fun i => ¬ i < κ)
        ⟨κ, lt_irrefl _⟩
        fun i => (hb i (not_lt.1 i.2)).trans (by simp [c i (not_lt.1 i.2)]), mul_zero] at this
      exact not_isUnit_zero this
    let s := Equiv.swap κ i0
    have hs : ∀ j, j < κ → s j = j := fun j h => Equiv.swap_apply_of_ne_of_ne h.ne (h.trans_le i1).ne
    let Y : Matrix (Fin n) (Fin n) L := of fun i j =>
      if j = κ then (if κ ≤ i then b i else 0) else if i = s j then 1 else 0
    have hm : ∀ {R : Type} [CommRing R] (f : L →+* R) (c : Fin n → R) i, (Y.map f *ᵥ c) i =
        (if κ ≤ i then f (b i) else 0) * c κ + if i = i0 then 0 else c (s i) := fun f c i => by
      rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ κ)]
      simp only [Y, map_apply, of_apply, if_true, apply_ite f, map_zero, map_one]
      congr 1
      by_cases h : i = i0
      · rw [if_pos h]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj), if_neg, zero_mul]
        intro e
        exact Finset.ne_of_mem_erase hj (s.injective (by rw [← e, h, Equiv.swap_apply_left]))
      · have : s i ≠ κ := fun e => h (by rw [← Equiv.swap_apply_self κ i0 i, show Equiv.swap κ i0 i = κ from e,
          Equiv.swap_apply_left])
        rw [Finset.sum_eq_single (s i) (fun j hj e => by
          rw [if_neg (Finset.ne_of_mem_erase hj), if_neg fun e' => e (by simp [e', s]), zero_mul])
          (by simp [this]), if_neg h, if_neg this, if_pos (by simp [s]), one_mul]
    obtain ⟨Y', hY⟩ : IsUnit Y := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero Y.mulVecLin).2
      fun c hc => by
        have e := fun i => (hm (RingHom.id _) c i).symm.trans (congrFun hc i)
        have e0 : c κ = 0 := by simpa [i1, i2] using e i0
        ext j
        by_cases h : j = κ
        · rw [h, e0]; rfl
        · have : s j ≠ i0 := fun e => h (s.injective (e.trans (Equiv.swap_apply_left _ _).symm))
          simpa [e0, this, s] using e (s j))
    refine ⟨Y'⁻¹ * X, fun i j j1 j2 => ?_⟩
    have key : Y.map (algebraMap L T) *ᵥ (fun i => if i < κ then V i j else if i = j then t.val ^ j.val else 0) =
        fun i => V i j := funext fun i => by
      rw [hm]
      by_cases h : i < κ
      · simp [h.not_ge, (h.trans_le i1).ne, hs i h, h]
      have h' : ¬ s i < κ := fun e => h (by rwa [← s.injective (hs _ e)])
      rcases (show j < κ ∨ j = κ from lt_or_eq_of_le (Nat.le_of_lt_succ j1)) with e | rfl
      · rw [hX i j e (e.le.trans (not_lt.1 h))]
        simp [h', e.ne', (e.trans_le (not_lt.1 h)).ne', (e.trans_le (not_lt.1 h')).ne']
      · have : s i = κ → i = i0 := fun e => s.injective (e.trans (Equiv.swap_apply_right _ _).symm)
        rw [hb i (not_lt.1 h)]
        simp only [not_lt.1 h, h', lt_irrefl, if_true, if_false, mul_comm]
        split_ifs with a b
        · exact add_zero _
        · exact absurd (this b) a
        · exact add_zero _
    have := congrFun (congrArg (Y'⁻¹.val.map (algebraMap L T) *ᵥ ·) key) i
    rw [mulVec_mulVec, ← hY, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
    rw [Units.val_mul, Matrix.map_mul, mul_assoc, ← hV]
    refine this.symm.trans ?_
    split_ifs with a b b
    · exact (hX i j (j2.trans_lt a) j2).trans (if_pos b)
    · exact (hX i j (j2.trans_lt a) j2).trans (if_neg b)
    · rfl
    · rfl
end
end PadicHodge.Z
end
