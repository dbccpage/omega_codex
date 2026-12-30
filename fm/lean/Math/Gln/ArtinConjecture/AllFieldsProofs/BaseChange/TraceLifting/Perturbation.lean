import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TraceLifting.MatrixTraces

noncomputable section
namespace ArtinAllFieldsProofs.TraceLiftingSteps
open PowerSeries ArtinAllFields.EisensteinLadder

variable {n : ℕ}

section
variable {R : Type} [CommRing R] {t : R}

def wt (t : R) (i k : Fin (n+1)) : R := if k = Fin.last n ∧ i ≠ Fin.last n then t else 1

theorem wt_mul (t : R) (i j k : Fin (n+1)) : wt t i j * wt t j k = wt t i k * coneStructureConst t i j k := by
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;> by_cases hk : k = Fin.last n <;>
    simp [wt, coneStructureConst, Same, hi, hj, hk]

def toMat (t : R) : Cone n t →+* Matrix (Fin (n+1)) (Fin (n+1)) R where
  toFun a := Matrix.of fun i k => wt t i k * a.m i k
  map_one' := by ext i k; by_cases h : i = k <;> simp [wt, Matrix.one_apply, h]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]
  map_mul' a b := by
    ext i k
    simp only [Matrix.of_apply, Cone.mul_m, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination -(a.m i j * b.m j k) * wt_mul t i j k

theorem toMat_diag (a : Cone n t) (i : Fin (n+1)) : toMat t a i i = a.m i i := by simp [toMat, wt]

theorem toMat_trace (a : Cone n t) : (toMat t a).trace = a.m.trace := by
  simp [Matrix.trace, toMat_diag]

theorem trace_mul_comm (a b : Cone n t) : (a * b).m.trace = (b * a).m.trace := by
  rw [← toMat_trace (a * b), ← toMat_trace (b * a), map_mul, map_mul, Matrix.trace_mul_comm]

theorem trace_mul (a b : Cone n t) :
    (a * b).m.trace = ∑ i, ∑ k, coneStructureConst t i k i * (a.m i k * b.m k i) := by
  simp [Matrix.trace, Cone.mul_m]
end

variable {Ω Γ : Type} [Field Ω]

theorem red_m (a : Cone n (X : Ω⟦X⟧)) (i k) :
    (Cone.map constantCoeff constantCoeff_X a).m i k = constantCoeff (a.m i k) := rfl

theorem red_trace (a : Cone n (X : Ω⟦X⟧)) :
    (Cone.map constantCoeff constantCoeff_X a).m.trace = constantCoeff a.m.trace := by
  simp [Matrix.trace]

theorem trace_part [CharZero Ω] (hn : 0 < n) {m : ℕ} (hm : 0 < m) (y : Cone n (X : Ω⟦X⟧))
    (δ : Fin (n+1) → Ω⟦X⟧) (hδ : Function.Injective fun i => constantCoeff (δ i)) {a b : Ω}
    (h : ∀ k : ℕ, X ^ (m + 1) ∣ (y ^ k).m.trace - ∑ i, δ i ^ k +
      X ^ m * C (a * (Cone.map constantCoeff constantCoeff_X y ^ k).m.trace +
        b * (Cone.map constantCoeff constantCoeff_X y ^ k).m (Fin.last n) (Fin.last n))) :
    a = 0 ∧ b = 0 := by
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine trace_part_matrix (N := Fin.last n) (toMat X y) (fun i hi => ?_) hm δ hδ fun k => ?_
  · simp [toMat, wt, hi]
  · rw [← map_pow, toMat_trace, toMat_diag]
    simpa only [← map_pow, red_trace, red_m] using h k

def Deep (p q : ℕ) (a : Cone n (X : Ω⟦X⟧)) : Prop :=
  ∀ i k, X ^ (if Same i k then q else p) ∣ a.m i k

theorem Deep.zero {p q : ℕ} : Deep p q (0 : Cone n (X : Ω⟦X⟧)) := fun i k => by simp

theorem Deep.add {p q : ℕ} {a b : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) (hb : Deep p q b) :
    Deep p q (a + b) := fun i k => dvd_add (ha i k) (hb i k)

theorem deep_any (a : Cone n (X : Ω⟦X⟧)) : Deep 0 0 a := fun i k => by simp

theorem Deep.mono {p q p' q' : ℕ} {a : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) (h1 : p' ≤ p) (h2 : q' ≤ q) :
    Deep p' q' a := fun i k => dvd_trans (pow_dvd_pow _ (by split_ifs <;> assumption)) (ha i k)

theorem Deep.mul {p q p' q' : ℕ} {a b : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) (hb : Deep p' q' b)
    (hpq : p ≤ q) (hpq' : p' ≤ q') :
    Deep (p + p') (min (q + q') (p + p' + 1)) (a * b) := by
  intro i k
  rw [Cone.mul_m]
  refine Finset.dvd_sum fun j _ => ?_
  have hab := mul_dvd_mul (ha i j) (hb j k)
  rw [← pow_add] at hab
  by_cases hik : Same i k
  · rw [if_pos hik]
    by_cases hij : Same i j
    · have hjk : Same j k := by unfold Same at *; tauto
      rw [if_pos hij, if_pos hjk] at hab
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hab) _
    · have hjk : ¬ Same j k := by unfold Same at *; tauto
      rw [if_neg hij, if_neg hjk] at hab
      refine dvd_trans (pow_dvd_pow _ (min_le_right _ _)) ?_
      rw [coneStructureConst, if_pos ⟨hik, hij⟩, pow_succ']
      exact mul_dvd_mul_left _ hab
  · rw [if_neg hik]
    refine dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ ?_) hab) _
    split_ifs <;> omega

theorem Deep.mul_any {p q : ℕ} {a : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (b : Cone n (X : Ω⟦X⟧)) : Deep p q (a * b) :=
  (ha.mul (deep_any b) hpq le_rfl).mono le_rfl (le_min le_rfl hqp)

theorem Deep.any_mul {p q : ℕ} {a : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (b : Cone n (X : Ω⟦X⟧)) : Deep p q (b * a) :=
  ((deep_any b).mul ha le_rfl hpq).mono (by simp) (by simp only [Nat.zero_add]; exact le_min le_rfl hqp)

theorem Deep.trace {p q : ℕ} {a : Cone n (X : Ω⟦X⟧)} (ha : Deep p q a) : X ^ q ∣ a.m.trace :=
  Finset.dvd_sum fun i _ => by simpa [Same] using ha i i

theorem prod_deep {p q : ℕ} (hpq : p ≤ q) (hqp : q ≤ p + 1) (r r' : Γ → Cone n (X : Ω⟦X⟧))
    (h : ∀ g, Deep p q (r' g - r g)) (w : List Γ) : Deep p q ((w.map r').prod - (w.map r).prod) := by
  induction w with
  | nil => simpa using Deep.zero
  | cons g w ih =>
    have e : ((g :: w).map r').prod - ((g :: w).map r).prod =
        (r' g - r g) * (w.map r').prod + r g * ((w.map r').prod - (w.map r).prod) := by
      simp [sub_mul, mul_sub]
    rw [e]
    exact ((h g).mul_any hpq hqp _).add (ih.any_mul hpq hqp _)

theorem first_order {p q p' q' : ℕ} (hpq : p ≤ q) (hqp : q ≤ p + 1) 
    (hpq' : p' ≤ q') (hqp' : q' ≤ p' + 1) (h1 : p' ≤ p + p) (h2 : q' ≤ min (q + q) (p + p + 1))
    (r ε : Γ → Cone n (X : Ω⟦X⟧)) (h : ∀ g, Deep p q (ε g)) (w : List Γ) :
    Deep p' q' ((w.map fun g => r g + ε g).prod - (w.map r).prod -
      ∑ i : Fin w.length, ((w.take i).map r).prod * ε w[i] * ((w.drop (i + 1)).map r).prod) := by
  induction w with
  | nil => simpa using Deep.zero
  | cons g w ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.take_zero, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.map_nil,
      List.prod_nil, one_mul, List.map_cons, List.prod_cons, mul_assoc (r g), ← Finset.mul_sum] at ih ⊢
    have e : ∀ (a b c d s : Cone n (X : Ω⟦X⟧)),
        (a + b) * c - a * d - (b * d + a * s) = a * (c - d - s) + b * (c - d) := fun a b c d s => by
      simp only [add_mul, mul_sub]; abel
    rw [e]
    refine (ih.any_mul hpq' hqp' _).add ?_
    refine ((h g).mul (prod_deep hpq hqp r (fun g => r g + ε g) (fun g => ?_) w) hpq hpq).mono h1 h2
    simpa using h g

theorem step [Monoid Γ] [CharZero Ω] (hn : 0 < n) (x : ConeRepresentation n Γ Ω) (T : Γ → Ω⟦X⟧) {m p : ℕ}
    (hp : 0 < p) (hpm : p ≤ m) (hmp : m ≤ p + 1) (h2 : m ≤ p + p)
    (r : Γ → Cone n (X : Ω⟦X⟧)) (hred : ∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g)
    (hdvd : ∀ w : List Γ, X ^ m ∣ T w.prod - (w.map r).prod.m.trace)
    (hcyc : ∃ (g : Γ) (δ : Fin (n+1) → Ω⟦X⟧), Function.Injective (fun i => constantCoeff (δ i)) ∧
      ∀ k : ℕ, X ^ (m + 1) ∣ T (g ^ k) - ∑ i, δ i ^ k)
    (a b : Ω) (D : Γ → Full n → Ω) (hD : p + 1 = m ∨ ∀ g i k, ¬ Same i k → D g (i, k) = 0)
    (hexp : ∀ w : List Γ, coeff m (T w.prod - (w.map r).prod.m.trace) =
      a * (x w.prod).m.trace + b * (x w.prod).m (Fin.last n) (Fin.last n) +
        ∑ i : Fin w.length, ∑ j : Full n, D w[i] j * (x (w.drop (i + 1) ++ w.take i).prod).m j.1 j.2) :
    ∃ r' : Γ → Cone n (X : Ω⟦X⟧), (∀ g, Cone.map constantCoeff constantCoeff_X (r' g) = x g) ∧
      (∀ w : List Γ, X ^ (m + 1) ∣ T w.prod - (w.map r').prod.m.trace) ∧
      ∀ g i k, X ^ p ∣ (r' g).m i k - (r g).m i k := by
  have hprod : ∀ w : List Γ, Cone.map constantCoeff constantCoeff_X (w.map r).prod = x w.prod := fun w => by
    rw [map_list_prod, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g _ => hred g)
  let ε : Γ → Cone n (X : Ω⟦X⟧) := fun g =>
    ⟨Matrix.of fun i k => X ^ (if Same i k then m else p) * C (D g (k, i))⟩
  have hε : ∀ g, Deep p m (ε g) := fun g i k => dvd_mul_right _ _
  have hεX : ∀ g i k, X ^ p ∣ (ε g).m i k := fun g i k =>
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by split_ifs <;> omega)) _
  have hpair : ∀ g (y : Cone n (X : Ω⟦X⟧)),
      X ^ (m + 1) ∣ (ε g * y).m.trace - X ^ m * C (∑ j : Full n, D g j * constantCoeff (y.m j.1 j.2)) := by
    intro g y
    rw [trace_mul, Fintype.sum_prod_type, map_sum, Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have e : coneStructureConst X i k i * (ε g).m i k = X ^ m * C (D g (k, i)) := by
      by_cases hik : Same i k
      · simp [ε, coneStructureConst, hik]
      · have hki : ¬ Same k i := fun h => hik (by unfold Same at *; tauto)
        rcases hD with h | h
        · simp [ε, coneStructureConst, hik, show Same i i from Iff.rfl, ← h, pow_succ', mul_assoc]
        · simp [ε, h g k i hki]
    rw [← mul_assoc, e, map_mul, mul_assoc, ← mul_sub, ← mul_sub, pow_succ]
    refine mul_dvd_mul_left _ (dvd_mul_of_dvd_right (X_dvd_iff.2 ?_) _)
    simp
  let r' := fun g => r g + ε g
  have key : ∀ w : List Γ, X ^ (m + 1) ∣ T w.prod - (w.map r').prod.m.trace -
      X ^ m * C (a * (x w.prod).m.trace + b * (x w.prod).m (Fin.last n) (Fin.last n)) := by
    intro w
    have h1 := (first_order (p' := m) (q' := m + 1) hpm hmp (by omega) le_rfl (by omega)
      (le_min (by omega) (by omega)) r ε hε w)
    have h2 : X ^ (m + 1) ∣ (∑ i : Fin w.length,
          ((w.take i).map r).prod * ε w[i] * ((w.drop (i + 1)).map r).prod).m.trace -
        X ^ m * C (∑ i : Fin w.length, ∑ j : Full n,
          D w[i] j * (x (w.drop (i + 1) ++ w.take i).prod).m j.1 j.2) := by
      rw [map_sum, Finset.mul_sum,
        show ∀ f : Fin w.length → Cone n (X : Ω⟦X⟧), (∑ i, f i).m.trace = ∑ i, (f i).m.trace from fun f =>
          map_sum (AddMonoidHom.mk' (fun z : Cone n (X : Ω⟦X⟧) => z.m.trace) fun _ _ => Matrix.trace_add _ _) f _,
        ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [trace_mul_comm, ← mul_assoc, trace_mul_comm, ← List.prod_append, ← List.map_append]
      simp only [← hprod, red_m]
      exact hpair _ _
    have h3 : X ^ (m + 1) ∣ (T w.prod - (w.map r).prod.m.trace) -
        X ^ m * C (coeff m (T w.prod - (w.map r).prod.m.trace)) := by
      rw [X_pow_dvd_iff]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · simp [X_pow_dvd_iff.1 (hdvd w) l hl, coeff_X_pow_mul', show ¬ m ≤ l by omega]
      · simp [coeff_X_pow_mul']
    rw [hexp w, map_add _ (a * _ + b * _), mul_add] at h3
    convert dvd_sub (dvd_sub h3 h1.trace) h2 using 1
    simp only [r', Cone.sub_m, Matrix.trace_sub]
    ring
  have hred' : ∀ g, Cone.map constantCoeff constantCoeff_X (r' g) = x g := fun g => by
    rw [← hred g]
    ext i k
    have : constantCoeff ((ε g).m i k) = 0 :=
      X_dvd_iff.1 (dvd_trans (dvd_pow_self _ hp.ne') (hεX g i k))
    simp [r', this]
  obtain ⟨g, δ, hδ, hk⟩ := hcyc
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
    refine trace_part hn (by omega : 0 < m) (r' g) δ hδ fun k => ?_
    have h1 := key (List.replicate k g)
    rw [List.map_replicate, List.prod_replicate, List.prod_replicate] at h1
    rw [hred' g, ← map_pow]
    convert dvd_sub (hk k) h1 using 1
    ring
  refine ⟨r', hred', fun w => ?_, fun g i k => ?_⟩
  · simpa using key w
  · simpa [r'] using hεX g i k

theorem exists_limit [Monoid Γ] (x : ConeRepresentation n Γ Ω) (hx : ∃ f, frameDet (full x) f ≠ 0) (T : Γ → Ω⟦X⟧)
    (r : Γ → Cone n (X : Ω⟦X⟧))
    (h0 : (∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g) ∧
      ∀ w : List Γ, X ^ 2 ∣ T w.prod - (w.map r).prod.m.trace)
    (hs : ∀ m, 2 ≤ m → ∀ r : Γ → Cone n (X : Ω⟦X⟧),
      ((∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g) ∧
        ∀ w : List Γ, X ^ m ∣ T w.prod - (w.map r).prod.m.trace) →
      ∃ r' : Γ → Cone n (X : Ω⟦X⟧), ((∀ g, Cone.map constantCoeff constantCoeff_X (r' g) = x g) ∧
        ∀ w : List Γ, X ^ (m + 1) ∣ T w.prod - (w.map r').prod.m.trace) ∧
        ∀ g i k, X ^ (m - 1) ∣ (r' g).m i k - (r g).m i k) :
    ∃ r : Γ →* Cone n (X : Ω⟦X⟧), (∀ g, Cone.map constantCoeff constantCoeff_X (r g) = x g) ∧
      ∀ g, T g = (r g).m.trace := by
  classical
  choose nx hnx hnd using hs
  let seq : (j : ℕ) → {s : Γ → Cone n (X : Ω⟦X⟧) //
      (∀ g, Cone.map constantCoeff constantCoeff_X (s g) = x g) ∧
        ∀ w : List Γ, X ^ (j + 2) ∣ T w.prod - (w.map s).prod.m.trace} :=
    Nat.rec ⟨r, h0⟩ fun j s => ⟨nx (j + 2) (by omega) s.1 s.2, hnx (j + 2) (by omega) s.1 s.2⟩
  have hseq : ∀ j g i k, X ^ (j + 1) ∣ ((seq (j + 1)).1 g).m i k - ((seq j).1 g).m i k := fun j =>
    hnd (j + 2) (by omega) (seq j).1 (seq j).2
  have hcauchy : ∀ j d g i k, X ^ (j + 1) ∣ ((seq (j + d)).1 g).m i k - ((seq j).1 g).m i k := by
    intro j d g i k
    induction d with
    | zero => simp
    | succ d ih =>
      have := dvd_add (dvd_trans (pow_dvd_pow X (by omega : j + 1 ≤ j + d + 1)) (hseq (j + d) g i k)) ih
      rw [sub_add_sub_cancel] at this
      exact this
  let R : Γ → Cone n (X : Ω⟦X⟧) := fun g =>
    ⟨Matrix.of fun i k => mk fun l => coeff l (((seq l).1 g).m i k)⟩
  have hR : ∀ j g, Deep (j + 1) (j + 1) (R g - (seq j).1 g) := by
    intro j g i k
    rw [ite_self, X_pow_dvd_iff]
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hl)
    have := X_pow_dvd_iff.1 (hcauchy l d g i k) l l.lt_succ_self
    rw [map_sub, sub_eq_zero] at this
    simp [R, this]
  have hT : ∀ w : List Γ, T w.prod = (w.map R).prod.m.trace := by
    intro w
    rw [← sub_eq_zero]
    ext l
    have h1 := dvd_trans (pow_dvd_pow X (by omega : l + 1 ≤ l + 2)) ((seq l).2.2 w)
    have h2 := (prod_deep le_rfl (Nat.le_succ _) (seq l).1 R (hR l) w).trace
    have h3 := X_pow_dvd_iff.1 (dvd_sub h1 h2) l l.lt_succ_self
    simpa using h3
  have hred : ∀ g, Cone.map constantCoeff constantCoeff_X (R g) = x g := fun g => by
    rw [← h0.1 g]
    ext i k
    simp [R, seq, constantCoeff_mk]
  obtain ⟨f, hf⟩ := hx
  have hnd : ∀ z : Cone n (X : Ω⟦X⟧), (∀ c, (z * R (f c)).m.trace = 0) → z = 0 := by
    intro z hz
    let M : Matrix (Full n) (Full n) Ω⟦X⟧ := Matrix.of fun c j => (R (f c)).m j.1 j.2
    let v : Full n → Ω⟦X⟧ := fun j => coneStructureConst X j.2 j.1 j.2 * z.m j.2 j.1
    have hdet : M.det ≠ 0 := by
      intro h
      apply hf
      have e : constantCoeff M.det = (M.map constantCoeff).det := RingHom.map_det _ _
      rw [h, map_zero] at e
      rw [frameDet, e]
      congr 1
      ext c j
      simp only [Matrix.of_apply, full, ← hred (f c)]
      rfl
    have hv : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet (by
      funext c
      rw [Pi.zero_apply, ← hz c, trace_mul, Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, M, v, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
    ext i k : 2
    have := congrFun hv (k, i)
    simp only [v, Pi.zero_apply, mul_eq_zero] at this
    refine this.resolve_left ?_
    unfold coneStructureConst
    split_ifs
    · exact X_ne_zero
    · exact one_ne_zero
  have h1 : R 1 = 1 := by
    refine sub_eq_zero.1 (hnd _ fun c => ?_)
    have e1 := hT [1, f c]
    have e2 := hT [f c]
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, one_mul, mul_one] at e1 e2
    rw [sub_mul, one_mul, Cone.sub_m, Matrix.trace_sub, ← e1, ← e2, sub_self]
  have hmul : ∀ g h, R (g * h) = R g * R h := fun g h => by
    refine sub_eq_zero.1 (hnd _ fun c => ?_)
    have e1 := hT [g * h, f c]
    have e2 := hT [g, h, f c]
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one] at e1 e2
    rw [sub_mul, Cone.sub_m, Matrix.trace_sub, mul_assoc (R g), ← e1, ← e2, mul_assoc, sub_self]
  refine ⟨⟨⟨R, h1⟩, hmul⟩, hred, fun g => ?_⟩
  simpa using hT [g]

end ArtinAllFieldsProofs.TraceLiftingSteps
