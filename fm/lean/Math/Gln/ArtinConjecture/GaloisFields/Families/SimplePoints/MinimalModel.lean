import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.f6_62m
open ArtinGalois.Fam

variable {R R' : Type} [CommRing R] [CommRing R']

def IsMatrixHomotopyEquiv {rk rD : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
    (f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) R) (f' : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) R) : Prop :=
  (∀ i, dD (i + 1) * dD i = 0) ∧ (∀ i, d i * f i = f (i + 1) * dD i) ∧
    (∀ i, dD i * f' i = f' (i + 1) * d i) ∧ ChainHomotopic dD (fun i => f' i * f i) 1 ∧ ChainHomotopic d (fun i => f i * f' i) 1

variable {rk rD rE : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
  {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R} {dE : ∀ i, Matrix (Fin (rE (i + 1))) (Fin (rE i)) R}

theorem chainHomotopic_refl (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : ChainHomotopic d t t :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem chainHomotopic_map₃ (φ : R →+* R') {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') :
    ChainHomotopic (fun i => (d i).map φ) (fun i => (t i).map φ) (fun i => (t' i).map φ) := by
  obtain ⟨k, h0, hS⟩ := h
  refine ⟨fun i => (k i).map φ, ?_, fun i => ?_⟩
  · rw [← Matrix.map_mul, ← h0, Matrix.map_sub _ (map_sub φ)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), ← hS i, Matrix.map_sub _ (map_sub φ)]

theorem isMatrixHomotopyEquiv_map (φ : R →+* R') {f f'} (h : IsMatrixHomotopyEquiv d dD f f') :
    IsMatrixHomotopyEquiv (fun i => (d i).map φ) (fun i => (dD i).map φ) (fun i => (f i).map φ) (fun i => (f' i).map φ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h1 i, Matrix.map_zero _ (map_zero φ)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h2 i]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h3 i]
  · convert chainHomotopic_map₃ φ h4 using 1 <;> funext i <;> simp [Matrix.map_mul, Matrix.map_one]
  · convert chainHomotopic_map₃ φ h5 using 1 <;> funext i <;> simp [Matrix.map_mul, Matrix.map_one]

theorem isMatrixHomotopyEquiv_refl (hd : ∀ i, d (i + 1) * d i = 0) : IsMatrixHomotopyEquiv d d 1 1 := by
  refine ⟨hd, fun i => by simp, fun i => by simp, ?_, ?_⟩ <;>
  · convert chainHomotopic_refl (d := d) 1 using 1
    funext i
    simp

theorem chainHomotopic_conj_one {f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) R} {f' : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) R}
    {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (c : ∀ i, d i * f i = f (i + 1) * dD i)
    (c' : ∀ i, dD i * f' i = f' (i + 1) * d i) (ht : ChainHomotopic d t 1) (hf : ChainHomotopic dD (fun i => f' i * f i) 1) :
    ChainHomotopic dD (fun i => f' i * t i * f i) 1 := by
  obtain ⟨k, k0, kS⟩ := ht
  obtain ⟨l, l0, lS⟩ := hf
  refine ⟨fun i => f' i * k i * f (i + 1) + l i, ?_, fun i => ?_⟩
  · have e : f' 0 * t 0 * f 0 - 1 = f' 0 * (t 0 - 1) * f 0 + (f' 0 * f 0 - 1) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    simp only [Pi.one_apply] at k0 l0 ⊢
    rw [e, k0, l0, Matrix.add_mul]
    congr 1
    simp only [Matrix.mul_assoc, c 0]
  · have e : f' (i + 1) * t (i + 1) * f (i + 1) - 1 =
        f' (i + 1) * (t (i + 1) - 1) * f (i + 1) + (f' (i + 1) * f (i + 1) - 1) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    have kS' := kS i
    have lS' := lS i
    simp only [Pi.one_apply] at kS' lS' ⊢
    rw [e, kS', lS', Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.mul_assoc, c (i + 1)]
    simp only [← Matrix.mul_assoc, c' i]
    abel

theorem isMatrixHomotopyEquiv_trans {f f'} {g g'} (h : IsMatrixHomotopyEquiv d dD f f') (k : IsMatrixHomotopyEquiv dD dE g g') :
    IsMatrixHomotopyEquiv d dE (fun i => f i * g i) (fun i => g' i * f' i) := by
  obtain ⟨_, c, c', a, b⟩ := h
  obtain ⟨z, e, e', u, v⟩ := k
  refine ⟨z, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, c i, Matrix.mul_assoc, e i, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, e' i, Matrix.mul_assoc, c' i, Matrix.mul_assoc]
  · convert chainHomotopic_conj_one e e' a u using 1
    funext i
    simp only [Matrix.mul_assoc]
  · convert chainHomotopic_conj_one c' c v b using 1
    funext i
    simp only [Matrix.mul_assoc]

theorem split_col {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (b : Fin n) (h0 : ∀ x, P x b = 0)
    (h1 : ∀ x y, x ≠ b → P x y = (1 : Matrix (Fin n) (Fin n) R) x y) :
    ∃ (r : ℕ) (f : Matrix (Fin n) (Fin r) R) (f' : Matrix (Fin r) (Fin n) R),
      f * f' = P ∧ f' * f = 1 ∧ r < n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := b.isLt; omega⟩
  refine ⟨k, P.submatrix id b.succAbove, (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).submatrix b.succAbove id,
    ?_, ?_, by omega⟩
  · ext x y
    have h := Fin.sum_univ_succAbove (fun z => P x z * (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) z y) b
    rw [← Matrix.mul_apply, Matrix.mul_one, h0, zero_mul, zero_add] at h
    rw [h, Matrix.mul_apply]
    rfl
  · ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [h1 _ _ (Fin.succAbove_ne b x)]
    simp [Matrix.one_apply]

theorem split_row {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (a : Fin n) (h0 : ∀ y, P a y = 0)
    (h1 : ∀ x y, y ≠ a → P x y = (1 : Matrix (Fin n) (Fin n) R) x y) :
    ∃ (r : ℕ) (f : Matrix (Fin n) (Fin r) R) (f' : Matrix (Fin r) (Fin n) R),
      f * f' = P ∧ f' * f = 1 ∧ r < n := by
  obtain ⟨r, f, f', e, e', hr⟩ := split_col Pᵀ a h0 fun x y hx => by
    rw [Matrix.transpose_apply, h1 y x hx, ← Matrix.transpose_apply (1 : Matrix (Fin n) (Fin n) R), Matrix.transpose_one]
  refine ⟨r, f'ᵀ, fᵀ, ?_, ?_, hr⟩
  · rw [← Matrix.transpose_mul, e, Matrix.transpose_transpose]
  · rw [← Matrix.transpose_mul, e', Matrix.transpose_one]

theorem cancel (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (hd : ∀ i, d (i + 1) * d i = 0)
    (j : ℕ) (a : Fin (rk (j + 1))) (b : Fin (rk j)) (u : R) (hu : d j a b * u = 1) :
    ∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
      (f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) R) (f' : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) R),
      IsMatrixHomotopyEquiv d dD f f' ∧ (∀ i, rD i ≤ rk i) ∧ rD j < rk j := by
  let h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R := fun i =>
    Matrix.of fun x y => if i = j ∧ x.val = b.val ∧ y.val = a.val then u else 0
  have hne : ∀ i, i ≠ j → h i = 0 := fun i hi => by ext x y; simp [h, hi]
  have hj : ∀ x y, h j x y = if x = b ∧ y = a then u else 0 := fun x y => by simp [h, Fin.val_inj]
  have hdj : ∀ x y, (h j * d j) x y = if x = b then u * d j a y else 0 := fun x y => by
    rw [Matrix.mul_apply]
    by_cases hx : x = b <;> simp [hj, hx]
  have djh : ∀ x y, (d j * h j) x y = if y = a then d j x b * u else 0 := fun x y => by
    rw [Matrix.mul_apply]
    by_cases hy : y = a <;> simp [hj, hy]
  let P : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R := fun i => match i with
    | 0 => 1 - h 0 * d 0
    | i + 1 => 1 - (d i * h i + h (i + 1) * d (i + 1))
  have Pj : P j = 1 - h j * d j := by
    cases j with
    | zero => rfl
    | succ k =>
      show 1 - (d k * h k + h (k + 1) * d (k + 1)) = _
      rw [hne k (by omega), Matrix.mul_zero, zero_add]
  have Pj1 : P (j + 1) = 1 - d j * h j := by
    show 1 - (d j * h j + h (j + 1) * d (j + 1)) = _
    rw [hne (j + 1) (by omega), Matrix.zero_mul, add_zero]
  have Po : ∀ i, i ≠ j → i ≠ j + 1 → P i = 1 := by
    intro i h1 h2
    cases i with
    | zero =>
      show 1 - h 0 * d 0 = 1
      rw [hne 0 h1, Matrix.zero_mul, sub_zero]
    | succ k =>
      show 1 - (d k * h k + h (k + 1) * d (k + 1)) = 1
      rw [hne (k + 1) h1, hne k (by omega)]
      simp
  have key : ∀ i, ∃ (r : ℕ) (f : Matrix (Fin (rk i)) (Fin r) R) (f' : Matrix (Fin r) (Fin (rk i)) R),
      f * f' = P i ∧ f' * f = 1 ∧ r ≤ rk i ∧ (i = j → r < rk i) := by
    intro i
    by_cases h1 : i = j
    · subst h1
      obtain ⟨r, f, f', e, e', hr⟩ := split_col (P i) b
        (fun x => by
          rw [Pj, Matrix.sub_apply, hdj]
          by_cases hx : x = b <;> simp [hx, mul_comm u, hu, Matrix.one_apply])
        (fun x y hx => by rw [Pj, Matrix.sub_apply, hdj, if_neg hx, sub_zero])
      exact ⟨r, f, f', e, e', hr.le, fun _ => hr⟩
    by_cases h2 : i = j + 1
    · subst h2
      obtain ⟨r, f, f', e, e', hr⟩ := split_row (P (j + 1)) a
        (fun y => by
          rw [Pj1, Matrix.sub_apply, djh]
          by_cases hy : y = a
          · simp [hy, hu, Matrix.one_apply]
          · simp [hy, Ne.symm hy])
        (fun x y hy => by rw [Pj1, Matrix.sub_apply, djh, if_neg hy, sub_zero])
      exact ⟨r, f, f', e, e', hr.le, fun e => absurd e h1⟩
    exact ⟨rk i, 1, 1, by rw [Po i h1 h2, Matrix.one_mul], Matrix.one_mul _, le_rfl, fun e => absurd e h1⟩
  choose r f f' eP e1 hle hlt using key
  have d0 : ∀ i, d i * P i = d i - d i * h i * d i := by
    intro i
    cases i with
    | zero =>
      show d 0 * (1 - h 0 * d 0) = _
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    | succ k =>
      show d (k + 1) * (1 - (d k * h k + h (k + 1) * d (k + 1))) = _
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc, hd k, Matrix.zero_mul,
        zero_add, Matrix.mul_assoc]
  have comm : ∀ i, d i * P i = P (i + 1) * d i := by
    intro i
    rw [d0 i]
    show _ = (1 - (d i * h i + h (i + 1) * d (i + 1))) * d i
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc (h (i + 1)), hd i, Matrix.mul_zero,
      add_zero]
  have Pf : ∀ i, P i * f i = f i := fun i => by rw [← eP i, Matrix.mul_assoc, e1 i, Matrix.mul_one]
  have fP : ∀ i, f' i * P i = f' i := fun i => by rw [← eP i, ← Matrix.mul_assoc, e1 i, Matrix.one_mul]
  have cf : ∀ i, d i * f i = f (i + 1) * (f' (i + 1) * d i * f i) := fun i => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eP (i + 1), ← comm i, Matrix.mul_assoc, Pf i]
  have cf' : ∀ i, (f' (i + 1) * d i * f i) * f' i = f' (i + 1) * d i := fun i => by
    rw [Matrix.mul_assoc, eP i, Matrix.mul_assoc, comm i, ← Matrix.mul_assoc, fP]
  refine ⟨r, fun i => f' (i + 1) * d i * f i, f, f', ⟨fun i => ?_, cf, cf', ?_, ?_⟩, hle, hlt j rfl⟩
  · show f' (i + 1 + 1) * d (i + 1) * f (i + 1) * (f' (i + 1) * d i * f i) = 0
    rw [Matrix.mul_assoc, ← cf i, Matrix.mul_assoc, ← Matrix.mul_assoc (d (i + 1)), hd i, Matrix.zero_mul,
      Matrix.mul_zero]
  · convert chainHomotopic_refl (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) using 1
    funext i
    rw [e1 i]
    rfl
  · refine ⟨fun i => -h i, ?_, fun i => ?_⟩
    · show f 0 * f' 0 - 1 = -h 0 * d 0
      rw [eP 0]
      show 1 - h 0 * d 0 - 1 = _
      rw [Matrix.neg_mul]
      abel
    · show f (i + 1) * f' (i + 1) - 1 = d i * -h i + -h (i + 1) * d (i + 1)
      rw [eP (i + 1)]
      show 1 - (d i * h i + h (i + 1) * d (i + 1)) - 1 = _
      rw [Matrix.mul_neg, Matrix.neg_mul]
      abel

theorem main (N : ℕ) : ∀ (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (rk : ℕ → ℕ)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A), (∀ i, d (i + 1) * d i = 0) →
    ∀ m, (∀ i, m < i → rk i = 0) → ∑ i ∈ Finset.range (m + 1), rk i ≤ N →
    ∃ g : A, g ∉ 𝔯 ∧ ∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) (Localization.Away g))
      (f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) (Localization.Away g))
      (f' : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) (Localization.Away g)),
      IsMatrixHomotopyEquiv (fun i => (d i).map (algebraMap A (Localization.Away g))) dD f f' ∧
      ∀ i a b, dD i a b ∈ 𝔯.map (algebraMap A (Localization.Away g)) := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro A _ 𝔯 hp rk d hd m hm hN
  by_cases hall : ∀ i a b, d i a b ∈ 𝔯
  · refine ⟨1, fun h => hp.ne_top (𝔯.eq_top_iff_one.2 h), rk,
      fun i => (d i).map (algebraMap A (Localization.Away (1 : A))), 1, 1, ?_, fun i a b => ?_⟩
    · exact isMatrixHomotopyEquiv_refl fun i => by rw [← Matrix.map_mul, hd i, Matrix.map_zero _ (map_zero _)]
    · exact Ideal.mem_map_of_mem _ (hall i a b)
  push Not at hall
  obtain ⟨j, a, b, hab⟩ := hall
  have hdis : Disjoint (Submonoid.powers (d j a b) : Set A) (𝔯 : Set A) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hab (hp.mem_of_pow_mem n hx)
  let B := Localization.Away (d j a b)
  let J : Ideal B := 𝔯.map (algebraMap A B)
  have hJ : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (d j a b)) B 𝔯 hp hdis
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (d j a b) : IsUnit (algebraMap A B (d j a b))).exists_right_inv
  obtain ⟨r1, d1, f1, f1', he1, hle, hlt⟩ := cancel (fun i => (d i).map (algebraMap A B))
    (fun i => by rw [← Matrix.map_mul, hd i, Matrix.map_zero _ (map_zero _)]) j a b u hu
  have hjm : j ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    by_contra hc
    have := hm j (by omega)
    have := b.isLt
    omega
  obtain ⟨g2, hg2, r2, d2, f2, f2', he2, hr2⟩ := IH (∑ i ∈ Finset.range (m + 1), r1 i)
    (lt_of_lt_of_le (Finset.sum_lt_sum (fun i _ => hle i) ⟨j, hjm, hlt⟩) hN) B J r1 d1 he1.1 m
    (fun i hi => by have := hle i; have := hm i hi; omega) le_rfl
  obtain ⟨⟨a2, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (d j a b)) g2
  have ha2 : a2 ∉ 𝔯 := fun h => by
    have h2 : g2 * algebraMap A B s ∈ J := by rw [hs]; exact Ideal.mem_map_of_mem _ h
    rcases hJ.mem_or_mem h2 with h3 | h3
    · exact hg2 h3
    · exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 (IsLocalization.map_units B s))
  refine ⟨d j a b * a2, fun h => (hp.mem_or_mem h).elim hab ha2, r2, ?_⟩
  let G := Localization.Away (d j a b * a2)
  have hG : IsUnit (algebraMap A G (d j a b * a2)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hG
  let φ1 : B →+* G := IsLocalization.Away.lift (d j a b) hG.1
  have hφ1 : ∀ x, φ1 (algebraMap A B x) = algebraMap A G x := fun x => IsLocalization.Away.lift_eq _ hG.1 x
  have hu2 : IsUnit (φ1 g2) := by
    have h := congrArg φ1 hs
    rw [map_mul, hφ1, hφ1] at h
    exact isUnit_of_mul_isUnit_left (h.symm ▸ hG.2)
  let φ : Localization.Away g2 →+* G := IsLocalization.Away.lift g2 hu2
  have hφ : ∀ x, φ (algebraMap B (Localization.Away g2) x) = φ1 x := fun x => IsLocalization.Away.lift_eq _ hu2 x
  have hc : φ.comp (algebraMap B (Localization.Away g2)) = φ1 := RingHom.ext hφ
  have hc1 : φ1.comp (algebraMap A B) = algebraMap A G := RingHom.ext hφ1
  have t1 := isMatrixHomotopyEquiv_map φ1 he1
  have t2 := isMatrixHomotopyEquiv_map φ he2
  simp only [Matrix.map_map, ← RingHom.coe_comp, hc, hc1] at t1 t2
  refine ⟨_, _, _, isMatrixHomotopyEquiv_trans t1 t2, fun i x y => ?_⟩
  have := Ideal.mem_map_of_mem φ (hr2 i x y)
  rw [Ideal.map_map, hc, Ideal.map_map, hc1] at this
  exact this

end ArtinGaloisProofs.f6_62m

namespace ArtinGalois.Fam

theorem localMinimalModelOfComplex_holds : ArtinGalois.Fam.LocalMinimalModelOfComplex := by
  unfold ArtinGalois.Fam.LocalMinimalModelOfComplex
  intro A _ 𝔯 _ rk d hd hm
  obtain ⟨m, hm⟩ := hm
  obtain ⟨g, hg, rD, dD, f, f', ⟨h1, h2, h3, h4, h5⟩, h6⟩ :=
    ArtinGaloisProofs.f6_62m.main _ A 𝔯 rk d hd m hm le_rfl
  exact ⟨g, hg, rD, dD, f, f', h1, h6, h2, h3, h4, h5⟩

end ArtinGalois.Fam
