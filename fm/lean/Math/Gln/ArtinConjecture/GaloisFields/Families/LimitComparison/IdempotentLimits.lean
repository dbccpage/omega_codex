import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.MatrixHomotopy
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam

structure Cplt {A : Type} [CommRing A] (I : ℕ → Ideal A) : Prop where
  sep : ∀ a, (∀ j, a ∈ I j) → a = 0
  mono : ∀ j, I (j + 1) ≤ I j
  fin : ∀ j, Finite (A ⧸ I j)
  compl : ∀ s : ℕ → A, (∀ j, s (j + 1) - s j ∈ I j) → ∃ a, ∀ j, a - s j ∈ I j

structure CompleteFiniteQuotientSystem (X : Type) where
  Q : ℕ → Type
  pr : ∀ j, X → Q j
  fin : ∀ j, Finite (Q j)
  mono : ∀ j x y, pr (j + 1) x = pr (j + 1) y → pr j x = pr j y
  compl : ∀ s : ℕ → X, (∀ j, pr j (s (j + 1)) = pr j (s j)) → ∃ x, ∀ j, pr j x = pr j (s j)

def CompleteFiniteQuotientSystem.prod {X Y : Type} (P : CompleteFiniteQuotientSystem X) (Q : CompleteFiniteQuotientSystem Y) : CompleteFiniteQuotientSystem (X × Y) where
  Q j := P.Q j × Q.Q j
  pr j z := (P.pr j z.1, Q.pr j z.2)
  fin j := by have := P.fin j; have := Q.fin j; infer_instance
  mono j x y h := by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨P.mono _ _ _ h.1, Q.mono _ _ _ h.2⟩
  compl s h := by
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨x, hx⟩ := P.compl (fun j => (s j).1) fun j => (h j).1
    obtain ⟨y, hy⟩ := Q.compl (fun j => (s j).2) fun j => (h j).2
    exact ⟨(x, y), fun j => ⟨hx j, hy j⟩⟩

theorem CompleteFiniteQuotientSystem.pick {X : Type} (P : CompleteFiniteQuotientSystem X) (j : ℕ) (U : ℕ → Set X) (hne : ∀ k, (U k).Nonempty)
    (hdec : ∀ k l, k ≤ l → U l ⊆ U k) : ∃ x, ∀ k, ∃ y ∈ U k, P.pr j y = P.pr j x := by
  choose y hy using hne
  have := P.fin j
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber fun k => P.pr j (y k)
  have hi : ((fun k => P.pr j (y k)) ⁻¹' {q}).Infinite := Set.infinite_coe_iff.1 hq
  obtain ⟨k0, hk0⟩ := hi.nonempty
  refine ⟨y k0, fun k => ?_⟩
  obtain ⟨l, hl, hkl⟩ := hi.exists_gt k
  exact ⟨y l, hdec k l hkl.le (hy l), hl.trans hk0.symm⟩

theorem CompleteFiniteQuotientSystem.konig {X : Type} (P : CompleteFiniteQuotientSystem X) (S : ℕ → Set X) (hne : ∀ k, (S k).Nonempty)
    (hdec : ∀ k l, k ≤ l → S l ⊆ S k) (hinv : ∀ k x y, P.pr k x = P.pr k y → x ∈ S k → y ∈ S k) :
    ∃ x, ∀ k, x ∈ S k := by
  let T : ℕ → Set X := fun j => {x | ∀ k, ∃ y ∈ S k, P.pr j y = P.pr j x}
  have h0 : (T 0).Nonempty := P.pick 0 S hne hdec
  have hs : ∀ j x, x ∈ T j → ∃ x', x' ∈ T (j + 1) ∧ P.pr j x' = P.pr j x := by
    intro j x hx
    obtain ⟨x', hx'⟩ := P.pick (j + 1) (fun k => {y | y ∈ S k ∧ P.pr j y = P.pr j x})
      (fun k => by obtain ⟨y, hy, hy'⟩ := hx k; exact ⟨y, hy, hy'⟩) (fun k l h y hy => ⟨hdec k l h hy.1, hy.2⟩)
    refine ⟨x', fun k => ?_, ?_⟩
    · obtain ⟨y, hy, hy'⟩ := hx' k; exact ⟨y, hy.1, hy'⟩
    · obtain ⟨y, hy, hy'⟩ := hx' 0; exact (P.mono _ _ _ hy').symm.trans hy.2
  let seq : ∀ j, {x // x ∈ T j} := fun j => Nat.rec (motive := fun j => {x // x ∈ T j}) ⟨h0.some, h0.some_mem⟩
    (fun j x => ⟨(hs j x.1 x.2).choose, (hs j x.1 x.2).choose_spec.1⟩) j
  obtain ⟨x, hx⟩ := P.compl (fun j => (seq j).1) fun j => (hs j (seq j).1 (seq j).2).choose_spec.2
  refine ⟨x, fun k => ?_⟩
  obtain ⟨y, hy, hy'⟩ := (seq k).2 k
  exact hinv k y x (hy'.trans (hx k).symm) hy

variable {A : Type} [CommRing A] {I : ℕ → Ideal A}

abbrev red (I : ℕ → Ideal A) (j : ℕ) {a b : ℕ → ℕ} (F : MatrixFamily A a b) : MatrixFamily (A ⧸ I j) a b := mp (Ideal.Quotient.mk (I j)) F

abbrev tr (hc : Cplt I) (j : ℕ) : A ⧸ I (j + 1) →+* A ⧸ I j := Ideal.Quotient.factor (hc.mono j)

theorem mp_mp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) {a b : ℕ → ℕ} (F : MatrixFamily R a b) :
    mp ψ (mp φ F) = mp (ψ.comp φ) F := rfl

theorem tr_red (hc : Cplt I) (j : ℕ) {a b : ℕ → ℕ} (F : MatrixFamily A a b) : mp (tr hc j) (red I (j + 1) F) = red I j F := rfl

theorem red_surj (j : ℕ) {a b : ℕ → ℕ} (G : MatrixFamily (A ⧸ I j) a b) : ∃ F : MatrixFamily A a b, red I j F = G :=
  ⟨fun i r s => (Ideal.Quotient.mk_surjective (G i r s)).choose,
    funext fun i => Matrix.ext fun r s => (Ideal.Quotient.mk_surjective (G i r s)).choose_spec⟩

theorem red_sep (hc : Cplt I) {a b : ℕ → ℕ} {F G : MatrixFamily A a b} (h : ∀ j, red I j F = red I j G) : F = G := by
  funext i
  ext r s
  refine sub_eq_zero.1 (hc.sep _ fun j => ?_)
  exact Ideal.Quotient.eq.1 (congrFun (congrFun (congrFun (h j) i) r) s)

theorem red_mono (hc : Cplt I) {a b : ℕ → ℕ} (P : ∀ j, MatrixFamily (A ⧸ I j) a b → Prop)
    (hP : ∀ j x, P (j + 1) x → P j (mp (tr hc j) x)) (F : MatrixFamily A a b) :
    ∀ k l, k ≤ l → P l (red I l F) → P k (red I k F) := by
  intro k l hkl
  induction hkl with
  | refl => exact id
  | step _ ih => exact fun h => ih (hP _ _ h)

def reductionFamilySystem (hc : Cplt I) (a b : ℕ → ℕ) (m0 : ℕ) (hb : ∀ i, m0 < i → b i = 0) : CompleteFiniteQuotientSystem (MatrixFamily A a b) where
  Q j := ∀ i : Fin (m0 + 1), Matrix (Fin (b i.val)) (Fin (a i.val)) (A ⧸ I j)
  pr j F i := red I j F i.val
  fin j := by have := hc.fin j; infer_instance
  mono j x y h := funext fun i => by
    have := congrArg (fun M : Matrix _ _ (A ⧸ I (j + 1)) => M.map (tr hc j)) (congrFun h i)
    exact this
  compl s h := by
    have key : ∀ i r t, ∃ v, ∀ j, v - s j i r t ∈ I j := by
      intro i r t
      refine hc.compl _ fun j => ?_
      by_cases hi : i < m0 + 1
      · exact Ideal.Quotient.eq.1 (congrFun (congrFun (congrFun (h j) ⟨i, hi⟩) r) t)
      · exact (Fin.cast (hb i (by omega)) r).elim0
    choose v hv using key
    exact ⟨fun i r t => v i r t, fun j => funext fun i => Matrix.ext fun r t => Ideal.Quotient.eq.2 (hv i r t j)⟩

theorem reductionFamilySystem_eq (hc : Cplt I) {a b : ℕ → ℕ} {m0 : ℕ} (hb : ∀ i, m0 < i → b i = 0) {j : ℕ} {x y : MatrixFamily A a b}
    (h : (reductionFamilySystem hc a b m0 hb).pr j x = (reductionFamilySystem hc a b m0 hb).pr j y) : red I j x = red I j y := by
  funext i
  by_cases hi : i < m0 + 1
  · exact congrFun h ⟨i, hi⟩
  · ext r
    exact (Fin.cast (hb i (by omega)) r).elim0

theorem matrixFamiliesHomotopic_of_forall_quotient (hc : Cplt I) {a b : ℕ → ℕ} {m0 : ℕ} (hb : ∀ i, m0 < i → b i = 0) {da : DifferentialFamily A a} {db : DifferentialFamily A b}
    {F G : MatrixFamily A a b}
    (h : ∀ j, MatrixFamiliesHomotopic (dp (Ideal.Quotient.mk (I j)) da) (dp (Ideal.Quotient.mk (I j)) db) (red I j F) (red I j G)) :
    MatrixFamiliesHomotopic da db F G := by
  let P : ∀ j, MatrixFamily (A ⧸ I j) (fun i => a (i + 1)) b → Prop := fun j k =>
    red I j F 0 - red I j G 0 = k 0 * dp (Ideal.Quotient.mk (I j)) da 0 ∧ ∀ i, red I j F (i + 1) - red I j G (i + 1) =
      dp (Ideal.Quotient.mk (I j)) db i * k i + k (i + 1) * dp (Ideal.Quotient.mk (I j)) da (i + 1)
  have hP : ∀ j k, P (j + 1) k → P j (mp (tr hc j) k) := by
    intro j k hk
    refine ⟨?_, fun i => ?_⟩
    · have := congrArg (fun M : Matrix _ _ (A ⧸ I (j + 1)) => M.map (tr hc j)) hk.1
      simp only [Matrix.map_sub _ (map_sub (tr hc j)), Matrix.map_mul] at this
      exact this
    · have := congrArg (fun M : Matrix _ _ (A ⧸ I (j + 1)) => M.map (tr hc j)) (hk.2 i)
      simp only [Matrix.map_sub _ (map_sub (tr hc j)), Matrix.map_add _ (map_add (tr hc j)), Matrix.map_mul] at this
      exact this
  obtain ⟨k, hk⟩ := (reductionFamilySystem hc (fun i => a (i + 1)) b m0 hb).konig (fun j => {k | P j (red I j k)})
    (fun j => by
      obtain ⟨k, k0, kk⟩ := h j
      obtain ⟨k', rfl⟩ := red_surj (I := I) j k
      exact ⟨k', k0, kk⟩)
    (fun j l hjl k hk => red_mono hc P hP k j l hjl hk)
    (fun j x y hxy hx => by
      show P j (red I j y)
      rw [← reductionFamilySystem_eq hc hb hxy]; exact hx)
  refine ⟨k, ?_, fun i => ?_⟩
  · ext r s
    refine sub_eq_zero.1 (hc.sep _ fun j => Ideal.Quotient.eq.1 ?_)
    have := congrFun (congrFun (hk j).1 r) s
    simp only [mp, dp, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub (Ideal.Quotient.mk (I j)))] at this
    exact this
  · ext r s
    refine sub_eq_zero.1 (hc.sep _ fun j => Ideal.Quotient.eq.1 ?_)
    have := congrFun (congrFun ((hk j).2 i) r) s
    simp only [mp, dp, ← Matrix.map_mul, ← Matrix.map_add _ (map_add (Ideal.Quotient.mk (I j))),
      ← Matrix.map_sub _ (map_sub (Ideal.Quotient.mk (I j)))] at this
    exact this

theorem pow_idem {M : Type} [Monoid M] [Finite M] (x : M) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    x ^ k.factorial * x ^ k.factorial = x ^ k.factorial ∧
    x ^ (k.factorial - 1) * x ^ k.factorial = x ^ (K.factorial - 1) * x ^ K.factorial ∧
    x ^ k.factorial = x ^ K.factorial := by
  obtain ⟨u, w, huw, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => x ^ n
  wlog hlt : u < w generalizing u w
  · exact this w u huw.symm he.symm (by omega)
  have per : ∀ q n, u ≤ n → x ^ (n + (w - u) * q) = x ^ n := by
    intro q
    induction q with
    | zero => intro n _; simp
    | succ q ih =>
      intro n hn
      rw [show n + (w - u) * (q + 1) = (n - u) + w + (w - u) * q from by rw [Nat.mul_succ]; omega,
        ih _ (by omega), pow_add, ← he, ← pow_add, Nat.sub_add_cancel hn]
  have idem : ∀ k, w ≤ k → ∀ t, 0 < t → (x ^ k.factorial) ^ t = x ^ k.factorial := by
    intro k hk t ht
    obtain ⟨q, hq⟩ : (w - u) ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [← pow_mul, show k.factorial * (t + 1) = k.factorial + (w - u) * (q * t) from by
      rw [← Nat.mul_assoc, ← hq, Nat.mul_succ, Nat.add_comm]]
    exact per _ _ ((show u ≤ k by omega).trans (Nat.self_le_factorial k))
  refine ⟨w, fun k hk => ⟨by rw [← pow_two]; exact idem k hk 2 (by omega), ?_, ?_⟩⟩
  all_goals obtain ⟨q, hq⟩ : w.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hk
  all_goals have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => (Nat.factorial_pos k).ne' (by rw [hq, h, Nat.mul_zero])
  · have e : x ^ k.factorial = x ^ w.factorial := by rw [hq, pow_mul]; exact idem w le_rfl q hq0
    obtain ⟨q', rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
    rw [e, show k.factorial - 1 = (w.factorial - 1) + w.factorial * q' from by
      have := Nat.factorial_pos w; rw [hq, Nat.mul_succ]; omega, pow_add, pow_mul, mul_assoc, ← pow_succ, idem w le_rfl _ (by omega)]
  · rw [hq, pow_mul]; exact idem w le_rfl q hq0

theorem finite_endomorphism_family {R : Type} [CommRing R] [Finite R] {a : ℕ → ℕ} {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0) : Finite (EndomorphismFamily R a) :=
  Finite.of_injective (fun (x : EndomorphismFamily R a) (i : Fin (m0 + 1)) => x i.val) fun x y h => funext fun i => by
    by_cases hi : i < m0 + 1
    · exact congrFun h ⟨i, hi⟩
    · ext r; exact (Fin.cast (hb i (by omega)) r).elim0

theorem proj (hc : Cplt I) {a : ℕ → ℕ} {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0) {d : DifferentialFamily A a} {x : EndomorphismFamily A a}
    (hx : IsCM d d x) : ∃ e v : EndomorphismFamily A a, IsCM d d e ∧ IsCM d d v ∧ e * e = e ∧ x * e = e * x ∧ v * x = e ∧ e * v = v ∧
      ∀ j, ∃ N, red I j e = red I j x ^ (N + 1) := by
  have hK : ∀ j, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → red I j x ^ k.factorial * red I j x ^ k.factorial = red I j x ^ k.factorial ∧
      red I j x ^ (k.factorial - 1) * red I j x ^ k.factorial = red I j x ^ (K.factorial - 1) * red I j x ^ K.factorial ∧
      red I j x ^ k.factorial = red I j x ^ K.factorial := fun j => by
    have := hc.fin j
    have := finite_endomorphism_family (R := A ⧸ I j) hb
    exact pow_idem _
  choose K hK using hK
  let L : ℕ → ℕ := fun j => ∑ l ∈ Finset.range (j + 1), K l
  have hL : ∀ j, K j ≤ L j ∧ K j ≤ L (j + 1) := fun j =>
    ⟨Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp), Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)⟩
  let es : ℕ → EndomorphismFamily A a := fun j => x ^ (L j).factorial
  let vs : ℕ → EndomorphismFamily A a := fun j => x ^ ((L j).factorial - 1) * x ^ (L j).factorial
  obtain ⟨e, he⟩ := (reductionFamilySystem hc a a m0 hb).compl es fun j => funext fun i => by
    show red I j (es (j + 1)) i.val = red I j (es j) i.val
    rw [show red I j (es (j + 1)) = red I j (es j) by
      simp only [es, red, mp_pow]; rw [(hK j _ (hL j).2).2.2, (hK j _ (hL j).1).2.2]]
  obtain ⟨v, hv⟩ := (reductionFamilySystem hc a a m0 hb).compl vs fun j => funext fun i => by
    show red I j (vs (j + 1)) i.val = red I j (vs j) i.val
    rw [show red I j (vs (j + 1)) = red I j (vs j) by
      simp only [vs, red, mp_mul, mp_pow]; rw [(hK j _ (hL j).2).2.1, (hK j _ (hL j).1).2.1]]
  have re : ∀ j, red I j e = red I j x ^ (L j).factorial := fun j => (reductionFamilySystem_eq hc hb (he j)).trans (mp_pow _ _ _)
  have rv : ∀ j, red I j v = red I j x ^ ((L j).factorial - 1) * red I j x ^ (L j).factorial := fun j =>
    (reductionFamilySystem_eq hc hb (hv j)).trans (by simp only [vs, red, mp_mul, mp_pow])
  have cm : ∀ w : EndomorphismFamily A a, (∀ j, ∃ n, red I j w = red I j (x ^ n)) → IsCM d d w := by
    intro w hw i
    ext r s
    refine sub_eq_zero.1 (hc.sep _ fun j => Ideal.Quotient.eq.1 ?_)
    obtain ⟨n, hn⟩ := hw j
    have h1 := congrArg (fun M : Matrix _ _ A => M.map (Ideal.Quotient.mk (I j))) (cm_pow hx n i)
    simp only [Matrix.map_mul] at h1
    have g1 : (w i).map (Ideal.Quotient.mk (I j)) = ((x ^ n) i).map (Ideal.Quotient.mk (I j)) := congrFun hn i
    have g2 : (w (i + 1)).map (Ideal.Quotient.mk (I j)) = ((x ^ n) (i + 1)).map (Ideal.Quotient.mk (I j)) :=
      congrFun hn (i + 1)
    rw [← g1, ← g2, ← Matrix.map_mul, ← Matrix.map_mul] at h1
    exact congrFun (congrFun h1 r) s
  have hcx : ∀ (j m n : ℕ), red I j x ^ m * red I j x ^ n = red I j x ^ n * red I j x ^ m := fun j m n => by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  refine ⟨e, v, cm e fun j => ⟨_, (re j).trans (mp_pow _ _ _).symm⟩,
    cm v fun j => ⟨(L j).factorial - 1 + (L j).factorial, (rv j).trans (by rw [← pow_add]; exact (mp_pow _ _ _).symm)⟩,
    red_sep hc fun j => ?_, red_sep hc fun j => ?_, red_sep hc fun j => ?_, red_sep hc fun j => ?_,
    fun j => ⟨(L j).factorial - 1, by rw [re, Nat.sub_add_cancel (Nat.factorial_pos _)]⟩⟩
  all_goals simp only [show ∀ y z : EndomorphismFamily A a, red I j (y * z) = red I j y * red I j z from fun y z => mp_mul _ y z]
  · rw [re j]; exact (hK j _ (hL j).1).1
  · rw [re j]; exact ((Commute.refl _).pow_right _).eq
  · rw [rv j, re j, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.factorial_pos _)]
    exact (hK j _ (hL j).1).1
  · rw [rv j, re j, ← mul_assoc, hcx, mul_assoc, (hK j _ (hL j).1).1]
end ArtinGaloisProofs.LimitComplexComparison
