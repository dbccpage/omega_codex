import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
set_option autoImplicit false
open Polynomial Matrix
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusPeriodSolution
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem frob_inj (k : ℕ) {x y : Fl p} (h : x ^ p ^ k = y ^ p ^ k) : x = y :=
  iterateFrobenius_inj (Fl p) p k (by simpa [iterateFrobenius_def] using h)

theorem cyc (L : ℕ) (hL : 0 < L) (c : ℕ → Fl p) (hc : ∀ k, c k ≠ 0) :
    ∃ s : ℕ → Fl p, (∀ k, s k ≠ 0) ∧ s L = s 0 ∧ ∀ k < L, s k ^ p = c k * s (k + 1) := by
  set fr := frobeniusEquiv (Fl p) p
  let K : ℕ → Fl p := fun k => Nat.rec 1 (fun k Kk => fr.symm (Kk * c (L - 1 - k))) k
  have K0 : ∀ k, K k ≠ 0 := fun k => by
    induction k with
    | zero => exact one_ne_zero
    | succ k ih => exact (map_ne_zero_iff fr.symm fr.symm.injective).2 (mul_ne_zero ih (hc _))
  have hq : p ^ L - 1 ≠ 0 := by
    have := Nat.one_lt_pow hL.ne' (Fact.out : p.Prime).one_lt; omega
  obtain ⟨t, ht⟩ := (fl1 (p := p)).root (X ^ (p ^ L - 1) - C (K L))
    (monic_X_pow_sub_C _ hq) (by rw [natDegree_X_pow_sub_C]; omega)
  have ht' : t ^ (p ^ L - 1) = K L := by simpa [sub_eq_zero] using ht
  have t0 : t ≠ 0 := fun h => K0 L (by rw [← ht', h, zero_pow hq])
  let u : ℕ → Fl p := fun k => Nat.rec (t ^ p ^ L) (fun k uk => fr.symm (uk * c (L - 1 - k))) k
  have uform : ∀ k, u k = fr.symm^[k] (t ^ p ^ L) * K k := fun k => by
    induction k with
    | zero => simp [u, K]
    | succ k ih =>
      show fr.symm (u k * _) = _ * fr.symm (K k * _)
      rw [ih, Function.iterate_succ_apply', ← map_mul, mul_assoc]
  have iter : ∀ k, fr.symm^[k] (t ^ p ^ k) = t := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius, ih]
  have uL : u L = u 0 := by
    rw [uform, iter, ← ht', ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    rfl
  have hu0 : ∀ k, u k ≠ 0 := fun k => by
    induction k with
    | zero => exact pow_ne_zero _ t0
    | succ k ih => exact (map_ne_zero_iff fr.symm fr.symm.injective).2 (mul_ne_zero ih (hc _))
  have upow : ∀ k, u (k + 1) ^ p = u k * c (L - 1 - k) := fun k => by
    show (fr.symm (u k * _)) ^ p = _
    rw [← frobenius_def]; exact frobenius_apply_frobeniusEquiv_symm _ _ _
  refine ⟨fun k => u (L - k), fun k => hu0 _, by simp [uL], fun k hk => ?_⟩
  simp only
  rw [show L - k = L - (k + 1) + 1 by omega, upow, show L - 1 - (L - (k + 1)) = k by omega, mul_comm]

theorem card_roots_monic_tilt : ∀ (d : ℕ) (f : (Fl p)[X]), f.Monic → f.natDegree = d → Multiset.card f.roots = d := by
  intro d
  induction d with
  | zero =>
    intro f hf hd
    rw [eq_one_of_monic_natDegree_zero hf hd]
    simp
  | succ d ih =>
    intro f hf hd
    obtain ⟨r, hr⟩ := (fl1 (p := p)).root f hf (by omega)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hr
    have hg : g.Monic := (monic_X_sub_C r).of_mul_monic_left hf
    rw [(monic_X_sub_C r).natDegree_mul hg, natDegree_X_sub_C] at hd
    rw [roots_mul hf.ne_zero, roots_X_sub_C, Multiset.card_add, Multiset.card_singleton, ih g hg (by omega)]
    omega

theorem exists_gen (N : ℕ) (hN : 0 < N) :
    ∃ α : Fl p, α ^ (p ^ 2) ^ N = α ∧ ∀ k, 0 < k → k < N → α ^ (p ^ 2) ^ k ≠ α := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 2 ≤ p ^ 2 := hp.two_le.trans (Nat.le_self_pow (by norm_num) p)
  set q := p ^ 2 with hqd
  let f : ℕ → (Fl p)[X] := fun k => X ^ q ^ k - X
  have hdeg : ∀ k, 0 < k → (f k).Monic ∧ (f k).natDegree = q ^ k := fun k hk => by
    have h1 : 1 < q ^ k := Nat.one_lt_pow hk.ne' (by omega)
    refine ⟨monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X]; exact_mod_cast h1
    · show (X ^ q ^ k - X : (Fl p)[X]).natDegree = _
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
      rw [natDegree_X]; exact h1
  have hnd : (f N).roots.Nodup := by
    refine nodup_roots ?_
    rw [separable_def]
    have : derivative (f N) = -1 := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_X]
      rw [hqd, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), map_zero, zero_mul, zero_sub]
    rw [this]
    exact isCoprime_one_right.neg_right
  let S := (f N).roots.toFinset
  let T := (Finset.Ico 1 N).biUnion fun k => (f k).roots.toFinset
  have hS : S.card = q ^ N := by
    rw [Multiset.toFinset_card_of_nodup hnd, card_roots_monic_tilt _ _ (hdeg N hN).1 (hdeg N hN).2]
  have hT : T.card < q ^ N := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun k => q ^ k)
      fun k hk => ?_)) (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (f := fun k => q ^ k)
      (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)) (Nat.geomSum_lt hq fun k hk => Finset.mem_range.1 hk))
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (hdeg k (Finset.mem_Ico.1 hk).1).2.le)
  obtain ⟨α, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS ▸ hT : T.card < S.card)
  refine ⟨α, ?_, fun k hk hkN e => h2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨hk, hkN⟩, ?_⟩)⟩
  · have := (Polynomial.mem_roots (hdeg N hN).1.ne_zero).1 (Multiset.mem_toFinset.1 h1)
    simpa [f, sub_eq_zero] using this
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hdeg k hk).1.ne_zero).2 (by simp [f, e]))

abbrev cm {T : Type} [CommRing T] {N : ℕ} (a : Fin N → T) : Matrix (Fin N) (Fin N) T :=
  Matrix.of fun i j => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0

theorem mul_cm {T : Type} [CommRing T] {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) T) (ζ : T)
    (i j : Fin (n + 1)) :
    (G * cm (fun j : Fin (n + 1) => if j.val = n then ζ else 0)) i j =
      if h : j.val < n then G i ⟨j.val + 1, by omega⟩ else G i 0 * ζ := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (n + 1))]
    · simp [cm]
    · intro b _ hb
      have : b.val ≠ j.val + 1 := fun e => hb (Fin.ext e)
      simp [cm, this, h.ne]
    · simp
  · have hj : j.val = n := by omega
    rw [Finset.sum_eq_single 0]
    · simp [cm, hj]
    · intro b _ hb
      have : b.val ≠ 0 := fun e => hb (Fin.ext e)
      have h2 : b.val ≠ j.val + 1 := by omega
      simp [cm, h2, hb]
    · simp

theorem exists_solution_mod_uniformizer (n : ℕ) (l₀ l₁ : Fin (n + 1) → ℕ) (π ζ : Fl p) (hπ : π ≠ 0) (hζ : ζ ≠ 0) :
    ∃ G₀ G₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fl p), G₀.det ≠ 0 ∧ G₁.det ≠ 0 ∧
      G₀.map (· ^ p) = G₁ * diagonal (fun i => π ^ l₁ i) ∧
      G₁.map (· ^ p) = G₀ * cm (fun j : Fin (n + 1) => if j.val = n then ζ else 0) * diagonal (fun i => π ^ l₀ i) := by
  classical
  let c : ℕ → Fl p := fun k => if h : k / 2 < n + 1 then
    (if k % 2 = 0 then π ^ l₁ ⟨k / 2, h⟩ else π ^ l₀ ⟨k / 2, h⟩ * if k / 2 = n then ζ else 1) else 1
  have hc : ∀ k, c k ≠ 0 := fun k => by
    simp only [c]; split_ifs <;> simp [hπ, hζ]
  obtain ⟨s, hs0, hsL, hs⟩ := cyc (2 * (n + 1)) (by omega) c hc
  obtain ⟨α, hα, hgen⟩ := exists_gen (p := p) (n + 1) (by omega)
  let v : Fin (n + 1) → Fl p := fun j => α ^ (p ^ 2) ^ j.val
  have hv : Function.Injective v := by
    intro a b e
    by_contra hne
    wlog hab : a.val < b.val generalizing a b
    · exact this e.symm (Ne.symm hne) (by have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega)
    refine hgen (b.val - a.val) (by omega) (by omega) (frob_inj (2 * a.val) ?_)
    simp only [v] at e
    rw [pow_mul p 2 a.val, ← pow_mul α, ← pow_add, Nat.sub_add_cancel hab.le, e]
  have hv' : Function.Injective fun j => v j ^ p := fun a b e => hv (frob_inj 1 (by simpa using e))
  refine ⟨(vandermonde v)ᵀ * diagonal (fun j => s (2 * j.val)),
    (vandermonde fun j => v j ^ p)ᵀ * diagonal (fun j => s (2 * j.val + 1)), ?_, ?_, ?_, ?_⟩
  · rw [det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hv) (Finset.prod_ne_zero_iff.2 fun _ _ => hs0 _)
  · rw [det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hv') (Finset.prod_ne_zero_iff.2 fun _ _ => hs0 _)
  · ext i j
    simp only [map_apply, mul_diagonal, transpose_apply, vandermonde_apply, mul_pow]
    have e1 : (2 * j.val) / 2 = j.val := by omega
    have ec : c (2 * j.val) = π ^ l₁ j := by simp [c, e1, Fin.is_le, Nat.lt_succ_iff]
    rw [hs _ (by omega), ec, ← pow_mul, ← pow_mul, mul_comm i.val p]
    ring
  · ext i j
    have e1 : (2 * j.val + 1) / 2 = j.val := by omega
    have ec : c (2 * j.val + 1) = π ^ l₀ j * if j.val = n then ζ else 1 := by
      simp [c, e1, Fin.is_le, Nat.lt_succ_iff]
    simp only [map_apply, mul_diagonal, mul_cm, transpose_apply, vandermonde_apply]
    have hvv : (((v j ^ p) ^ i.val) ^ p) = (α ^ (p ^ 2) ^ (j.val + 1)) ^ i.val := by
      simp only [v]
      rw [pow_succ (p ^ 2) j.val, pow_two p, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [mul_pow, hvv, hs _ (by omega), ec]
    split_ifs with h1 h2 h2
    · omega
    · have e2 : j.val + 1 = n + 1 := by omega
      rw [e2, hα, show 2 * j.val + 1 + 1 = 2 * (n + 1) by omega, hsL]
      simp [v]; ring
    · simp only [v, show 2 * (j.val + 1) = 2 * j.val + 1 + 1 by ring]; ring
    · omega

end ArtinAllFieldsProofs.FrobeniusPeriodSolution
