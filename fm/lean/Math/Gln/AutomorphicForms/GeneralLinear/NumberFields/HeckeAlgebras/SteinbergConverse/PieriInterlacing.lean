import Mathlib

open scoped Classical
noncomputable section
namespace GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
variable {M : ℕ}

def one {m : ℕ} (I : Finset (Fin m)) : Fin m → ℤ := fun j => if j ∈ I then 1 else 0
def G (c : ℂ) (d e ε : ℤ) : ℂ := if 0 ≤ d + ε ∧ ε ≤ e then c ^ (d + ε).toNat else 0
def al (z c : ℂ) (d : ℤ) : ℂ := if 0 ≤ d then (1 + z * c) * c ^ d.toNat else if d = -1 then z else 0
def be (t : ℂ) (e : ℤ) : ℂ := if 0 < e then 1 + t else if e = 0 then 1 else 0

lemma loc (z c : ℂ) {d e : ℤ} (h : 0 < e ∨ 0 ≤ d + e) : (1 + z * c) * (z * G c d e 1 + G c d e 0) = al z c d * be (z * c) e := by
  unfold G al be
  by_cases h0 : 0 ≤ d
  · rw [show (d + 1).toNat = d.toNat + 1 by omega, add_zero]
    split_ifs <;> first | omega | ring
  · by_cases h1 : d = -1
    · subst h1
      split_ifs <;> first | omega | (simp; done) | (simp; ring)
    · split_ifs <;> first | omega | simp

lemma sum_one {m : ℕ} (z : Fin m → ℂ) (F : Fin m → ℤ → ℂ) :
    ∑ I : Finset (Fin m), (∏ j ∈ I, z j) * ∏ j, F j (one I j) = ∏ j, (z j * F j 1 + F j 0) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.prod_mul_prod_compl I, Finset.prod_mul_distrib, mul_assoc, Finset.compl_eq_univ_sdiff]
  congr 2
  · exact Finset.prod_congr rfl fun j h => by simp [one, h]
  · exact Finset.prod_congr rfl fun j h => by simp [one, (Finset.mem_sdiff.1 h).2]

lemma key {z c : Fin (M + 1) → ℂ} {t : ℂ} (hz : ∀ j, z j * c j = t) (ht : 1 + t ≠ 0) (d : Fin (M + 1) → ℤ) (b : Fin M → ℤ)
    (h1 : ∀ i, 0 ≤ d i.succ + b i) (h2 : ∀ i, 0 ≤ d i.castSucc + b i) (h3 : 0 ≤ d (Fin.last M)) :
    ∑ I : Finset (Fin (M + 1)), (∏ j ∈ I, z j) * ∏ j, G (c j) (d j) (Fin.cons (α := fun _ => ℤ) 1 b j) (one I j) =
      (1 + t) * ∑ I : Finset (Fin (M + 1)), (∏ j ∈ I, z j) * ∏ j, G (c j) (d j) (Fin.snoc (α := fun _ => ℤ) b 0 j) (one I j) := by
  rw [sum_one, sum_one]
  have e : ∀ e : Fin (M + 1) → ℤ, (∀ j, 0 < e j ∨ 0 ≤ d j + e j) →
      (∏ _j : Fin (M + 1), (1 + t)) * ∏ j, (z j * G (c j) (d j) (e j) 1 + G (c j) (d j) (e j) 0) = (∏ j, al (z j) (c j) (d j)) * ∏ j, be t (e j) := fun e h => by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [← hz j, loc _ _ (h j)]
  refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun (_ : Fin (M + 1)) (_ : _ ∈ Finset.univ) => ht) ?_
  rw [mul_left_comm, e, e, Fin.prod_univ_succ fun j => be t _, Fin.prod_univ_castSucc fun j => be t _]
  · simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    simp [be, mul_left_comm]
  · exact Fin.lastCases (by simpa using h3) fun i => by simpa using .inr (h2 i)
  · exact Fin.cases (by simp) fun i => by simpa using .inr (h1 i)

lemma adj_iff {P : Fin (M + 1) → Fin (M + 1) → Prop} : (∀ j l, j.1 + 1 = l.1 → P j l) ↔ ∀ i : Fin M, P i.castSucc i.succ :=
  ⟨fun h i => h _ _ rfl, fun h j l e => by
    have := h ⟨j, by omega⟩
    convert this using 1
    exacts [rfl, Fin.ext e.symm]⟩

def K (c : Fin (M + 1) → ℂ) (ν μ : Fin (M + 1) → ℤ) : ℂ :=
  if μ ≤ ν ∧ ∀ i : Fin M, ν i.succ ≤ μ i.castSucc then ∏ j, c j ^ (ν j - μ j).toNat else 0

lemma K_up (c : Fin (M + 1) → ℂ) (ν μ : Fin (M + 1) → ℤ) (I) :
    K c (ν + one I) μ = ∏ j, G (c j) (ν j - μ j) (Fin.cons (α := fun _ => ℤ) 1 (fun i : Fin M => μ i.castSucc - ν i.succ) j) (one I j) := by
  simp only [K, G, Fintype.prod_ite_zero, forall_and, Pi.add_apply, Pi.le_def]
  refine if_congr (and_congr (forall_congr' fun j => by omega) ?_) (Finset.prod_congr rfl fun j _ => by congr 2; ring) rfl
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [and_iff_right (by unfold one; split_ifs <;> omega)]
  exact forall_congr' fun j => by omega

lemma K_down (c : Fin (M + 1) → ℂ) (ν μ : Fin (M + 1) → ℤ) (h : μ (Fin.last M) = 0) (I) :
    (if 0 ≤ (μ - one I) (Fin.last M) then K c ν (μ - one I) else 0) =
      ∏ j, G (c j) (ν j - μ j) (Fin.snoc (α := fun _ => ℤ) (fun i : Fin M => μ i.castSucc - ν i.succ) 0 j) (one I j) := by
  simp only [K, G, Fintype.prod_ite_zero, forall_and, Pi.sub_apply, Pi.le_def, ← ite_and]
  refine if_congr ?_ (Finset.prod_congr rfl fun j _ => by congr 2; ring) rfl
  rw [and_left_comm, Fin.forall_fin_succ' (P := fun j => one I j ≤ _), and_comm (a := 0 ≤ _)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact and_congr (forall_congr' fun j => by omega) (and_congr (forall_congr' fun j => by omega) (by omega))

def Rule {m : ℕ} (z : Fin m → ℂ) (P : ℂ) (s : (Fin m → ℤ) → ℂ) : Prop :=
  ∀ ν, 0 ≤ ν → Antitone ν → ∑ I : Finset (Fin m), (∏ j ∈ I, z j) * s (ν + one I) = P * s ν

theorem Rule.step {z c : Fin (M + 1) → ℂ} {t P : ℂ} (hz : ∀ j, z j * c j = t) (ht : 1 + t ≠ 0) {s s' : (Fin (M + 1) → ℤ) → ℂ}
    (hr : ∀ ν, HasSum (fun μ => K c ν μ * s μ) (s' ν)) (hs : ∀ μ, s μ ≠ 0 → μ (Fin.last M) = 0 ∧ Antitone μ) (h : Rule z P s) :
    Rule z (P * (1 + t)) s' := by
  intro ν n0 na
  set K' : (Fin (M + 1) → ℤ) → ℂ := fun μ => if 0 ≤ μ (Fin.last M) then K c ν μ else 0 with hK
  have sp : ∀ μ, K' μ ≠ 0 → μ ∈ Set.Icc 0 ν ∧ Antitone μ := fun μ e => by
    obtain ⟨a, e⟩ := ite_ne_right_iff.1 e
    obtain ⟨⟨b, d⟩, -⟩ := ite_ne_right_iff.1 e
    have : Antitone μ := Fin.antitone_iff_succ_le.2 fun i => (b _).trans (d i)
    exact ⟨⟨fun j => a.trans (this (Fin.le_last j)), b⟩, this⟩
  have S : ∀ I : Finset (Fin (M + 1)), Summable fun μ => K' μ * ((∏ j ∈ I, z j) * s (μ + one I)) := fun I =>
    summable_of_hasFiniteSupport ((Set.finite_Icc 0 ν).subset fun μ e => (sp μ (left_ne_zero_of_mul e)).1)
  have A := hasSum_sum fun I (_ : I ∈ Finset.univ) => (S I).hasSum
  have B := hasSum_sum fun I (_ : I ∈ Finset.univ) => (Equiv.subRight (one I)).hasSum_iff.2 (S I).hasSum
  have C := hasSum_sum fun (I : Finset (Fin (M + 1))) (_ : I ∈ Finset.univ) => (hr (ν + one I)).mul_left (∏ j ∈ I, z j)
  have A' := A.unique (a₂ := P * s' ν) (by
    convert (hr ν).mul_left P using 2 with μ
    rw [← Finset.mul_sum]
    by_cases e : K' μ = 0
    · rw [e, zero_mul]
      by_cases e' : s μ = 0
      · simp [e']
      · simp only [hK, (hs μ e').1, le_refl, if_true] at e
        simp [e]
    · rw [h μ (sp μ e).1.1 (sp μ e).2, hK]
      simp only [show 0 ≤ μ (Fin.last M) from (sp μ e).1.1 _, if_true]
      ring)
  rw [A'] at B
  refine C.unique ?_
  rw [mul_comm P, mul_assoc]
  convert B.mul_left (1 + t) using 2 with μ
  · by_cases e : s μ = 0
    · simp [e]
    obtain ⟨l, a⟩ := hs μ e
    simp only [Function.comp, Equiv.subRight_apply, sub_add_cancel, hK, K_down c ν μ l, K_up, ← mul_assoc, ← Finset.sum_mul]
    rw [key hz ht]
    · congr 2
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro i; have := a (Fin.castSucc_le_succ i); omega
    · intro i; have := na (Fin.castSucc_le_succ i); omega
    · have : 0 ≤ ν (Fin.last M) := n0 _
      omega

theorem coeff {m n : ℕ} (a : ℕ → ℂ) (F : Finset (Fin m) → ℂ) (x : ℂ)
    (h : ∀ z : ℂ, (∀ i < n, 1 + z * a i ≠ 0) → ∑ I, z ^ I.card * F I = (∏ i ∈ Finset.range n, (1 + z * a i)) * x) (j : ℕ) :
    ∑ I ∈ Finset.powersetCard j Finset.univ, F I = ((Multiset.range n).map a).esymm j * x := by
  have : (∑ I : Finset (Fin m), Polynomial.monomial I.card (F I)) =
      ∑ I ∈ (Finset.range n).powerset, Polynomial.monomial I.card ((∏ i ∈ I, a i) * x) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := ((fun i => -(a i)⁻¹) '' Set.Iio n)ᶜ) (fun z hz => ?_)
      ((Set.finite_Iio n).image _).infinite_compl)
    have := h z fun i hi e => hz ⟨i, hi, by
      have : z * -a i = 1 := by linear_combination -e
      rw [eq_inv_of_mul_eq_one_left this, inv_neg]⟩
    simp only [Set.mem_setOf_eq, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    rw [Finset.prod_one_add, Finset.sum_mul] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const] at this
    simpa only [mul_comm, mul_left_comm, mul_assoc] using this
  have := congrArg (Polynomial.coeff · j) this
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, ← Finset.sum_filter] at this
  rw [← Finset.range_val, Finset.esymm_map_val, Finset.sum_mul, Finset.powersetCard_eq_filter, Finset.powersetCard_eq_filter, Finset.powerset_univ]
  exact this

end GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
