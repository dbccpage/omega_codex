import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalGlobalReps
open ArtinGalois.Fam NumberField IsDedekindDomain

variable {B : Base} {D : Datum B}

def Bd (w : RamanujanSelberg.Pl D.K) (z : w.adicCompletion D.K) : Prop :=
  ∃ x ∈ D.nn, Valued.v z ≤ Valued.v (baseToCompletion w (x : D.F))

lemma bd_zero (w : RamanujanSelberg.Pl D.K) : Bd (D := D) w 0 := ⟨0, D.nn.zero_mem, by simp⟩

lemma bd_add {w : RamanujanSelberg.Pl D.K} {a b : w.adicCompletion D.K} (ha : Bd (D := D) w a) (hb : Bd (D := D) w b) :
    Bd (D := D) w (a + b) := by
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  rcases le_total (Valued.v (baseToCompletion w (x : D.F))) (Valued.v (baseToCompletion w (y : D.F))) with h | h
  · exact ⟨y, hy, (Valuation.map_add _ _ _).trans (max_le (hxa.trans h) hyb)⟩
  · exact ⟨x, hx, (Valuation.map_add _ _ _).trans (max_le hxa (hyb.trans h))⟩

lemma bd_mul {w : RamanujanSelberg.Pl D.K} {c a : w.adicCompletion D.K} (hc : Valued.v c ≤ 1) (ha : Bd (D := D) w a) :
    Bd (D := D) w (c * a) := by
  obtain ⟨x, hx, hxa⟩ := ha
  refine ⟨x, hx, ?_⟩
  rw [Valuation.map_mul]
  exact (mul_le_of_le_one_left' hc).trans hxa

lemma bd_neg {w : RamanujanSelberg.Pl D.K} {a : w.adicCompletion D.K} (ha : Bd (D := D) w a) : Bd (D := D) w (-a) := by
  obtain ⟨x, hx, hxa⟩ := ha
  exact ⟨x, hx, by rw [Valuation.map_neg]; exact hxa⟩

lemma bd_sum {w : RamanujanSelberg.Pl D.K} {ι : Type} (s : Finset ι) (f : ι → w.adicCompletion D.K)
    (h : ∀ i ∈ s, Bd (D := D) w (f i)) : Bd (D := D) w (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using bd_zero (D := D) w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bd_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))


lemma valued_matrix_mul_le_one {w : RamanujanSelberg.Pl D.K} {n : Type} [Fintype n] (a b : Matrix n n (w.adicCompletion D.K))
    (ha : ∀ i j, Valued.v (a i j) ≤ 1) (hb : ∀ i j, Valued.v (b i j) ≤ 1) : ∀ i j, Valued.v ((a * b) i j) ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [Valuation.map_mul]
  exact mul_le_one' (ha i l) (hb l j)

lemma entry_split {w : RamanujanSelberg.Pl D.K} {n : Type} [Fintype n] [DecidableEq n] (a b : Matrix n n (w.adicCompletion D.K)) (i j : n) :
    (a * b) i j - (if i = j then 1 else 0) =
      ∑ l, a i l * (b l j - if l = j then 1 else 0) + (a i j - if i = j then 1 else 0) := by
  simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma bd_mulM {w : RamanujanSelberg.Pl D.K} {n : Type} [Fintype n] [DecidableEq n] (a b : Matrix n n (w.adicCompletion D.K))
    (ha : ∀ i j, Valued.v (a i j) ≤ 1) (hb : ∀ i j, Bd (D := D) w (b i j - if i = j then 1 else 0))
    (hb' : ∀ i j, Bd (D := D) w (a i j - if i = j then 1 else 0)) :
    ∀ i j, Bd (D := D) w ((a * b) i j - if i = j then 1 else 0) := by
  intro i j
  rw [entry_split]
  exact bd_add (bd_sum _ _ fun l _ => bd_mul (ha i l) (hb l j)) (hb' i j)

lemma one_mem_congruenceSubgroup (w : RamanujanSelberg.Pl D.K) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ Ucg (D := D) w := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · simp only [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · have := bd_zero (D := D) w
    simpa [Bd, Matrix.one_apply] using this

lemma congruenceSubgroup_mul_mem {w : RamanujanSelberg.Pl D.K} {a b : GL (Fin D.N) (w.adicCompletion D.K)} (ha : a ∈ Ucg (D := D) w)
    (hb : b ∈ Ucg (D := D) w) : a * b ∈ Ucg (D := D) w := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · simpa [Units.val_mul] using valued_matrix_mul_le_one (D := D) _ _ ha1 hb1
  · simpa [mul_inv_rev, Units.val_mul] using valued_matrix_mul_le_one (D := D) _ _ hb2 ha2
  · have := bd_mulM (D := D) a.val b.val ha1 hb3 ha3
    simpa [Bd, Units.val_mul] using this

lemma congruenceSubgroup_inv_mem {w : RamanujanSelberg.Pl D.K} {a : GL (Fin D.N) (w.adicCompletion D.K)} (ha : a ∈ Ucg (D := D) w) :
    a⁻¹ ∈ Ucg (D := D) w := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  refine ⟨ha2, by simpa using ha1, fun i j => ?_⟩
  have h1 : (a⁻¹.val * a.val) = 1 := by simp
  have key2 : (a⁻¹).val i j - (if i = j then 1 else 0) =
      -(∑ l, (a⁻¹).val i l * (a.val l j - if l = j then 1 else 0)) := by
    have := entry_split (D := D) (a⁻¹).val a.val i j
    rw [h1, Matrix.one_apply, sub_self] at this
    linear_combination -this
  rw [key2]
  exact bd_neg (bd_sum _ _ fun l _ => bd_mul (ha2 i l) (ha3 l j))

end ArtinGaloisProofs.BernsteinLocalGlobalReps
