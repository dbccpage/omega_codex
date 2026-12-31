import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.LocalHeckeAction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePolynomialInjective
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ}

def evA {S : Type} [Ring S] (g : BlockGeneratorIndex P b → S) (F : List (GeneratorWordTerm P b)) : S :=
  (F.map fun t => (t.1 : S) * (t.2.map g).prod).sum

lemma evA_map {S T : Type} [Ring S] [Ring T] (f : S →+* T) (g : BlockGeneratorIndex P b → S) (F : List (GeneratorWordTerm P b)) :
    f (evA g F) = evA (fun a => f (g a)) F := by
  induction F with
  | nil => simp [evA]
  | cons t F ih =>
    simp only [evA, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast, map_list_prod, List.map_map] at ih ⊢
    rw [ih]; rfl

lemma evT_eq_evA (F : List (GeneratorWordTerm P b)) : evT F = evA heckeGeneratorPolynomial F := by
  simp [evT, evA]

lemma card_one : (blkOne b).card = b + 1 := by
  simp only [blkOne]
  rw [Fin.card_filter_val_lt]; omega

lemma card_two : (blkTwo b).card = b := by
  have h : blkTwo b = (blkOne b)ᶜ := by ext a; simp [blkOne, blkTwo]
  rw [h, Finset.card_compl, Fintype.card_fin, card_one]; omega

variable {R : Type} [CommRing R]

def pt (v : P × Fin (2 * b + 1)) : R := if v.2.val < b + 1 then 1 else -1

def twoBlockPolynomialEval : MvPolynomial (P × Fin (2 * b + 1)) ℤ →+* R := eval₂Hom (Int.castRingHom R) pt

lemma evalAtPoint_X (v : P × Fin (2 * b + 1)) : (twoBlockPolynomialEval (X v) : R) = pt v := by simp [twoBlockPolynomialEval]

lemma evp_esB_eq_choose_mul_pow (s : Finset (Fin (2 * b + 1))) (w : P) (j : ℕ) (u : R) (hs : ∀ a ∈ s, pt (w, a) = u) :
    (twoBlockPolynomialEval (esymmBlockVariables s w j) : R) = (s.card.choose j : R) * u ^ j := by
  rw [esymmBlockVariables, map_sum, Finset.sum_congr rfl (g := fun _ => u ^ j), Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul]
  intro t ht
  rw [Finset.mem_powersetCard] at ht
  rw [map_prod, Finset.prod_congr rfl (g := fun _ => u) fun a ha => (evalAtPoint_X _).trans (hs a (ht.1 ha)),
    Finset.prod_const, ht.2]

lemma evalAtPoint_esymm_blockOne (w : P) (j : ℕ) : (twoBlockPolynomialEval (esymmBlockVariables (blkOne b) w j) : R) = ((b + 1).choose j : R) := by
  rw [evp_esB_eq_choose_mul_pow _ w j 1, card_one, one_pow, mul_one]
  intro a ha
  simp only [blkOne, Finset.mem_filter] at ha
  simp [pt, ha.2]

lemma evalPoint_esymm_blockTwo (w : P) (j : ℕ) : (twoBlockPolynomialEval (esymmBlockVariables (blkTwo b) w j) : R) = (b.choose j : R) * (-1) ^ j := by
  rw [evp_esB_eq_choose_mul_pow _ w j (-1), card_two]
  intro a ha
  simp only [blkTwo, Finset.mem_filter] at ha
  have : ¬ a.val < b + 1 := by omega
  simp [pt, this]

def val : BlockGeneratorIndex P b → R
  | (_, Sum.inl j) => ((b + 1).choose (j.val + 1) : R)
  | (_, Sum.inr j) => (b.choose (j.val + 1) : R) * (-1) ^ (j.val + 1)

lemma evp_heckeGeneratorPolynomial (g : BlockGeneratorIndex P b) : (twoBlockPolynomialEval (heckeGeneratorPolynomial g) : R) = val g := by
  rcases g with ⟨w, j | j⟩
  · simp [heckeGeneratorPolynomial, val, evalAtPoint_esymm_blockOne]
  · simp [heckeGeneratorPolynomial, val, evalAtPoint_esymm_blockOne, evalPoint_esymm_blockTwo]

lemma phi_unit (h2 : IsUnit (2 : R)) (M : ℕ) : IsUnit (twoBlockPolynomialEval (twistedResultantProduct (P := P) (b := b) M) : R) := by
  unfold twistedResultantProduct
  refine finprod_induction (fun f => IsUnit (twoBlockPolynomialEval f : R)) (by simp) (fun f g hf hg => ?_) (fun w => ?_)
  · rw [map_mul]; exact hf.mul hg
  · rw [map_mul, map_pow, evalAtPoint_esymm_blockOne, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
    simp only [Phi, map_prod]
    refine IsUnit.prod_iff.mpr fun a _ => IsUnit.prod_iff.mpr fun a' _ => ?_
    split_ifs with h
    · simp only [map_sub, rename_X, Sum.elim_inl, Sum.elim_inr, id_eq, evalAtPoint_X, pt]
      by_cases h1 : a.val < b + 1
      · have h3 : ¬ a'.val < b + 1 := fun h3 => h (by simp [h1, h3])
        rw [if_pos h1, if_neg h3, sub_neg_eq_add, one_add_one_eq_two]
        exact h2
      · have h3 : a'.val < b + 1 := by
          by_contra h3
          exact h (by simp [h1, h3])
        rw [if_neg h1, if_pos h3, ← neg_add', one_add_one_eq_two]
        exact h2.neg
    · simp

section rad
variable {A H : Type} [CommRing A] [Algebra R A] [AddCommGroup H] [Module R H] (e : A →ₐ[R] Module.End R H) (y : H)

def ann : Ideal A where
  carrier := {a | e a y = 0}
  add_mem' := by
    intro a a' ha ha'
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, LinearMap.add_apply, ha, ha', add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro a a' ha
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    rw [map_mul, Module.End.mul_apply, ha, map_zero]

lemma mem_rad (a : A) : a ∈ (ann e y).radical ↔ ∃ k, ((e a) ^ k) y = 0 := by
  simp only [Ideal.mem_radical_iff, ← map_pow]
  rfl

theorem kills (g : BlockGeneratorIndex P b → A) (hg : ∀ a, g a - algebraMap R A (val a) ∈ (ann e y).radical)
    {K : ℕ} (F G : Fin K → List (GeneratorWordTerm P b)) (Φ : MvPolynomial (P × Fin (2 * b + 1)) ℤ)
    (hΦ : ∑ k, evT (F k) * evT (G k) = Φ) (hu : IsUnit (twoBlockPolynomialEval Φ : R))
    (h0 : e (∑ k, evA g (F k) * evA g (G k)) y = 0) : y = 0 := by
  let π := Ideal.Quotient.mk (ann e y).radical
  have hq : (fun a => π (g a)) = fun a => (π.comp (algebraMap R A)) (twoBlockPolynomialEval (heckeGeneratorPolynomial a)) :=
    funext fun a => by rw [evp_heckeGeneratorPolynomial]; exact Ideal.Quotient.eq.mpr (hg a)
  have he : π (∑ k, evA g (F k) * evA g (G k)) = π (algebraMap R A (twoBlockPolynomialEval Φ)) := by
    rw [← hΦ]
    simp only [evT_eq_evA, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [evA_map, hq]
    rfl
  have hm : algebraMap R A (twoBlockPolynomialEval Φ) ∈ (ann e y).radical := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
    exact Ideal.le_radical h0
  have ht := Ideal.eq_top_of_isUnit_mem _ hm (hu.map _)
  rw [Ideal.radical_eq_top] at ht
  have h1 : (1 : A) ∈ ann e y := by rw [ht]; trivial
  have h2 : e 1 y = 0 := h1
  simpa using h2

end rad
end ArtinGaloisProofs.HeckePolynomialInjective
