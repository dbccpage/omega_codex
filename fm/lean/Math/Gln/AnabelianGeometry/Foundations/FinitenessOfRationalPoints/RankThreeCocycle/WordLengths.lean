import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassDigitStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketStrictness
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness

variable {E : Type}

theorem prj_apply (d : ℕ) (f : WordCombination₃ E) (l : List E) :
    prj d f l = if l.length = d then f l else 0 := by
  simp [prj, Finsupp.filter_apply]

theorem fil_anti {p : ℕ} {wt : E → ℕ} {m n : ℕ} (h : m ≤ n) {f : WordCombination₃ E}
    (hf : f ∈ Fil p wt n) : f ∈ Fil p wt m :=
  fun l => (pow_dvd_pow _ (by omega)).trans (hf l)

theorem prj_fil {p : ℕ} {wt : E → ℕ} {n : ℕ} (d : ℕ) {f : WordCombination₃ E} (hf : f ∈ Fil p wt n) :
    prj d f ∈ Fil p wt n := by
  intro l
  rw [prj_apply]
  split_ifs
  · exact hf l
  · exact dvd_zero _

theorem fil_of_prj {p : ℕ} {wt : E → ℕ} {n : ℕ} {f : WordCombination₃ E}
    (h : ∀ e, prj e f ∈ Fil p wt n) : f ∈ Fil p wt n := by
  intro l
  have := h l.length l
  rwa [prj_apply, if_pos rfl] at this

theorem prj_add (d : ℕ) (f g : WordCombination₃ E) : prj d (f + g) = prj d f + prj d g := by
  ext l; simp only [prj_apply, Finsupp.add_apply]; split_ifs <;> simp

theorem prj_sub (d : ℕ) (f g : WordCombination₃ E) : prj d (f - g) = prj d f - prj d g := by
  ext l; simp only [prj_apply, Finsupp.sub_apply]; split_ifs <;> simp

theorem prj_smul (d : ℕ) (c : ℤ) (f : WordCombination₃ E) : prj d (c • f) = c • prj d f := by
  ext l; simp only [prj_apply, Finsupp.smul_apply]; split_ifs <;> simp

theorem prj_homog {e d : ℕ} {f : WordCombination₃ E} (hf : Homog e f) : prj d f = if e = d then f else 0 := by
  ext l
  rw [prj_apply]
  by_cases hl : f l = 0
  · split_ifs <;> simp [hl]
  · have := hf l (Finsupp.mem_support_iff.2 hl)
    split_ifs <;> simp_all

theorem homog_single (l : List E) (c : ℤ) : Homog l.length (Finsupp.single l c) := by
  intro l' hl'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hl')]

theorem prj_single (d : ℕ) (l : List E) (c : ℤ) :
    prj d (Finsupp.single l c) = if l.length = d then Finsupp.single l c else 0 :=
  prj_homog (homog_single l c)

theorem prj_der (φ : WordCombination₃ E →+ WordCombination₃ E) (hφ : ∀ d f, Homog d f → Homog d (φ f)) (d : ℕ) (f : WordCombination₃ E) :
    prj d (φ f) = φ (prj d f) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    have h0 : ∀ e, prj e (0 : WordCombination₃ E) = 0 := fun e => by ext l; simp [prj_apply]
    rw [map_zero, h0, map_zero]
  | add f g hf hg => rw [map_add, prj_add, hf, hg, prj_add, map_add]
  | single l c =>
    rw [prj_homog (hφ _ _ (homog_single l c)), prj_single]
    split_ifs <;> simp

theorem prj_adWord [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (d : ℕ) (f : WordCombination₃ E) :
    prj (d + 1) (wordBracket₂ x u f) = wordBracket₂ x u (prj d f) := by
  ext l
  cases l with
  | nil => simp [prj_apply, adWord_apply]
  | cons a t =>
    rw [prj_apply, adWord_apply, adWord_apply]
    by_cases h : t.length = d
    · simp only [List.length_cons, h, if_true, prj_apply, List.tail_cons, List.length_dropLast]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [h]
    · rw [if_neg (by simp [h])]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [prj_apply, List.length_dropLast, h]

theorem adWord_add [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (f g : WordCombination₃ E) :
    wordBracket₂ x u (f + g) = wordBracket₂ x u f + wordBracket₂ x u g := by
  ext l; simp only [adWord_apply, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem adWord_smul [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (c : ℤ) (f : WordCombination₃ E) :
    wordBracket₂ x u (c • f) = c • wordBracket₂ x u f := by
  ext l; simp only [adWord_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem adWord_sub [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (f g : WordCombination₃ E) :
    wordBracket₂ x u (f - g) = wordBracket₂ x u f - wordBracket₂ x u g := by
  ext l; simp only [adWord_apply, Finsupp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem adWord_zero_int [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) : wordBracket₂ x u (0 : WordCombination₃ E) = 0 := by
  ext l; simp [adWord_apply]

theorem adWord_vec_self [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) : wordBracket₂ x u (vec x u) = 0 := by
  simp only [wordBracket₂, vec, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    List.singleton_append, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
    smul_eq_mul]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

theorem fil_single {p : ℕ} {wt : E → ℕ} {n : ℕ} (l : List E) (c : ℤ)
    (h : (p : ℤ) ^ (n - wordWeight wt l) ∣ c) : Finsupp.single l c ∈ Fil p wt n := by
  classical
  intro l'
  rw [Finsupp.single_apply]
  split_ifs with h'
  · subst h'; exact h
  · exact dvd_zero _

theorem prj_vec (x : Fin 3 → E) (u : Fin 3 → ℤ) (e : ℕ) (he : e ≠ 1) : prj e (vec x u) = 0 := by
  classical
  ext l
  rw [prj_apply]
  split_ifs with hl
  · simp only [vec, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; simp at hl; exact he hl.symm
  · rfl

section D
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁}

theorem prj_D (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ) (f : WordCombination₃ Λ.E) :
    prj (d + 1) (δ.D v j u a f) = (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) f) +
      a 1 • δ.der 1 (prj (d + 1) f)) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d f) := by
  unfold WordDerivationPair.D
  rw [prj_add, prj_smul, prj_add, prj_smul, prj_smul, prj_der _ (δ.der_hom 0),
    prj_der _ (δ.der_hom 1), prj_smul, prj_adWord]

theorem prj_D_vec (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ) (hd : 1 ≤ d)
    (c : ℤ) : prj (d + 1) (δ.D v j u a (c • vec Λ.x u)) = 0 := by
  rw [prj_D, prj_smul, prj_vec _ _ _ (by omega), smul_zero, map_zero, map_zero, smul_zero,
    smul_zero, add_zero, smul_zero, zero_add, prj_smul]
  by_cases h1 : d = 1
  · subst h1
    have : prj 1 (vec Λ.x u) = vec Λ.x u := by
      ext l; rw [prj_apply]; split_ifs with hl
      · rfl
      · have := congrArg (fun f => f l) (prj_vec Λ.x u l.length hl)
        simpa [prj_apply] using this.symm
    rw [this, adWord_smul, adWord_vec_self, smul_zero, smul_zero]
  · rw [prj_vec _ _ _ h1, smul_zero, adWord_zero_int, smul_zero]

theorem D_fil (hsm : PrimePowSmulWeightShift) (had : BracketRaisesWeight) [Fact p.Prime] (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) : δ.D v j u a y ∈ Fil p Λ.wt (n + v) := by
  unfold WordDerivationPair.D
  refine AddSubgroup.add_mem _ ?_ ?_
  · refine (hsm p Λ.wt n v _).2 (AddSubgroup.add_mem _ ?_ ?_)
    · exact zsmul_mem_fil p Λ.wt n _ _ (δ.der_fil 0 n y hy)
    · exact zsmul_mem_fil p Λ.wt n _ _ (δ.der_fil 1 n y hy)
  · rw [hv, ← Nat.add_assoc]
    exact (hsm p Λ.wt (n + w₁) j _).2 (had p w₁ Λ u n y hy)

theorem vec_fil (n : ℕ) (u : Fin 3 → ℤ) (μ : ℤ) (hμ : (p : ℤ) ^ (n - w₁) ∣ μ) :
    μ • vec Λ.x u ∈ Fil p Λ.wt n := by
  unfold vec
  rw [Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  rw [Finsupp.smul_single]
  refine fil_single _ _ ?_
  have : wordWeight Λ.wt [Λ.x k] = w₁ := by simp [wordWeight, Λ.x_wt]
  rw [this, smul_eq_mul]
  exact dvd_mul_of_dvd_left hμ _

end D

end DigitInduction
end B
end PadicSections
