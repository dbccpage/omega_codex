import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.TranslationRatioRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCrossRatio

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def vec {m : ℕ} (a b : Fin m → ℤ) (c : Fin 2 → ℤ) : Fin (m + m + 2) → ℤ := Fin.append (Fin.append a b) c

theorem intLinearCombination_vec (T : ThetaVarietyData K Ω) {m : ℕ} (a b : Fin m → ℤ) (c : Fin 2 → ℤ) (P Q : Fin m → T.M) (R : Fin 2 → T.M) :
    T.intLinearCombination (vec a b c) (Fin.append (Fin.append P Q) R) =
      (∑ t, a t • P t) + (∑ t, b t • Q t) + (c 0 • R 0 + c 1 • R 1) := by
  unfold ThetaVarietyData.intLinearCombination vec
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two]

theorem intLinearCombination_add (T : ThetaVarietyData K Ω) {r : ℕ} (v w : Fin r → ℤ) (X : Fin r → T.M) :
    T.intLinearCombination (v + w) X = T.intLinearCombination v X + T.intLinearCombination w X := by
  unfold ThetaVarietyData.intLinearCombination
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_smul]

theorem sum_vec {m n : ℕ} (a b : Fin n → Fin m → ℤ) (c : Fin n → Fin 2 → ℤ) :
    ∑ t, vec (a t) (b t) (c t) = vec (∑ t, a t) (∑ t, b t) (∑ t, c t) := by
  funext j
  rw [Finset.sum_apply]
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j'
    · simp only [vec, Fin.append_left]; simp [Finset.sum_apply]
    · simp only [vec, Fin.append_left, Fin.append_right]; simp [Finset.sum_apply]
  · simp only [vec, Fin.append_right]; simp [Finset.sum_apply]

theorem sum_single_smul {M : Type} [AddCommGroup M] {m : ℕ} (t : Fin m) (P : Fin m → M) :
    ∑ j, (Pi.single t (1 : ℤ) : Fin m → ℤ) j • P j = P t := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ t) h

theorem ratio {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (E : IntermediateField K Ω) (X X₀ A : T.M) {n : ℕ}
    (B B' : Fin (n + 1) → T.M) (hB : ∑ t, B t = A) (hB' : ∑ t, B' t = A)
    (hX : T.fl X ≤ E) (hX₀ : T.fl X₀ ≤ E) (hA : T.fl A ≤ E)
    (hBE : ∀ t : Fin n, T.fl (B t.succ) ≤ E) (hBE' : ∀ t : Fin n, T.fl (B' t.succ) ≤ E) :
    (T.ThetaTranslateProduct B X / T.ThetaTranslateProduct B X₀) / (T.ThetaTranslateProduct B' X / T.ThetaTranslateProduct B' X₀) ∈ E := by
  let Pb : Fin (n + 1) → T.M := Fin.cons A fun t => B t.succ
  let Pb' : Fin (n + 1) → T.M := Fin.cons A fun t => B' t.succ
  let P : Fin (n + 1 + (n + 1) + 2) → T.M := Fin.append (Fin.append Pb Pb') ![X₀, X]
  let zi : Fin (n + 1) → Fin (n + 1) → ℤ :=
    Fin.cons (Fin.cons 1 fun _ => -1) fun t => Pi.single t.succ 1
  let zi' : Fin (n + 1) → Fin (n + 1) → ℤ :=
    Fin.cons (Fin.cons 0 fun _ => -1) fun t => Pi.single t.succ 1
  let za : Fin (n + 1) → Fin (n + 1) → ℤ := Fin.cons (Pi.single 0 1) fun _ => 0
  let z : Fin (n + 1) → (Fin (n + 1 + (n + 1) + 2) → ℤ) := fun t => vec (zi t) 0 0
  let z' : Fin (n + 1) → (Fin (n + 1 + (n + 1) + 2) → ℤ) := fun t => vec (za t) (zi' t) 0
  let u : Fin (n + 1 + (n + 1) + 2) → ℤ := vec 0 0 ![1, 0]
  let e : Fin (n + 1 + (n + 1) + 2) → ℤ := vec 0 0 ![-1, 1]
  have hs : ∑ t, z t = ∑ t, z' t := by
    simp only [z, z']
    rw [sum_vec, sum_vec]
    congr 1
    · funext j
      rw [Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun s => ?_) j
      · simp [zi, za, Pi.single_apply, Fin.succ_ne_zero]
      · simp only [zi, za, Fin.cons_zero, Fin.cons_succ, Pi.single_apply]
        rw [Finset.sum_eq_single s]
        · simp [Fin.succ_ne_zero]
        · intro b _ hb; simp [Fin.succ_inj, Ne.symm hb]
        · intro h'; exact absurd (Finset.mem_univ s) h'
    · funext j
      rw [Finset.sum_apply, Finset.sum_apply]
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun s => ?_) j
      · simp [zi', Pi.single_apply, Fin.succ_ne_zero]
      · simp only [zi', Fin.cons_zero, Fin.cons_succ, Pi.single_apply, Pi.zero_apply]
        rw [Finset.sum_eq_single s]
        · simp
        · intro b _ hb; simp [Fin.succ_inj, Ne.symm hb]
        · intro h'; exact absurd (Finset.mem_univ s) h'
  have hr := RatioFieldMembership.ratio_mem T hT P u e z z' hs
  have hsB : A = B 0 + ∑ t : Fin n, B t.succ := by rw [← hB, Fin.sum_univ_succ]
  have hsB' : A = B' 0 + ∑ t : Fin n, B' t.succ := by rw [← hB', Fin.sum_univ_succ]
  have hvz : ∀ t, T.intLinearCombination (z t) P = B t := by
    intro t
    simp only [z, P]
    rw [intLinearCombination_vec]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    refine Fin.cases ?_ (fun s => ?_) t
    · simp only [zi, Fin.cons_zero]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pb, one_smul, neg_smul, Finset.sum_neg_distrib]
      rw [hsB]; abel
    · simp only [zi, Fin.cons_succ]
      rw [sum_single_smul]
      simp [Pb]
  have hvz' : ∀ t, T.intLinearCombination (z' t) P = B' t := by
    intro t
    simp only [z', P]
    rw [intLinearCombination_vec]
    simp only [Pi.zero_apply, zero_smul, add_zero]
    refine Fin.cases ?_ (fun s => ?_) t
    · simp only [za, zi', Fin.cons_zero]
      rw [sum_single_smul, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pb, Pb', zero_smul, zero_add, neg_smul,
        Finset.sum_neg_distrib, one_smul]
      rw [hsB']; abel
    · simp only [za, zi', Fin.cons_succ, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      rw [sum_single_smul]
      simp [Pb']
  have hvu : T.intLinearCombination u P = X₀ := by
    simp only [u, P]; rw [intLinearCombination_vec]; simp
  have hve : T.intLinearCombination e P = X - X₀ := by
    simp only [e, P]; rw [intLinearCombination_vec]; simp; abel
  have vadd := fun v w => intLinearCombination_add T v w P
  have h1 : ∀ t, T.intLinearCombination (u + e + z t) P = X + B t := by
    intro t; rw [vadd, vadd, hvu, hve, hvz]; abel
  have h2 : ∀ t, T.intLinearCombination (u + z t) P = X₀ + B t := by
    intro t; rw [vadd, hvu, hvz]
  have h1' : ∀ t, T.intLinearCombination (u + e + z' t) P = X + B' t := by
    intro t; rw [vadd, vadd, hvu, hve, hvz']; abel
  have h2' : ∀ t, T.intLinearCombination (u + z' t) P = X₀ + B' t := by
    intro t; rw [vadd, hvu, hvz']
  have e1 : (∏ t, T.ϑ (T.intLinearCombination (u + e + z t) P)) = T.ThetaTranslateProduct B X := by
    unfold ThetaVarietyData.ThetaTranslateProduct; exact Finset.prod_congr rfl fun t _ => by rw [h1 t]
  have e2 : (∏ t, T.ϑ (T.intLinearCombination (u + z t) P)) = T.ThetaTranslateProduct B X₀ := by
    unfold ThetaVarietyData.ThetaTranslateProduct; exact Finset.prod_congr rfl fun t _ => by rw [h2 t]
  have e3 : (∏ t, T.ϑ (T.intLinearCombination (u + e + z' t) P)) = T.ThetaTranslateProduct B' X := by
    unfold ThetaVarietyData.ThetaTranslateProduct; exact Finset.prod_congr rfl fun t _ => by rw [h1' t]
  have e4 : (∏ t, T.ϑ (T.intLinearCombination (u + z' t) P)) = T.ThetaTranslateProduct B' X₀ := by
    unfold ThetaVarietyData.ThetaTranslateProduct; exact Finset.prod_congr rfl fun t _ => by rw [h2' t]
  rw [e1, e2, e3, e4] at hr
  have hle : (⨆ j, T.fl (P j)) ≤ E := by
    refine iSup_le fun j => ?_
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j'
      · simp only [P, Fin.append_left]
        refine Fin.cases ?_ (fun s => ?_) j''
        · simpa [Pb] using hA
        · simpa [Pb] using hBE s
      · simp only [P, Fin.append_left, Fin.append_right]
        refine Fin.cases ?_ (fun s => ?_) j''
        · simpa [Pb'] using hA
        · simpa [Pb'] using hBE' s
    · simp only [P, Fin.append_right]
      refine Fin.cases ?_ (fun s => ?_) j'
      · simpa using hX₀
      · have : s = 0 := Subsingleton.elim _ _
        subst this
        simpa using hX
  exact hle hr

end ThetaCrossRatio

end PadicSections.G.Mv
