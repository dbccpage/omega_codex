import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightPermutationStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantWeightPermutation
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma pow_eig (A F : Module.End ℂ V) (c d : ℂ) (hAF : A * F - F * A = d • F) (w : V) (hw : A w = c • w) :
    ∀ j : ℕ, A ((F ^ j) w) = (c + (j : ℂ) * d) • (F ^ j) w := by
  intro j
  induction j with
  | zero => simp [hw]
  | succ j ih =>
    have h1 := LinearMap.congr_fun hAF ((F ^ j) w)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ih, map_smul] at h1
    rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.mp h1, ← add_smul]
    push_cast
    ring_nf

variable (e f h : Module.End ℂ V)

lemma e_mul_f_pow_succ_apply (hef : e * f - f * e = h) (hhf : h * f - f * h = (-2 : ℂ) • f) (c : ℂ) (v : V)
    (hv : h v = c • v) :
    ∀ j : ℕ, e ((f ^ (j + 1)) v) = (f ^ (j + 1)) (e v) + (((j : ℂ) + 1) * (c - (j : ℂ))) • (f ^ j) v := by
  intro j
  induction j with
  | zero =>
    have h1 := LinearMap.congr_fun hef v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hv] at h1
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero, one_mul]
    rw [sub_eq_iff_eq_add.mp h1]
    abel
  | succ j ih =>
    have h1 := LinearMap.congr_fun hef ((f ^ (j + 1)) v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, pow_eig h f c (-2) hhf v hv, ih,
      map_add, map_smul] at h1
    have h2 : f ((f ^ j) v) = (f ^ (j + 1)) v := by rw [pow_succ' f j, Module.End.mul_apply]
    rw [h2] at h1
    rw [pow_succ' f (j + 1), Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add.mp h1]
    push_cast
    module

lemma wt_lt (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : ℂ) • e)
    (hhf : h * f - f * h = (-2 : ℂ) • f) :
    ∀ (p j : ℕ) (c : ℤ) (v : V), v ≠ 0 → h v = (c : ℂ) • v → (e ^ p) v = 0 → (f ^ j) v = 0 → c < (j : ℤ) := by
  intro p
  induction p with
  | zero =>
    intro j c v hv0 _ hp _
    simp at hp
    exact absurd hp hv0
  | succ p ih =>
    intro j c v hv0 hv hp hj
    by_cases he : e v = 0
    · classical
      have hex : ∃ i, (f ^ i) v = 0 := ⟨j, hj⟩
      have hle : Nat.find hex ≤ j := Nat.find_le hj
      have hpos : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        simp at this
        exact hv0 this
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hne : (f ^ i) v ≠ 0 := Nat.find_min hex (by omega)
      have hz : (f ^ (i + 1)) v = 0 := by
        have := Nat.find_spec hex
        rwa [hi] at this
      have h1 := e_mul_f_pow_succ_apply e f h hef hhf (c : ℂ) v hv i
      rw [hz, he, map_zero, map_zero, zero_add] at h1
      rcases smul_eq_zero.mp h1.symm with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 (Nat.cast_add_one_ne_zero i)
        · have h4 : c = (i : ℤ) := by exact_mod_cast sub_eq_zero.mp h3
          omega
      · exact absurd h2 hne
    · have hev : h (e v) = ((c + 2 : ℤ) : ℂ) • e v := by
        have := pow_eig h e (c : ℂ) 2 hhe v hv 1
        simpa using this
      have hpe : (e ^ p) (e v) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ]
      have hje : (f ^ (j + 1)) (e v) = 0 := by
        have h1 := e_mul_f_pow_succ_apply e f h hef hhf (c : ℂ) v hv j
        have h2 : (f ^ (j + 1)) v = 0 := by rw [pow_succ', Module.End.mul_apply, hj, map_zero]
        rw [h2, hj, map_zero, smul_zero, add_zero] at h1
        exact h1.symm
      have := ih (j + 1) (c + 2) (e v) he hev hpe hje
      push_cast at this
      omega

lemma e_nilp [FiniteDimensional ℂ V] (hhe : h * e - e * h = (2 : ℂ) • e) (c : ℂ) (v : V) (hv : h v = c • v) :
    ∃ p : ℕ, (e ^ p) v = 0 := by
  by_contra hne
  push Not at hne
  have hinj : Function.Injective (fun p : ℕ => c + (p : ℂ) * 2) := by
    intro p q hpq
    simpa using hpq
  have hli := Module.End.eigenvectors_linearIndependent' h (fun p : ℕ => c + (p : ℂ) * 2) hinj (fun p => (e ^ p) v)
    (fun p => ⟨Module.End.mem_eigenspace_iff.mpr (pow_eig h e c 2 hhe v hv p), hne p⟩)
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

lemma diag_rel {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (m a b : Fin n) :
    E m m * E a b - E a b * E m m =
      ((if m = a then (1 : ℂ) else 0) - (if m = b then (1 : ℂ) else 0)) • E a b := by
  rw [hE m m a b, sub_smul]
  congr 1
  · split_ifs with h1
    · subst h1; simp
    · simp
  · by_cases h1 : b = m
    · subst h1; simp
    · simp [h1, Ne.symm h1]

lemma sub_diag_rel {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (k l : Fin n) (hkl : k ≠ l) :
    (E k l * E l k - E l k * E k l = E k k - E l l) ∧
    ((E k k - E l l) * E k l - E k l * (E k k - E l l) = (2 : ℂ) • E k l) ∧
    ((E k k - E l l) * E l k - E l k * (E k k - E l l) = (-2 : ℂ) • E l k) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hE k l l k
  · have h1 := diag_rel E hE k k l
    have h2 := diag_rel E hE l k l
    simp [hkl, hkl.symm] at h1 h2
    rw [sub_mul, mul_sub]
    linear_combination (norm := module) h1 - h2
  · have h1 := diag_rel E hE k l k
    have h2 := diag_rel E hE l l k
    simp [hkl, hkl.symm] at h1 h2
    rw [sub_mul, mul_sub]
    linear_combination (norm := module) h1 - h2

lemma main [FiniteDimensional ℂ V] {r n : ℕ} (E : Fin r → Fin n → Fin n → Module.End ℂ V) (ν : Fin r → Fin n → ℤ)
    (v : V) (t : Fin r) (k l : Fin n) (hE : ∀ s, GlRel (E s)) (hC : BlocksCommute E) (hv0 : v ≠ 0)
    (hv : ∀ s m, E s m m v = (ν s m : ℂ) • v) (hkl : k ≠ l) (hle : ν t l ≤ ν t k) :
    ∃ v' : V, v' ≠ 0 ∧ ∀ s m, E s m m v' = ((if s = t then ν s (Equiv.swap k l m) else ν s m : ℤ) : ℂ) • v' := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ν t k - ν t l = (j : ℤ) := ⟨(ν t k - ν t l).toNat, by omega⟩
  obtain ⟨hef, hhe, hhf⟩ := sub_diag_rel (E t) (hE t) k l hkl
  have hhv : (E t k k - E t l l) v = ((j : ℤ) : ℂ) • v := by
    rw [LinearMap.sub_apply, hv, hv, ← sub_smul, ← hj]
    push_cast
    rfl
  refine ⟨(E t l k ^ j) v, ?_, ?_⟩
  · intro h0
    obtain ⟨p, hp⟩ := e_nilp (E t k l) (E t k k - E t l l) hhe _ v hhv
    exact lt_irrefl _ (wt_lt _ _ _ hef hhe hhf p j (j : ℤ) v hv0 hhv hp h0)
  · intro s m
    by_cases hs : s = t
    · subst hs
      rw [pow_eig (E s m m) (E s l k) _ _ (diag_rel (E s) (hE s) m l k) v (hv s m), if_pos rfl]
      congr 1
      have hjc : (ν s k : ℂ) - (ν s l : ℂ) = (j : ℂ) := by exact_mod_cast hj
      rcases eq_or_ne m k with h1 | h1
      · subst h1; simp [hkl, ← hjc]
      · rcases eq_or_ne m l with h2 | h2
        · subst h2; simp [h1, ← hjc]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [if_neg hs, pow_eig (E s m m) (E t l k) _ 0 ?_ v (hv s m)]
      · simp
      · rw [zero_smul, sub_eq_zero]
        exact hC s t hs m m l k

end ArtinAllFieldsLemmas.KostantWeightPermutation

namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

theorem kosWtPermJ_holds : ArtinAllFieldsProofs.P3_11.KosWtPermJ := by
  unfold ArtinAllFieldsProofs.P3_11.KosWtPermJ
  intro V _ _ _ r n E ν v t k l hE hC hv0 hv
  rcases eq_or_ne k l with h | h
  · subst h
    exact ⟨v, hv0, fun s m => by simpa using hv s m⟩
  rcases le_total (ν t l) (ν t k) with hle | hle
  · exact ArtinAllFieldsLemmas.KostantWeightPermutation.main E ν v t k l hE hC hv0 hv h hle
  · rw [Equiv.swap_comm]
    exact ArtinAllFieldsLemmas.KostantWeightPermutation.main E ν v t l k hE hC hv0 hv h.symm hle

end ArtinAllFieldsProofs.P3_11
