import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.SpanOfThreeLetters
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.MinorsAndRank

namespace PadicSections
namespace B
namespace NormalFormDeepening

def MulVecOnLetters {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (M : Λ.E → Λ.E → ℤ) (u : Fin 3 → ℤ) (e : Λ.E) : ℤ :=
  ∑ l, u l * M e (Λ.x l)

theorem Vf_add_vector {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (M : Λ.E → Λ.E → ℤ) (u u' : Fin 3 → ℤ) (e : Λ.E) :
    MulVecOnLetters Λ M (u + u') e = MulVecOnLetters Λ M u e + MulVecOnLetters Λ M u' e := by
  simp only [MulVecOnLetters, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Vf_eq_sum_single {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (M : Λ.E → Λ.E → ℤ) (u : Fin 3 → ℤ) (e : Λ.E) :
    MulVecOnLetters Λ M u e = ∑ l, u l * MulVecOnLetters Λ M (Pi.single l 1) e := by
  simp only [MulVecOnLetters]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · simp

section G
variable {p w₁ r v j : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {Φ : WordSymbolFiltration Λ r F}
  {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

def MatG (s : PencilAction Φ δ v j G α) (g : G) (e e' : Λ.E) : ℤ := ∑ k, s.a g k * δ.A k e e'

def Trk (s : PencilAction Φ δ v j G α) (TT : G → Λ.E → ℤ) (g : G) (U : Fin 3 → ℤ)
    (M : Λ.E → Λ.E → ℤ) (T : Λ.E → ℤ) : Prop :=
  (∀ l, (p : ℤ) ^ r ∣ s.u g l - U l) ∧ (∀ e e', (p : ℤ) ^ r ∣ MatG s g e e' - M e e') ∧
    ∀ e, (p : ℤ) ^ r ∣ TT g e - T e

variable (s : PencilAction Φ δ v j G α) (TT : G → Λ.E → ℤ)
  (hadd : ∀ g h e, (p : ℤ) ^ r ∣ TT (g * h) e - TT g e - TT h e)
include hadd

omit hadd in
theorem hasClass_self (g : G) : Trk s TT g (s.u g) (MatG s g) (TT g) :=
  ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩

theorem hasClass_mul {g h : G} {U U' M M' T T'} (hg : Trk s TT g U M T) (hh : Trk s TT h U' M' T') :
    Trk s TT (g * h) (U + U') (M + M') (T + T') := by
  refine ⟨fun l => ?_, fun e e' => ?_, fun e => ?_⟩
  · have := dvd_add (dvd_add (s.u_mul g h l) (hg.1 l)) (hh.1 l)
    rw [Pi.add_apply]
    have e1 : s.u (g * h) l - s.u g l - s.u h l + (s.u g l - U l) + (s.u h l - U' l) =
      s.u (g * h) l - (U l + U' l) := by ring
    rwa [e1] at this
  · have := dvd_add (dvd_add (s.a_mul g h e e') (hg.2.1 e e')) (hh.2.1 e e')
    rw [Pi.add_apply, Pi.add_apply]
    have e1 : ∑ k, (s.a (g * h) k - s.a g k - s.a h k) * δ.A k e e' + (MatG s g e e' - M e e') +
      (MatG s h e e' - M' e e') = MatG s (g * h) e e' - (M e e' + M' e e') := by
      simp only [MatG, sub_mul, Finset.sum_sub_distrib]; ring
    rwa [e1] at this
  · have := dvd_add (dvd_add (hadd g h e) (hg.2.2 e)) (hh.2.2 e)
    rw [Pi.add_apply]
    have e1 : TT (g * h) e - TT g e - TT h e + (TT g e - T e) + (TT h e - T' e) =
      TT (g * h) e - (T e + T' e) := by ring
    rwa [e1] at this

theorem tracksClass_one : Trk s TT 1 0 0 0 := by
  refine ⟨fun l => ?_, fun e e' => ?_, fun e => ?_⟩
  · have := s.u_mul 1 1 l; rw [mul_one] at this
    simpa using (dvd_neg).2 this
  · have := s.a_mul 1 1 e e'; rw [mul_one] at this
    have e1 : ∑ k, (s.a 1 k - s.a 1 k - s.a 1 k) * δ.A k e e' = -MatG s 1 e e' := by
      simp [MatG, Finset.sum_neg_distrib]
    rw [e1] at this
    simpa using (dvd_neg).2 this
  · have := hadd 1 1 e; rw [mul_one] at this
    simpa using (dvd_neg).2 this

theorem hasClass_pow₂ {h : G} {U M T} (hh : Trk s TT h U M T) (n : ℕ) :
    Trk s TT (h ^ n) ((n : ℤ) • U) ((n : ℤ) • M) ((n : ℤ) • T) := by
  induction n with
  | zero => simpa using tracksClass_one s TT hadd
  | succ n ih =>
    rw [pow_succ]
    have := hasClass_mul s TT hadd ih hh
    have e1 : ((n + 1 : ℕ) : ℤ) • U = (n : ℤ) • U + U := by push_cast; rw [add_smul, one_smul]
    have e2 : ((n + 1 : ℕ) : ℤ) • M = (n : ℤ) • M + M := by push_cast; rw [add_smul, one_smul]
    have e3 : ((n + 1 : ℕ) : ℤ) • T = (n : ℤ) • T + T := by push_cast; rw [add_smul, one_smul]
    rw [e1, e2, e3]; exact this


omit hadd in
theorem hasClass_congr {g : G} {U U' M M' T T'} (h : Trk s TT g U M T) (h1 : U = U') (h2 : M = M')
    (h3 : T = T') : Trk s TT g U' M' T' := by
  subst h1 h2 h3; exact h

omit hadd in
theorem exists_trk_pencil_combination (U : Fin 3 → ℤ) (c d : ℤ) :
    ∃ g, Trk s TT g U (fun e e' => c * δ.A 0 e e' + d * δ.A 1 e e') (TT g) := by
  obtain ⟨g, h1, h2⟩ := s.onto U ![c, d]
  refine ⟨g, h1, fun e e' => ?_, fun _ => by simp⟩
  have := h2 e e'
  have e1 : ∑ k, (s.a g k - ![c, d] k) * δ.A k e e' =
      MatG s g e e' - (c * δ.A 0 e e' + d * δ.A 1 e e') := by
    simp only [MatG, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rwa [e1] at this

omit hadd in
theorem letterMatrix_eq_add (g : G) : MatG s g = fun e e' => s.a g 0 * δ.A 0 e e' + s.a g 1 * δ.A 1 e e' := by
  funext e e'; simp [MatG, Fin.sum_univ_two]

omit hadd in
theorem Vf_MatG_eq_add_Au (g : G) (u : Fin 3 → ℤ) (e : Λ.E) : MulVecOnLetters Λ (MatG s g) u e =
    s.a g 0 * LetterImage Λ.x (δ.A 0) u e + s.a g 1 * LetterImage Λ.x (δ.A 1) u e := by
  simp only [MulVecOnLetters, MatG, LetterImage, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_; ring

omit hadd in
theorem pow_dvd_Vf_sub_Vf {g : G} {U M} (hU : ∀ l, (p : ℤ) ^ r ∣ s.u g l - U l)
    (hM : ∀ e e', (p : ℤ) ^ r ∣ MatG s g e e' - M e e') (e : Λ.E) :
    (p : ℤ) ^ r ∣ MulVecOnLetters Λ (MatG s g) (s.u g) e - MulVecOnLetters Λ M U e := by
  simp only [MulVecOnLetters, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ => ?_
  have e1 : s.u g l * MatG s g e (Λ.x l) - U l * M e (Λ.x l) =
      (s.u g l - U l) * MatG s g e (Λ.x l) + U l * (MatG s g e (Λ.x l) - M e (Λ.x l)) := by ring
  rw [e1]
  exact dvd_add (dvd_mul_of_dvd_left (hU l) _) (dvd_mul_of_dvd_right (hM e (Λ.x l)) _)

omit hadd in
theorem Au_eq_zero_of_wt_ne (k : Fin 2) (u : Fin 3 → ℤ) (e : Λ.E) (he : Λ.wt e ≠ w₁) :
    LetterImage Λ.x (δ.A k) u e = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : δ.A k e (Λ.x l) = 0
  · simp [h]
  · exact absurd ((δ.A_wt k (Λ.x l) e h).trans (Λ.x_wt l)) he

omit hadd in
theorem prim_of [Fact p.Prime] (hr : 1 ≤ r) {g : G} {U : Fin 3 → ℤ}
    (hU : ∀ l, (p : ℤ) ^ r ∣ s.u g l - U l) (k : Fin 3) (hk : ¬ (p : ℤ) ∣ U k) :
    Prim p (s.u g) := by
  refine ⟨k, fun h => hk ?_⟩
  have h1 : (p : ℤ) ∣ s.u g k - U k := (dvd_pow_self _ (by omega)).trans (hU k)
  have := dvd_sub h h1
  simpa using this

omit hadd in
theorem read_a0 [Fact p.Prime] {i i₁ : ℕ} (hδ : CConst δ i i₁) (hir : i + 1 ≤ r) {g : G} {c d : ℤ}
    (h : ∀ e e', (p : ℤ) ^ r ∣ MatG s g e e' - (c * δ.A 0 e e' + d * δ.A 1 e e')) :
    (p : ℤ) ∣ s.a g 0 - c := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => hpz.not_isUnit (isUnit_of_dvd_one h)
  obtain ⟨e, he⟩ := hδ.A0 (Pi.single 0 1) ⟨0, by simpa using hp1⟩
  have hA : LetterImage Λ.x (δ.A 0) (Pi.single 0 1) e = δ.A 0 e (Λ.x 0) := by
    simp [LetterImage, Pi.single_apply]
  rw [hA] at he
  by_contra hne
  apply he
  refine hpz.pow_dvd_of_dvd_mul_left (i + 1) hne ?_
  have h2 := (pow_dvd_pow (p : ℤ) hir).trans (h e (Λ.x 0))
  rw [letterMatrix_eq_add s g] at h2
  have h3 := dvd_mul_of_dvd_right (hδ.A1 e (Λ.x 0)) (s.a g 1 - d)
  have := dvd_sub h2 h3
  have e1 : s.a g 0 * δ.A 0 e (Λ.x 0) + s.a g 1 * δ.A 1 e (Λ.x 0) -
      (c * δ.A 0 e (Λ.x 0) + d * δ.A 1 e (Λ.x 0)) - (s.a g 1 - d) * δ.A 1 e (Λ.x 0) =
      (s.a g 0 - c) * δ.A 0 e (Λ.x 0) := by ring
  rwa [e1] at this

end G

end NormalFormDeepening
end B
end PadicSections
