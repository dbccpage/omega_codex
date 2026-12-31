import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.VanishingPattern
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.ContinuousSection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

abbrev Pos (n : ℕ) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) : Type :=
  {x : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z x.1 x.2.1 x.2.2}

variable {B T : Type} [CommRing B] [CommRing T] {𝔠 : Cond F} {Z : WildPrime F → Set ℕ}

open Classical in
def ent (Pc : Loc F n B) (ℓ : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B) (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)) : B :=
  if h : FreeErased 𝔠 Z v i k then ℓ ⟨(v, i, k), h⟩ g else (Pc.c v g).y i k

open Classical in
def mat (Pc : Loc F n B) (ℓ : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B) (v : WildPrime F) (g : Dec v.1) : Mat n B :=
  .of fun i k => if Sec 𝔠 v i k then ent Pc ℓ v g (lo i) (lo k) else ent Pc ℓ v g i k

def cand (Pc : Loc F n B) (ℓ : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B) : Loc F n B :=
  ⟨Pc.toPar, Pc.t, fun v g => ⟨mat Pc ℓ v g, (Pc.c v g).e⟩⟩

def bad (Pc : Loc F n B) (ℓ : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B) (v : WildPrime F) (g h : Dec v.1) : Mat n B :=
  triangularAlgebraMul Pc.t (mat Pc ℓ v g) (mat Pc ℓ v h) - mat Pc ℓ v (g * h)

theorem not_btw {up : Bool} {i m k : Fin (n + 1)} (ho : ¬ Out up i k) (h : ¬ (i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i)) :
    Out up i m ∨ Out up m k := by
  cases up <;> simp only [Out, Fin.lt_def, Fin.le_def, if_true, if_false, Bool.false_eq_true] at ho h ⊢ <;> omega

theorem across_btw {S : Set ℕ} {i m k : ℕ} (h : i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i) :
    (Across S i m → Across S i k) ∧ (Across S m k → Across S i k) := by
  constructor <;> rintro ⟨j, hj, e⟩ <;> exact ⟨j, hj, by omega⟩

theorem det_of_charpoly {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {A C : Matrix ι ι R}
    (h : A.charpoly = C.charpoly) : A.det = C.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h, ← Matrix.det_eq_sign_charpoly_coeff]

variable (O : Type) [CommRing O] [IsScal p O] [Algebra O B] [Algebra O T]

structure Base (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (f : B →+* T) (Pc : Loc F n B) (P : Loc F n T) : Prop where
  odd : ∀ v ∈ 𝔠.tie, Odd n
  sym : Sym (n := n) 𝔠
  hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ
  surj : Function.Surjective f
  small : ∀ a : B, ¬ IsUnit a → ∀ x, f x = 0 → a * x = 0
  baseCandidateIsLoc : IsLoc Pc
  loc : IsLoc P
  equation_eq_zero₂ : ∀ r, ({ 𝔠 with cut := 𝔠.cut ⊔ Z } : Cond F).Eqn O Pc r → r = 0
  eqn : ∀ r, 𝔠.Eqn O P r → r = 0
  t : ∀ j, f (Pc.t j) = P.t j
  e : ∀ v g j, f ((Pc.c v g).e j) = (P.c v g).e j
  y : ∀ v g i k, ¬ Across (Z v) i.1 k.1 → f ((Pc.c v g).y i k) = (P.c v g).y i k

variable {O} {f : B →+* T} {Pc : Loc F n B} {P : Loc F n T} (H : Base O 𝔠 Z f Pc P)
  {ℓ : ∀ x : Pos n 𝔠 Z, Dec x.1.1.1 → B}

omit [CommRing B] in
theorem ent_free {x : Pos n 𝔠 Z} (g : Dec x.1.1.1) : mat Pc ℓ x.1.1 g x.1.2.1 x.1.2.2 = ℓ x g := by
  obtain ⟨⟨v, i, k⟩, hx⟩ := x
  simp only [mat, Matrix.of_apply]
  rw [if_neg, ent, dif_pos hx]
  rintro ⟨t, hi, hk⟩
  have : i.1 ≤ n / 2 ∧ k.1 ≤ n / 2 := hx.2.2.2.2 t
  omega

section basic
include H

theorem Base.c_nil {v : WildPrime F} {i k : Fin (n + 1)} (h : Nil 𝔠 v i k) (g) : (Pc.c v g).y i k = 0 := by
  rcases h with h | h | ⟨t, h⟩
  · obtain ⟨j, hj, e⟩ := h
    exact H.equation_eq_zero₂ _ (.cut v g i k ⟨j, .inl hj, e⟩)
  · exact H.equation_eq_zero₂ _ (.tri v g i k h)
  · exact H.equation_eq_zero₂ _ (.half v g i k t h)

theorem Base.c_erased {v : WildPrime F} {i k : Fin (n + 1)} (h : Across (Z v) i k) (g) : (Pc.c v g).y i k = 0 := by
  obtain ⟨j, hj, e⟩ := h
  exact H.equation_eq_zero₂ _ (.cut v g i k ⟨j, .inr hj, e⟩)

theorem Base.nil' {v : WildPrime F} {i k : Fin (n + 1)} (h : Nil 𝔠 v i k) (g) : (P.c v g).y i k = 0 := by
  rcases h with h | h | ⟨t, h⟩
  · exact H.eqn _ (.cut v g i k h)
  · exact H.eqn _ (.tri v g i k h)
  · exact H.eqn _ (.half v g i k t h)

theorem Base.two {v : WildPrime F} (t : v ∈ 𝔠.tie) : n = 2 * (n / 2) + 1 := by
  obtain ⟨m, rfl⟩ := H.odd v t; omega

theorem Base.sec_aux {v : WildPrime F} {i : Fin (n + 1)} (t : v ∈ 𝔠.tie) (hi : n / 2 < i.1) :
    ∃ i' : Fin (n / 2 + 1), (sh 0 i' : Fin (n + 1)) = lo i ∧ (sh (n / 2 + 1) i' : Fin (n + 1)) = i := by
  have := H.two t
  have := i.2
  refine ⟨⟨i.1 - (n / 2 + 1), by omega⟩, ?_, ?_⟩ <;> apply Fin.ext <;> simp only [sh, Fin.ofNat, lo_val]
  · exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  · exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)

theorem Base.c_twin {v : WildPrime F} {i k : Fin (n + 1)} (h : Sec 𝔠 v i k) (g) :
    (Pc.c v g).y i k = (Pc.c v g).y (lo i) (lo k) := by
  obtain ⟨t, hi, hk⟩ := h
  obtain ⟨i', a, b⟩ := H.sec_aux t hi
  obtain ⟨k', c, d⟩ := H.sec_aux t hk
  have := H.equation_eq_zero₂ _ (.tie v g i' k' t)
  rw [a, b, c, d] at this
  exact (sub_eq_zero.1 this).symm

theorem Base.twin' {v : WildPrime F} {i k : Fin (n + 1)} (h : Sec 𝔠 v i k) (g) :
    (P.c v g).y i k = (P.c v g).y (lo i) (lo k) := by
  obtain ⟨t, hi, hk⟩ := h
  obtain ⟨i', a, b⟩ := H.sec_aux t hi
  obtain ⟨k', c, d⟩ := H.sec_aux t hk
  have := H.eqn _ (.tie v g i' k' t)
  rw [a, b, c, d] at this
  exact (sub_eq_zero.1 this).symm

theorem Base.mat_keep {v : WildPrime F} {i k : Fin (n + 1)} (h : ¬ Across (Z v) i k) (g) :
    mat Pc ℓ v g i k = (Pc.c v g).y i k := by
  simp only [mat, Matrix.of_apply]
  split_ifs with s
  · rw [ent, dif_neg, ← H.c_twin s]
    exact fun x => h ((across_lo (H.hZ v s.1) s.2.1 s.2.2).1 x.2.1)
  · exact dif_neg fun x => h x.2.1

theorem Base.mat_nil {v : WildPrime F} {i k : Fin (n + 1)} (h : Nil 𝔠 v i k) (g) : mat Pc ℓ v g i k = 0 := by
  simp only [mat, Matrix.of_apply]
  split_ifs with s
  · rw [ent, dif_neg fun x => not_nil_of_free x (nil_lo H.sym s h), H.c_nil (nil_lo H.sym s h)]
  · rw [ent, dif_neg fun x => not_nil_of_free x h, H.c_nil h]

theorem Base.mat_out (v : WildPrime F) (g) (i k : Fin (n + 1)) (h : Out (up v.1) i k) : mat Pc ℓ v g i k = 0 :=
  H.mat_nil (.inr (.inl h)) g

theorem Base.mat_diag (v : WildPrime F) (g) (i : Fin (n + 1)) : mat Pc ℓ v g i i = (Pc.c v g).y i i :=
  H.mat_keep (not_across_self _ _) g

theorem Base.f_mat (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (v : WildPrime F) (g) (i k : Fin (n + 1)) :
    f (mat Pc ℓ v g i k) = (P.c v g).y i k := by
  have main (i k : Fin (n + 1)) (hs : ¬ Sec 𝔠 v i k) : f (mat Pc ℓ v g i k) = (P.c v g).y i k := by
    by_cases hA : Across (Z v) i.1 k.1
    · rcases free_or_nil hA hs with h | h
      · rw [ent_free (x := ⟨(v, i, k), h⟩)]; exact hℓ ⟨(v, i, k), h⟩ g
      · rw [H.mat_nil h, map_zero, H.nil' h]
    · rw [H.mat_keep hA, H.y v g i k hA]
  by_cases s : Sec 𝔠 v i k
  · rw [H.twin' s, ← main _ _ (not_sec_lo i k)]
    simp only [mat, Matrix.of_apply, if_pos s, if_neg (not_sec_lo i k)]
  · exact main i k s

theorem Base.mat_tri (v : WildPrime F) (g) : mat Pc ℓ v g ∈ tri n B (up v.1) := mem_tri fun i k h => H.mat_out v g i k h

theorem Base.c_tri (v : WildPrime F) (g) : (Pc.c v g).y ∈ tri n B (up v.1) :=
  mem_tri fun _ _ h => H.c_nil (.inr (.inl h)) g

theorem Base.bad_apply (v : WildPrime F) (g h) (i k : Fin (n + 1)) :
    bad Pc ℓ v g h i k = (∑ m, mat Pc ℓ v g i m * mat Pc ℓ v h m k) - mat Pc ℓ v (g * h) i k := by
  rw [bad, triangularAlgebraMul_eq_mul_of_triangular _ (H.mat_tri v g) (H.mat_tri v h), Matrix.sub_apply, Matrix.mul_apply]

theorem Base.c_mul (v : WildPrime F) (g h) (i k : Fin (n + 1)) :
    (Pc.c v (g * h)).y i k = ∑ m, (Pc.c v g).y i m * (Pc.c v h).y m k := by
  rw [(H.baseCandidateIsLoc.comp v).mul, groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (H.c_tri v g) (H.c_tri v h), Matrix.mul_apply]

theorem Base.bad_nil {v : WildPrime F} {i k : Fin (n + 1)} (hn : Nil 𝔠 v i k) (g h) : bad Pc ℓ v g h i k = 0 := by
  rw [H.bad_apply, H.mat_nil hn, sub_zero]
  exact Finset.sum_eq_zero fun m _ => (nil_split hn m).elim
    (fun a => by rw [H.mat_nil a, zero_mul]) fun a => by rw [H.mat_nil a, mul_zero]

theorem Base.bad_keep {v : WildPrime F} {i k : Fin (n + 1)} (hA : ¬ Across (Z v) i k) (g h) : bad Pc ℓ v g h i k = 0 := by
  by_cases hn : Nil 𝔠 v i k
  · exact H.bad_nil hn g h
  rw [H.bad_apply, H.mat_keep hA, H.c_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ => sub_eq_zero.2 ?_
  by_cases b : i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i
  · have hb := across_btw (S := Z v) (i := i.1) (m := m.1) (k := k.1) b
    rw [H.mat_keep fun x => hA (hb.1 x), H.mat_keep fun x => hA (hb.2 x)]
  · rcases not_btw (fun x => hn (.inr (.inl x))) b with o | o
    · rw [H.mat_out v g i m o, H.c_nil (.inr (.inl o)), zero_mul, zero_mul]
    · rw [H.mat_out v h m k o, H.c_nil (.inr (.inl o)), mul_zero, mul_zero]

theorem Base.bad_twin {v : WildPrime F} {i k : Fin (n + 1)} (s : Sec 𝔠 v i k) (g h) :
    bad Pc ℓ v g h i k = bad Pc ℓ v g h (lo i) (lo k) := by
  obtain ⟨t, hi, hk⟩ := s
  have two := H.two t
  have tw (g) (a b : Fin (n + 1)) (ha : n / 2 < a.1) (hb : n / 2 < b.1) :
      mat Pc ℓ v g a b = mat Pc ℓ v g (lo a) (lo b) := by
    simp only [mat, Matrix.of_apply, if_pos (show Sec 𝔠 v a b from ⟨t, ha, hb⟩), if_neg (not_sec_lo a b)]
  rw [H.bad_apply, H.bad_apply, tw _ i k hi hk]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun m : Fin (n + 1) => n / 2 < m.1),
    ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun m : Fin (n + 1) => m.1 ≤ n / 2)
      (f := fun m => mat Pc ℓ v g (lo i) m * mat Pc ℓ v h m (lo k))]
  · refine Finset.sum_bij' (fun m _ => lo m) (fun m hm => ⟨m.1 + (n / 2 + 1), ?_⟩) (fun m _ => ?_) (fun m _ => ?_)
      (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_
    · have := (Finset.mem_filter.1 hm).2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lo_le m
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have := (Finset.mem_filter.1 hm).2; apply Fin.ext; simp only [lo_val]; omega
    · apply Fin.ext; simp only [lo_val]; omega
    · have := (Finset.mem_filter.1 hm).2
      rw [tw g i m hi this, tw h m k this hk]
  · intro m _ ne
    by_contra c
    refine ne ?_
    rw [H.mat_nil (nil_mid t (.inr ⟨lo_le i, by omega⟩)), zero_mul]
  · intro m _ ne
    by_contra c
    refine ne ?_
    rw [H.mat_nil (nil_mid t (.inl ⟨hi, by omega⟩)), zero_mul]

theorem Base.bad_mem {U : Ideal B} (hU : ∀ (x : Pos n 𝔠 Z) g h, bad Pc ℓ x.1.1 g h x.1.2.1 x.1.2.2 ∈ U)
    (v : WildPrime F) (g h) (i k : Fin (n + 1)) : bad Pc ℓ v g h i k ∈ U := by
  have main (i k : Fin (n + 1)) (hs : ¬ Sec 𝔠 v i k) : bad Pc ℓ v g h i k ∈ U := by
    by_cases hA : Across (Z v) i.1 k.1
    · rcases free_or_nil hA hs with x | x
      · exact hU ⟨(v, i, k), x⟩ g h
      · rw [H.bad_nil x]; exact U.zero_mem
    · rw [H.bad_keep hA]; exact U.zero_mem
  by_cases s : Sec 𝔠 v i k
  · rw [H.bad_twin s]; exact main _ _ (not_sec_lo i k)
  · exact main i k s

end basic

end ArtinAllFieldsProofs.CandidateLiftErased
