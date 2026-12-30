import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.ContinuousSection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.ErasingMap
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.CandidateLiftErased

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n b : ℕ}

variable (D n b) in
abbrev Pos : Type :=
  {x : WildPrime D.K × Fin (n + 1) × Fin (n + 1) // FreeErased (blk D b) (Zer D b) x.1 x.2.1 x.2.2}

theorem free_iff {v : WildPrime D.K} {i k : Fin (n + 1)} :
    FreeErased (blk D b) (Zer D b) v i k ↔ i ≠ k ∧ Across (Zer D b v) i k ∧ ¬ Out (up v.1) i k := by
  constructor
  · rintro ⟨a, c, -, d, -⟩; exact ⟨a, c, d⟩
  · rintro ⟨a, c, d⟩
    refine ⟨a, c, fun ⟨j, hj, _⟩ => ?_, d, fun ht => ?_⟩
    · simp [ArtinAllFields.EF.RankInduction₂.blk] at hj
    · simp [ArtinAllFields.EF.RankInduction₂.blk] at ht

theorem free_or_out {v : WildPrime D.K} {i k : Fin (n + 1)} (hA : Across (Zer D b v) i k) :
    FreeErased (blk D b) (Zer D b) v i k ∨ Out (up v.1) i k := by
  by_cases o : Out (up v.1) i k
  · exact .inr o
  · refine .inl (free_iff.2 ⟨fun e => ?_, hA, o⟩)
    subst e; exact not_across_self' _ _ hA

theorem lo_of_out {Z : Set ℕ} {up : Bool} {i k : Fin (n + 1)} (o : Out up i k) (a : Across Z i k) :
    Lo up (bi Z i) (bi Z k) := by
  have ne := (across_iff_ne Z i k).1 a
  rw [out_iff] at o
  cases up <;> simp only [Lo, Bool.false_eq_true, ↓reduceIte] at o ⊢
  · have := bi_mono Z (i := i.1) (k := k.1) (by omega); omega
  · have := bi_mono Z (i := k.1) (k := i.1) (by omega); omega

variable {B T : Type} [CommRing B] [CommRing T]

open Classical in
def mat (Pc : Loc D.K n B) (ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B) (v : WildPrime D.K) (g : Dec v.1) : Mat n B :=
  .of fun i k => if h : FreeErased (blk D b) (Zer D b) v i k then ℓ ⟨(v, i, k), h⟩ g else (Pc.c v g).y i k

def cand (Pc : Loc D.K n B) (ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B) : Loc D.K n B :=
  ⟨Pc.toPar, Pc.t, fun v g => ⟨mat Pc ℓ v g, (Pc.c v g).e⟩⟩

def bad (Pc : Loc D.K n B) (ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B) (v : WildPrime D.K) (g h : Dec v.1) : Mat n B :=
  triangularAlgebraMul Pc.t (mat Pc ℓ v g) (mat Pc ℓ v h) - mat Pc ℓ v (g * h)

variable (D n b) in
structure BlockCandidateLiftData (f : B →+* T) (Pc : Loc D.K n B) (P : Loc D.K n T) : Prop where
  surj : Function.Surjective f
  small : ∀ a : B, ¬ IsUnit a → ∀ x, f x = 0 → a * x = 0
  candidateIsLoc : IsLoc Pc
  loc : IsLoc P
  ce : ∀ v g (i k : Fin (n + 1)), Across (Zer D b v) i k → (Pc.c v g).y i k = 0
  pz : ∀ v g (i k : Fin (n + 1)), Out (up v.1) i k → Across (Zer D b v) i k → (P.c v g).y i k = 0
  equation_eq_zero₂ : ∀ r, BlockTri D b Pc r → r = 0
  t : ∀ j, f (Pc.t j) = P.t j
  e : ∀ v g j, f ((Pc.c v g).e j) = (P.c v g).e j
  y : ∀ v g (i k : Fin (n + 1)), ¬ Across (Zer D b v) i.1 k.1 → f ((Pc.c v g).y i k) = (P.c v g).y i k

variable {f : B →+* T} {Pc : Loc D.K n B} {P : Loc D.K n T} (H : BlockCandidateLiftData D n b f Pc P)
  {ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B}

omit [CommRing B] in
theorem ent_free {x : Pos D n b} (g : Dec x.1.1.1) : mat Pc ℓ x.1.1 g x.1.2.1 x.1.2.2 = ℓ x g := by
  obtain ⟨⟨v, i, k⟩, hx⟩ := x
  simp only [mat, Matrix.of_apply]
  rw [dif_pos hx]

omit [CommRing B] in
theorem mat_keep {v : WildPrime D.K} {i k : Fin (n + 1)} (h : ¬ Across (Zer D b v) i k) (g) :
    mat Pc ℓ v g i k = (Pc.c v g).y i k := by
  simp only [mat, Matrix.of_apply]
  exact dif_neg fun x => h (free_iff.1 x).2.1

section basic
include H

theorem BlockCandidateLiftData.mat_zero {v : WildPrime D.K} {i k : Fin (n + 1)} (o : Out (up v.1) i k) (a : Across (Zer D b v) i k) (g) :
    mat Pc ℓ v g i k = 0 := by
  simp only [mat, Matrix.of_apply]
  rw [dif_neg fun x => (free_iff.1 x).2.2 o]
  exact H.ce v g i k a

theorem BlockCandidateLiftData.mat_diag (v : WildPrime D.K) (g) (i : Fin (n + 1)) : mat Pc ℓ v g i i = (Pc.c v g).y i i :=
  mat_keep (not_across_self' _ _) g

theorem BlockCandidateLiftData.f_mat (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (v : WildPrime D.K) (g) (i k : Fin (n + 1)) :
    f (mat Pc ℓ v g i k) = (P.c v g).y i k := by
  by_cases hA : Across (Zer D b v) i.1 k.1
  · rcases free_or_out hA with h | o
    · rw [ent_free (x := ⟨(v, i, k), h⟩)]; exact hℓ ⟨(v, i, k), h⟩ g
    · rw [H.mat_zero o hA, map_zero, H.pz v g i k o hA]
  · rw [mat_keep hA, H.y v g i k hA]

theorem BlockCandidateLiftData.blockTri_mat (v : WildPrime D.K) (g) : IsTriangularAcrossBlocks (up v.1) (Zer D b v) (mat Pc ℓ v g) := fun _ _ o a => H.mat_zero o a g

theorem BlockCandidateLiftData.blockTri_c (v : WildPrime D.K) (g) : IsTriangularAcrossBlocks (up v.1) (Zer D b v) (Pc.c v g).y := fun i k _ a => H.ce v g i k a

theorem BlockCandidateLiftData.eraseMat_mat (v : WildPrime D.K) (g) : eraseEntriesAcross (Zer D b v) (mat Pc ℓ v g) = eraseEntriesAcross (Zer D b v) (Pc.c v g).y := by
  ext i k
  simp only [eraseEntriesAcross, Matrix.of_apply]
  split_ifs with hA
  · rfl
  · exact mat_keep hA g

theorem BlockCandidateLiftData.c_mul (v : WildPrime D.K) (g h) (i k : Fin (n + 1)) :
    (Pc.c v (g * h)).y i k = ∑ m, cst Pc.t i m k * (Pc.c v g).y i m * (Pc.c v h).y m k := by
  rw [(H.candidateIsLoc.comp v).mul, groupMul_y_eq_algebraMul, orderMul_apply]

theorem BlockCandidateLiftData.bad_apply (v : WildPrime D.K) (g h) (i k : Fin (n + 1)) :
    bad Pc ℓ v g h i k = (∑ m, cst Pc.t i m k * mat Pc ℓ v g i m * mat Pc ℓ v h m k) - mat Pc ℓ v (g * h) i k := by
  rw [bad, Matrix.sub_apply, orderMul_apply]

theorem BlockCandidateLiftData.bad_zero {v : WildPrime D.K} {i k : Fin (n + 1)} (o : Out (up v.1) i k) (a : Across (Zer D b v) i k) (g h) :
    bad Pc ℓ v g h i k = 0 := by
  rw [H.bad_apply, H.mat_zero o a, sub_zero]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases zero_or (H.blockTri_mat (ℓ := ℓ) v g) (H.blockTri_mat (ℓ := ℓ) v h) (lo_of_out o a) m with z | z <;> simp [z]

theorem BlockCandidateLiftData.bad_keep {v : WildPrime D.K} {i k : Fin (n + 1)} (hA : ¬ Across (Zer D b v) i k) (g h) :
    bad Pc ℓ v g h i k = 0 := by
  have e : bi (Zer D b v) i = bi (Zer D b v) k := by
    by_contra c; exact hA ((across_iff_ne _ _ _).2 c)
  rw [H.bad_apply, mat_keep hA, H.c_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ => sub_eq_zero.2 ?_
  by_cases hm : bi (Zer D b v) m = bi (Zer D b v) i
  · have a1 : ¬ Across (Zer D b v) i m := fun a => (across_iff_ne _ _ _).1 a hm.symm
    have a2 : ¬ Across (Zer D b v) m k := fun a => (across_iff_ne _ _ _).1 a (hm.trans e)
    rw [mat_keep a1, mat_keep a2]
  · rcases lo_same (b := up v.1) e hm with l | l
    · rw [(H.blockTri_mat (ℓ := ℓ) v g).zero l, (H.blockTri_c v g).zero l]; simp
    · rw [(H.blockTri_mat (ℓ := ℓ) v h).zero l, (H.blockTri_c v h).zero l]; simp

theorem BlockCandidateLiftData.bad_mem {U : Ideal B} (hU : ∀ (x : Pos D n b) g h, bad Pc ℓ x.1.1 g h x.1.2.1 x.1.2.2 ∈ U)
    (v : WildPrime D.K) (g h) (i k : Fin (n + 1)) : bad Pc ℓ v g h i k ∈ U := by
  by_cases hA : Across (Zer D b v) i.1 k.1
  · rcases free_or_out hA with x | o
    · exact hU ⟨(v, i, k), x⟩ g h
    · rw [H.bad_zero o hA]; exact U.zero_mem
  · rw [H.bad_keep hA]; exact U.zero_mem

end basic

end ArtinAllFieldsProofs.BlockCountTangentBound
