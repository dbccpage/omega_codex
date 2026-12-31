import Gln.ArtinConjecture.AllFields.Chains.Cuts.Collar
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Main
noncomputable section
open NumberField
namespace ArtinAllFields.Ch.Cut
variable {K 𝒜 : Type} [Field K] [NumberField K] {N m i : ℕ} [NeZero N] [NeZero m] {Δ : Subgroup (GeneralLinearOver K N)} {F : CoordSubspace K N}
  {α : GeneralLinearOver K N →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List (FibreVertex₂ K N) → ℤ} {c : List (FibreVertex₂ K N) → ℤ}

theorem hermitianConeDim_sub_one_add_one : dimX K N - 1 + 1 = dimX K N := Nat.sub_one_add_one (by simp [dimX, NeZero.ne N])

variable [IsTotallyComplex K]

theorem isDual_cut (neat : IsNeat Δ) (h : (fib K N m).IsDual Δ (dimX K N) c) (F : CoordSubspace K N) (lo : 0 < i) (hi : i < m) :
    (cut m F i).IsDual (Δ.subgroupOf (par F)) (dimX K N) ((cut m F i).keep c) := by
  obtain ⟨c', h', k⟩ := PD.exists_dual m neat
  obtain ⟨u, w, pw, e⟩ := exists_mul valid_fib h h'.toIsPer h'.closed
  have bk {n c t} (p : (fib K N m).IsPer Δ n c) (b : ¬ (cut m F i).bd t) : bdry ((cut m F i).keep c) t = bdry c t :=
    bdry_keep valid_cut b fun u _ b o => eq_zero_of_isPeriodic_of_not_admissible p (o <| cut_admissible_of_not_boundary lo hi u · b)
  refine isDual_of_dvd valid_cut (k F i lo hi) (per_cut h.toIsPer F i) (fun t n b => (bk h.toIsPer b).trans (h.closed t n (mt (cut_bd lo hi t) b)))
    u (per_cut pw F i) fun t ⟨n, o, b⟩ => ?_
  rw [bk pw b, Fib.keep, Fib.keep, if_pos ⟨o, b⟩, if_pos ⟨o, b⟩, e, Fn.del_eq n (mt (cut_bd lo hi t) b)]

theorem isDual_face (neat : IsNeat Δ) (h : (fib K N m).IsDual Δ (dimX K N) c) (e : i = 0 ∧ F ≠ ⊥ ∨ i = m ∧ F ≠ ⊤) :
    (cut m F i).IsDual (Δ.subgroupOf (par F)) (dimX K N - 1) ((cut m F i).keep (bdry c)) := by
  obtain ⟨c', h', k⟩ := PD.exists_dual (m + 1) neat
  have m0 := NeZero.ne m
  rw [← hermitianConeDim_sub_one_add_one] at h h' k
  rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact (collar_lo m0 e).isDual (face_cut m0 (.inl ⟨rfl, e⟩)) valid_fib valid_fib h h' (k F _ (by omega) (by omega))
  · exact (collar_hi m0 e).isDual (face_cut m0 (.inr ⟨rfl, e⟩)) valid_fib valid_fib h h' (k F _ (by omega) (by omega))

variable (neat : ∀ a ∈ good, IsNeat (stab α [a]))
include neat

theorem isFund_cut (h : (fib K N m).IsFund (dimX K N) α good f) (F : CoordSubspace K N) (lo : 0 < i) (hi : i < m) :
    (cut m F i).IsFund (dimX K N) (α.comp (par F).subtype) good fun a => (cut m F i).keep (f a) :=
  ⟨piece_cut.isFam_keep h.toIsFam (cut_admissible_of_not_boundary lo hi) (cut_bd lo hi), fun a g => isDual_cut (neat a g) (h.dual a g) F lo hi⟩

theorem isFund_face (h : (fib K N m).IsFund (dimX K N) α good f) (e : i = 0 ∧ F ≠ ⊥ ∨ i = m ∧ F ≠ ⊤) :
    (cut m F i).IsFund (dimX K N - 1) (α.comp (par F).subtype) good fun a => (-1) ^ (a.length + 1) • (cut m F i).keep (bdry (f a)) := by
  refine ⟨(face_cut (NeZero.ne m) e).isFam (by rw [hermitianConeDim_sub_one_add_one]; exact h.toIsFam), fun a g => ?_⟩
  rw [show (-1) ^ ([a].length + 1) = 1 by simp, one_smul]
  exact isDual_face (neat a g) (h.dual a g) e

theorem isFund_tits (h : (fib K N 1).IsFund (dimX K N) α good f) : (tits K N).IsFund (dimX K N - 1) α good fun a =>
    (tits K N).keep (push toB ((-1) ^ (a.length + 1) • (cut 1 ⊤ 0).keep (bdry (f a)))) :=
  equi_cut_one_top_tits.isFund (isFund_face neat h (.inl ⟨rfl, top_ne_bot⟩))

end ArtinAllFields.Ch.Cut
