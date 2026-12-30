import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.Shear
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentMeasureDecomposition

def IsUnipotentPosition (N r : ℕ) (i j : Fin N) : Prop := i < j ∧ r ≤ j.val ∧ i.val < N - r
abbrev UnipotentPosition (N r : ℕ) : Type := {p : Fin N × Fin N // IsUnipotentPosition N r p.1 p.2}

section alg
variable {R : Type*} [CommRing R] {N r : ℕ}

def yP (N r : ℕ) (c : UnipotentPosition N r → R) : Matrix (Fin N) (Fin N) R := Matrix.of fun i j =>
  if i = j then 1 else if h : IsUnipotentPosition N r i j then c ⟨(i, j), h⟩ else 0

def HasUnipotentShape (N r : ℕ) (M : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → ¬ IsUnipotentPosition N r i j → M i j = 0

theorem YS_yP (c : UnipotentPosition N r → R) : HasUnipotentShape N r (yP N r c) :=
  ⟨fun i => by simp [yP], fun i j h h' => by simp [yP, h, h']⟩

theorem yP_apply_position (c : UnipotentPosition N r → R) (p : UnipotentPosition N r) : yP N r c p.1.1 p.1.2 = c p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp [yP, h, h.1.ne]

theorem eq_yP_of_YS {M : Matrix (Fin N) (Fin N) R} (h : HasUnipotentShape N r M) : M = yP N r (fun p => M p.1.1 p.1.2) := by
  ext i j
  by_cases e : i = j
  · subst e; simp [yP, h.1]
  · by_cases q : IsUnipotentPosition N r i j
    · simp [yP, e, q]
    · simp [yP, e, q, h.2 i j e q]

theorem eq_or_Yq_of_YS_of_ne_zero {M : Matrix (Fin N) (Fin N) R} (h : HasUnipotentShape N r M) {i l : Fin N} (hne : M i l ≠ 0) :
    i = l ∨ IsUnipotentPosition N r i l := by
  by_contra h'
  rw [not_or] at h'
  exact hne (h.2 i l h'.1 h'.2)

theorem YS_mul_of_YS {M M' : Matrix (Fin N) (Fin N) R} (h : HasUnipotentShape N r M) (h' : HasUnipotentShape N r M') : HasUnipotentShape N r (M * M') := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h.1, h'.1, one_mul]
    · intro l _ hl
      by_contra hz
      rcases eq_or_Yq_of_YS_of_ne_zero h (left_ne_zero_of_mul hz) with e | q
      · exact hl e.symm
      rcases eq_or_Yq_of_YS_of_ne_zero h' (right_ne_zero_of_mul hz) with e | q'
      · exact hl e
      exact absurd (q.1.trans q'.1) (lt_irrefl _)
    · simp
  · intro i j hij hq
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_contra hz
    rcases eq_or_Yq_of_YS_of_ne_zero h (left_ne_zero_of_mul hz) with e | q <;>
      rcases eq_or_Yq_of_YS_of_ne_zero h' (right_ne_zero_of_mul hz) with e' | q'
    · exact hij (e.trans e')
    · subst e; exact hq q'
    · subst e'; exact hq q
    · exact hq ⟨q.1.trans q'.1, by have := q'.2.1; have := q'.1; have : l.val < j.val := this; omega, q.2.2⟩

def mulC (a b : UnipotentPosition N r → R) : UnipotentPosition N r → R := fun p => (yP N r a * yP N r b) p.1.1 p.1.2

theorem yP_mulC_eq_mul (a b : UnipotentPosition N r → R) : yP N r (mulC a b) = yP N r a * yP N r b :=
  (eq_yP_of_YS (YS_mul_of_YS (YS_yP a) (YS_yP b))).symm

theorem eq_of_yP_eq {a b : UnipotentPosition N r → R} (h : yP N r a = yP N r b) : a = b := funext fun p => by
  rw [← yP_apply_position a p, ← yP_apply_position b p, h]

theorem mulC_assoc (a b c : UnipotentPosition N r → R) : mulC (mulC a b) c = mulC a (mulC b c) :=
  eq_of_yP_eq (by rw [yP_mulC_eq_mul, yP_mulC_eq_mul, yP_mulC_eq_mul, yP_mulC_eq_mul, Matrix.mul_assoc])

theorem positionMatrix_zero : yP N r (0 : UnipotentPosition N r → R) = 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp [yP]
  · simp [yP, e, Matrix.one_apply_ne e]

theorem mulC_zero_left (b : UnipotentPosition N r → R) : mulC 0 b = b := eq_of_yP_eq (by rw [yP_mulC_eq_mul, positionMatrix_zero, Matrix.one_mul])

theorem mulC_two (a b : UnipotentPosition N r → R) (p : UnipotentPosition N r)
    (h : ∀ l, l ≠ p.1.1 → l ≠ p.1.2 → yP N r a p.1.1 l * yP N r b l p.1.2 = 0) :
    mulC a b p = b p + a p := by
  have hne : p.1.1 ≠ p.1.2 := p.2.1.ne
  simp only [mulC, Matrix.mul_apply]
  rw [Fintype.sum_eq_add p.1.1 p.1.2 hne fun l hl => h l hl.1 hl.2]
  rw [(YS_yP a).1, (YS_yP b).1, one_mul, mul_one, yP_apply_position, yP_apply_position]

theorem mulC_dep (a b b' : UnipotentPosition N r → R) (p : UnipotentPosition N r) (hb : ∀ q : UnipotentPosition N r, p.1.1.val < q.1.1.val → b q = b' q) :
    mulC a b p - b p = mulC a b' p - b' p := by
  have key : ∀ l, yP N r a p.1.1 l * yP N r b l p.1.2 - (if l = p.1.1 then b p else 0) =
      yP N r a p.1.1 l * yP N r b' l p.1.2 - (if l = p.1.1 then b' p else 0) := fun l => by
    by_cases e : l = p.1.1
    · subst e; simp [(YS_yP a).1, yP_apply_position]
    · simp only [if_neg e, sub_zero]
      by_cases hz : yP N r a p.1.1 l = 0
      · simp [hz]
      rcases eq_or_Yq_of_YS_of_ne_zero (YS_yP a) hz with e' | q
      · exact absurd e'.symm e
      congr 1
      by_cases e2 : l = p.1.2
      · subst e2; simp [(YS_yP b).1, (YS_yP b').1]
      by_cases q2 : IsUnipotentPosition N r l p.1.2
      · simp only [yP, of_apply, if_neg e2, dif_pos q2]
        exact hb ⟨(l, p.1.2), q2⟩ q.1
      · simp [yP, e2, q2]
  have s := congrArg (fun f : Fin N → R => ∑ l, f l) (funext key)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
  simpa [mulC, Matrix.mul_apply] using s

theorem mulC_mem (S : Subring R) {a b : UnipotentPosition N r → R} (ha : ∀ q, a q ∈ S) (hb : ∀ q, b q ∈ S) (p : UnipotentPosition N r) :
    mulC a b p ∈ S := by
  have hy : ∀ (c : UnipotentPosition N r → R), (∀ q, c q ∈ S) → ∀ i j, yP N r c i j ∈ S := fun c hc i j => by
    simp only [yP, of_apply]
    split_ifs
    · exact S.one_mem
    · exact hc _
    · exact S.zero_mem
  simp only [mulC, Matrix.mul_apply]
  exact S.sum_mem fun l _ => S.mul_mem (hy a ha _ _) (hy b hb _ _)

end alg

section meas
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] {N r : ℕ}

theorem continuous_positionMatrix_apply (i j : Fin N) : Continuous fun c : UnipotentPosition N r → A => yP N r c i j := by
  simp only [yP, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem mulC_cont : Continuous fun z : (UnipotentPosition N r → A) × (UnipotentPosition N r → A) => mulC z.1 z.2 :=
  continuous_pi fun p => by
    simp only [mulC, Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ =>
      ((continuous_positionMatrix_apply p.1.1 l).comp continuous_fst).mul ((continuous_positionMatrix_apply l p.1.2).comp continuous_snd)

theorem mulC_meas (a : UnipotentPosition N r → A) : Measurable (mulC a) :=
  (mulC_cont.comp (Continuous.prodMk continuous_const continuous_id)).measurable

variable (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem mulC_mp (a : UnipotentPosition N r → A) : MeasurePreserving (mulC a) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  ArtinGaloisProofs.DiagonalConjugationMeasure.shear_rank μ (fun p : UnipotentPosition N r => p.1.1.val) _ (mulC_meas a) fun p b b' h => mulC_dep a b b' p h

theorem mulC_two_col (a b : UnipotentPosition N r → A) (p : UnipotentPosition N r)
    (ha : ∀ q : UnipotentPosition N r, q.1.1 = p.1.1 → a q ≠ 0 → p.1.2.val ≤ q.1.2.val) : mulC a b p = b p + a p := by
  refine mulC_two a b p fun l hl1 hl2 => ?_
  by_contra hz
  rcases eq_or_Yq_of_YS_of_ne_zero (YS_yP a) (left_ne_zero_of_mul hz) with e | q
  · exact hl1 e.symm
  have h1 := ha ⟨(p.1.1, l), q⟩ rfl (by rw [← yP_apply_position a ⟨(p.1.1, l), q⟩]; exact left_ne_zero_of_mul hz)
  rcases eq_or_Yq_of_YS_of_ne_zero (YS_yP b) (right_ne_zero_of_mul hz) with e | q'
  · exact hl2 e
  have : l.val < p.1.2.val := q'.1
  simp only at h1
  omega

theorem measure_box_inter_rational_translate_eq_zero (S : Subring A) {D : Set A} (hD : IsAddFundamentalDomain S.toAddSubgroup D μ)
    {v : UnipotentPosition N r → A} (hv : ∀ q, v q ∈ S) (h0 : v ≠ 0) :
    (Measure.pi fun _ : UnipotentPosition N r => μ) {c | (∀ q, c q ∈ D) ∧ ∀ q, mulC v c q ∈ D} = 0 := by
  have hne : (Finset.univ.filter fun q : UnipotentPosition N r => v q ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact h0 (funext fun q => by simpa using h (Finset.mem_univ q))
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun q : UnipotentPosition N r => q.1.2.val) hne
  have hp' : v p ≠ 0 := (Finset.mem_filter.1 hp).2
  have key : ∀ c, mulC v c p = c p + v p := fun c =>
    mulC_two_col v c p fun q _ hq => hmin q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
  let g : S.toAddSubgroup := ⟨v p, hv p⟩
  have hg : g ≠ 0 := fun h => hp' (congrArg Subtype.val h)
  have hZ : μ ((g +ᵥ D) ∩ ((0 : S.toAddSubgroup) +ᵥ D)) = 0 := hD.aedisjoint hg
  rw [zero_vadd] at hZ
  have hT : μ ((fun x => v p + x) ⁻¹' ((g +ᵥ D) ∩ D)) = 0 := by
    rw [measure_preimage_add]; exact hZ
  refine measure_mono_null (fun c hc => ?_) (Measure.pi_eval_preimage_null (fun _ : UnipotentPosition N r => μ) (i := p) hT)
  obtain ⟨h1, h2⟩ := hc
  have h2p := h2 p
  rw [key] at h2p
  simp only [Set.mem_preimage, Function.eval, Set.mem_inter_iff]
  exact ⟨⟨c p, h1 p, rfl⟩, by rw [add_comm]; exact h2p⟩

theorem ae_exists_rational_translate_mem_box (S : Subring A) [Countable S] {D : Set A} (hD : IsAddFundamentalDomain S.toAddSubgroup D μ) :
    ∀ᵐ c ∂(Measure.pi fun _ : UnipotentPosition N r => μ), ∃ w : UnipotentPosition N r → A, (∀ q, w q ∈ S) ∧ ∀ q, mulC w c q ∈ D := by
  have G : ∀ᵐ c ∂(Measure.pi fun _ : UnipotentPosition N r => μ), ∀ w : UnipotentPosition N r → S, ∀ p : UnipotentPosition N r,
      ∃ g : S, (g : A) + mulC (fun q => (w q : A)) c p ∈ D := by
    rw [ae_all_iff]; intro w
    rw [ae_all_iff]; intro p
    have h1 : ∀ᵐ c ∂(Measure.pi fun _ : UnipotentPosition N r => μ), ∃ g : S, (g : A) + c p ∈ D :=
      (Measure.tendsto_eval_ae_ae (μ := fun _ : UnipotentPosition N r => μ) (i := p)).eventually
        (p := fun x : A => ∃ g : S, (g : A) + x ∈ D)
        (hD.ae_covers.mono fun x hx => by
          obtain ⟨g, hg⟩ := hx
          exact ⟨⟨g.1, g.2⟩, hg⟩)
    exact (mulC_mp μ (fun q => (w q : A))).quasiMeasurePreserving.ae h1
  have ind : ∀ J : ℕ, ∀ᵐ c ∂(Measure.pi fun _ : UnipotentPosition N r => μ), ∃ w : UnipotentPosition N r → A, (∀ q, w q ∈ S) ∧
      ∀ q : UnipotentPosition N r, q.1.2.val < J → mulC w c q ∈ D := by
    intro J
    induction J with
    | zero => exact Filter.Eventually.of_forall fun c => ⟨0, fun _ => S.zero_mem, fun q h => absurd h (Nat.not_lt_zero _)⟩
    | succ J ih =>
      refine (ih.and G).mono fun c ⟨⟨w, hwS, hw⟩, hG⟩ => ?_
      choose gg hgg using hG (fun q => ⟨w q, hwS q⟩)
      let v : UnipotentPosition N r → A := fun q => if q.1.2.val = J then (gg q : A) else 0
      have hv : ∀ q, v q ∈ S := fun q => by
        simp only [v]; split_ifs
        · exact (gg q).2
        · exact S.zero_mem
      refine ⟨mulC v w, mulC_mem S hv hwS, fun q hq => ?_⟩
      rw [mulC_assoc, mulC_two_col v (mulC w c) q fun q' _ h => by
        simp only [v] at h; split_ifs at h with e
        · omega
        · exact absurd rfl h]
      by_cases e : q.1.2.val = J
      · simp only [v, if_pos e]; rw [add_comm]; exact hgg q
      · simp only [v, if_neg e, add_zero]; exact hw q (by omega)
  exact (ind N).mono fun c ⟨w, hw, h⟩ => ⟨w, hw, fun q => h q q.1.2.isLt⟩

end meas
end ArtinGaloisProofs.UnipotentMeasureDecomposition
