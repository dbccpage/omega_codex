import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangeLocalData
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B.T
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
open LocusNewCoordinate
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

section Shift
variable {R : Type} [CommRing R]

theorem shiftE_mul_low (H : Mat (k + k + 1) R) (i : Fin (k + 1)) (c : Fin (k + k + 1 + 1)) :
    (shiftE (R := R) k * H : Mat (k + k + 1) R) (sh (k + 1) i) c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [shiftE_apply, if_neg (by rw [val_shift_succ]; have := m.2; omega), zero_mul]

theorem mul_shiftE_low (H : Mat (k + k + 1) R) (a : Fin (k + k + 1 + 1)) (l : Fin (k + 1)) :
    (H * shiftE (R := R) k : Mat (k + k + 1) R) a (sh 0 l) = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [shiftE_apply, if_neg (by rw [val_shift_zero]; omega), mul_zero]

theorem shift_conj_expand (H : Mat (k + k + 1) R) (c : R) :
    (1 - c • shiftE (R := R) k) * H * (1 + c • shiftE k) =
      H + c • (H * shiftE k) - c • (shiftE k * H) - (c * c) • (shiftE k * (H * shiftE k)) := by
  simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  abel

theorem shift_conj_V (H : Mat (k + k + 1) R) (hH : H ∈ tri (k + k + 1) R true) (c : R) (i l : Fin (k + 1)) :
    ((1 - c • shiftE (R := R) k) * H * (1 + c • shiftE k) : Mat (k + k + 1) R) (sh 0 i) (sh 0 l) = H (sh 0 i) (sh 0 l) := by
  have z : H (sh (k + 1) i) (sh 0 l) = 0 := hH _ _ (by
    simp only [Out, if_true]; exact Fin.lt_def.2 (by rw [val_shift_zero, val_shift_succ]; omega))
  rw [shift_conj_expand]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_shiftE_low, shiftE_mul_apply, z]
  ring

theorem shift_conj_V' (H : Mat (k + k + 1) R) (hH : H ∈ tri (k + k + 1) R true) (c : R) (i l : Fin (k + 1)) :
    ((1 - c • shiftE (R := R) k) * H * (1 + c • shiftE k) : Mat (k + k + 1) R) (sh (k + 1) i) (sh (k + 1) l) =
      H (sh (k + 1) i) (sh (k + 1) l) := by
  have z : H (sh (k + 1) i) (sh 0 l) = 0 := hH _ _ (by
    simp only [Out, if_true]; exact Fin.lt_def.2 (by rw [val_shift_zero, val_shift_succ]; omega))
  rw [shift_conj_expand]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_shiftE_apply, shiftE_mul_low, z]
  ring

end Shift

theorem xU_zero_eq_mul_prod {R : Type} [CommRing R] (ζ : R) (t : Fin (k + k + 1) → R) : xU 0 k ζ t = ζ * ∏ j, t j := by
  rw [xU, Finset.filter_true_of_mem fun j _ => by omega]

section Eqn
variable {B : Type} [CommRing B] [Algebra O B] {b₀ b₁ : ℕ} {P : Sol D.K (k + k + 1) B}

theorem in_block {i : Fin (k + k + 1 + 1)} {b : Bool} (h : InExchangeInterval 0 k b i) :
    ∃ i₀ : Fin (k + 1), i = sh (if b then 0 else k + 1) i₀ ∧ exchangeIntervalsFin 0 k i = sh (if b then k + 1 else 0) i₀ := by
  have hk : 0 + 2 * k + 1 ≤ k + k + 1 := by omega
  have := exchange_val_cases hk i
  cases b
  · rw [in_f] at h
    refine ⟨⟨i.1 - (k + 1), by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
    · simp only [Bool.false_eq_true, if_false, val_shift_succ]; omega
    · simp only [Bool.false_eq_true, if_false, val_shift_zero]; omega
  · rw [in_t] at h
    refine ⟨⟨i.1, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
    · simp only [if_true, val_shift_zero]
    · simp only [if_true, val_shift_succ]; omega

theorem rel_frame {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) {y : Mat (k + k + 1) B} (hy : y ∈ tri (k + k + 1) B (up v.1))
    {β τ μ ζ : B} {t : Fin (k + k + 1) → B} {bb : Fin (k + 1) → Fin (k + 1) → B}
    (hX : ∀ i l, upperRightBlock₆ k v y i l = β * bb i l) (hV : ∀ i l, lowerRightBlock₃ k v y i l = upperLeftBlock₃ k v y i l + sgn v * τ * bb i l)
    (hE : τ = xU 0 k ζ t * (β - μ * τ)) {i l : Fin (k + k + 1 + 1)} (hi : InExchangeInterval 0 k (up v.1) i) (hl : InExchangeInterval 0 k (up v.1) l) :
    rel 0 k (xU 0 k ζ t) ((1 - μ • frameN k v) * y * (1 + μ • frameN k v)) i l = 0 := by
  obtain ⟨i, rfl, ei⟩ := in_block hi
  obtain ⟨l, rfl, el⟩ := in_block hl
  rw [rel, ei, el]
  simp only [upperRightBlock₆, upperLeftBlock₃, lowerRightBlock₃, Matrix.of_apply] at hX hV
  set c : B := sgn v * μ with hc
  have T := hat_tri (k := k) hy
  have fV (i l) := (congrFun₂ (conj_hat (k := k) hv μ y) (sh 0 i) (sh 0 l)).trans (shift_conj_V _ T c i l)
  have fV' (i l) := (congrFun₂ (conj_hat (k := k) hv μ y) (sh (k + 1) i) (sh (k + 1) l)).trans (shift_conj_V' _ T c i l)
  have fX (i l) := (congrFun₂ (conj_hat (k := k) hv μ y) (sh 0 i) (sh (k + 1) l)).trans (shift_conj_X _ T c i l)
  generalize (1 - μ • frameN k v) * y * (1 + μ • frameN k v) = z at fV fV' fX ⊢
  unfold hat at fV fV' fX hX hV
  rw [hc] at fX
  unfold sgn at hV fX
  cases hu : up v.1
  · simp only [hu, Bool.false_eq_true, if_false, Matrix.transpose_apply] at fV fV' fX hX hV ⊢
    rw [fV, fV', fX, hX, hV]
    linear_combination bb l i * hE
  · simp only [hu, if_true] at fV fV' fX hX hV ⊢
    rw [fV, fV', fX, hX, hV]
    linear_combination bb i l * hE

variable {S : D.K.Lev} (hP : IsSol S P) (hb : ∀ r, (blk D b₀).Eqn O P.toLoc r → r = 0) (μ ζ : B)
  (hrel : ∀ v ∈ DistinguishedWildPrimes D, ∀ (g : Dec v.1) (i l : Fin (k + k + 1 + 1)), InExchangeInterval 0 k (up v.1) i → InExchangeInterval 0 k (up v.1) l →
    rel 0 k (xU 0 k ζ P.t) ((1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v)) i l = 0)
  (hsh : ∀ i : Fin (k + k + 1 + 1), b₁ ≤ i.1 → i.1 < b₁ + D.N →
    b₀ ≤ (exchangeIntervalsFin 0 k i).1 ∧ (exchangeIntervalsFin 0 k i).1 < b₀ + D.N ∧ (b₀ : ℤ) - (exchangeIntervalsFin 0 k i).1 = (b₁ : ℤ) - i.1)
include hP hb hrel hsh

theorem eqn_turn (r : B) (hr : (blk D b₁).Eqn O (turnLoc ζ (frameSol (frameMat k μ) P).toLoc) r) :
    xU 0 k ζ P.t * r = 0 := by
  have hk : 0 + 2 * k + 1 ≤ k + k + 1 := by omega
  have hn : k + k + 1 ≤ 2 * k + 1 := by omega
  have fc (v : WildPrime D.K) (g : Dec v.1) : (frameSol (frameMat k μ) P).c v g =
      ⟨(1 - μ • frameN k v) * (P.c v g).y * (1 + μ • frameN k v), (P.c v g).e⟩ :=
    @frame_c p _ O _ _ D k B _ _ b₀ P hb μ v g
  have ht (v : WildPrime D.K) (g : Dec v.1) : ((frameSol (frameMat k μ) P).c v g).y ∈ tri (k + k + 1) B (up v.1) := by
    rw [fc]; exact conj_tri hb μ v g
  have hq := @blk_eqn_frame p _ O _ _ D k B _ _ b₀ P hb μ
  have hR (v : WildPrime D.K) (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) (i l : Fin (k + k + 1 + 1)) (hi : InExchangeInterval 0 k (up v.1) i)
      (hl : InExchangeInterval 0 k (up v.1) l) : rel 0 k (xU 0 k ζ P.t) ((frameSol (frameMat k μ) P).c v g).y i l = 0 := by
    rw [fc]; exact hrel v hv g i l hi hl
  have dg (v : WildPrime D.K) (g : Dec v.1) (i : Fin (k + k + 1 + 1)) : ((frameSol (frameMat k μ) P).c v g).y i i = P.δ v g i := sub_eq_zero.1 (hq _ (.chr v g i))
  cases hr with
  | w => exact mul_eq_zero_of_right _ (hb _ .w)
  | tri v g a c h =>
    show _ * (unipotentConj P.t (turnMat D ζ P.t v) ((frameSol (frameMat k μ) P).c v g)).y a c = 0
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · rw [turnMat_mem _ _ hv]; exact turn_tri hk (ht v g) (hR v hv g) rfl hn h
    · rw [turnMat_not _ _ hv, ArtinAllFieldsProofs.TwoFlagLocus.B.uconj_one, ht v g a c h, mul_zero]
  | chr v g a =>
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    show (unipotentConj P.t (turnMat D ζ P.t v) ((frameSol (frameMat k μ) P).c v g)).y a a = (P.toPar.swap D).δ v g a
    rw [swap_δ]
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · rw [turnMat_mem _ _ hv, turn_diag hk (ht v g) (hR v hv g), dg, if_pos hv]
    · rw [turnMat_not _ _ hv, ArtinAllFieldsProofs.TwoFlagLocus.B.uconj_one, dg, if_neg hv]
  | tors v g j h =>
    show _ * (unipotentConj P.t (turnMat D ζ P.t v) ((frameSol (frameMat k μ) P).c v g)).e j = 0
    have e : ((frameSol (frameMat k μ) P).c v g).e j = 0 := hq _ (.tors v g j h)
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · rw [turnMat_mem _ _ hv]
      exact turn_e hk (ht v g) (hR v hv g) rfl hn (fun i => by rw [dg]; exact (hP.chr v i).tors g h) j e
    · rw [turnMat_not _ _ hv, ArtinAllFieldsProofs.TwoFlagLocus.B.uconj_one, e, mul_zero]
  | wt v g a h e hg =>
    refine mul_eq_zero_of_right _ ?_
    show (P.toPar.swap D).δ v g a - _ = 0
    simp only [RankInduction₂.blk] at e
    obtain ⟨c₁, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨hv, h₁, h₂⟩ := c₁
    obtain ⟨g₁, g₂, g₃⟩ := hsh a h₁ h₂
    rw [swap_δ, if_pos hv]
    refine hb _ (.wt v g (exchangeIntervalsFin 0 k a) h ?_ hg)
    simp only [RankInduction₂.blk]
    rw [if_pos ⟨hv, g₁, g₂⟩, ← e]
    rw [show (D.b : ℤ) + b₀ - ((exchangeIntervalsFin 0 k a).1 : ℤ) = D.b + b₁ - (a.1 : ℤ) by omega]
  | zero j h => exact absurd h (Set.notMem_empty _)
  | cut v g a c h =>
    obtain ⟨j, hj, _⟩ := h
    exact absurd hj (Set.notMem_empty _)
  | half v g a c h _ => exact absurd h (Set.notMem_empty _)
  | tie v g a c h => exact absurd h (Set.notMem_empty _)
  | modp a h u => exact h.elim

end Eqn

end ArtinAllFieldsProofs.TwoFlagLocus.B.T
