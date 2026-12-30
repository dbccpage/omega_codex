import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.FrameMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ExchangeSubstitution.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R] {c m : ℕ}

def rel (c m : ℕ) (u : R) (y : Mat n R) (i k : Fin (n + 1)) : R := y (exchangeIndexMap c m i) (exchangeIndexMap c m k) - y i k - u * y i (exchangeIndexMap c m k)

theorem entryWeight_dvd_exchangeScalar_of_mem (b : Bool) (ζ : R) (t : Fin n → R) {i k : Fin (n + 1)} (hi : c ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1)
    (hk : c ≤ k.1 ∧ k.1 ≤ c + 2 * m + 1) : frameTriangleWeight b t i k ∣ xU c m ζ t := by
  refine Dvd.dvd.mul_left ?_ ζ
  cases b
  · exact ⟨_, (wt_split t hi.1 hk.2).symm⟩
  · exact ⟨_, (wt_split t hk.1 hi.2).symm⟩

section
variable (h : c + 2 * m + 1 ≤ n) {b : Bool} {ζ : R} {t : Fin n → R} {g : El n R} (hg : g.y ∈ tri n R b)
include h hg

theorem mul_rel {i k : Fin (n + 1)} (hi : InFrameInterval c m b i) (hk : InFrameInterval c m b k) (z : (unipotentConj t (1 + xN c m b ζ t) g).y (exchangeIndexMap c m i) k = 0) :
    xU c m ζ t * rel c m (xU c m ζ t) g.y i k = 0 := by
  have e := entryWeight_mul_unipotentConj_eq h b ζ t g hg (exchangeIndexMap c m i) k
  have a : InFrameInterval c m (!b) (exchangeIndexMap c m i) := by rw [in_exchangeIndexMap_iff h, Bool.not_not]; exact hi
  have o : g.y (exchangeIndexMap c m i) k = 0 := hg _ _ (by
    have := exchange_val_cases h i
    cases b <;> simp only [in_t, in_f, out_t, out_f] at * <;> omega)
  rw [z, if_pos hk, if_pos hk, if_pos a, if_pos a, exchange_exchange_eq_self h, o] at e
  rw [rel]; linear_combination -e

variable (hr : ∀ i k, InFrameInterval c m b i → InFrameInterval c m b k → rel c m (xU c m ζ t) g.y i k = 0)
include hr

theorem turn_diag (i : Fin (n + 1)) : (unipotentConj t (1 + xN c m b ζ t) g).y i i = g.y (exchangeIndexMap c m i) (exchangeIndexMap c m i) := by
  have e := entryWeight_mul_unipotentConj_eq h b ζ t g hg i i
  rw [entryWeight_eq_one_of_not_out t (not_out_self b i), one_mul] at e
  rw [e]
  by_cases a : InFrameInterval c m b i
  · have := hr i i a a
    simp only [if_pos a, if_neg (not_in_both a), rel] at *
    linear_combination -this
  by_cases a' : InFrameInterval c m (!b) i
  · have := hr _ _ ((in_exchangeIndexMap_iff h b i).2 a') ((in_exchangeIndexMap_iff h b i).2 a')
    simp only [if_pos a', if_neg a, rel, exchange_exchange_eq_self h] at *
    linear_combination this
  · have : exchangeIndexMap c m i = i := Fin.ext (by
      have := exchange_val_cases h i
      cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a a' <;> omega)
    simp [a, a', this]

variable (hu : ∀ x, xU c m ζ t * x = 0 → x = 0)
include hu

theorem turn_tri : (unipotentConj t (1 + xN c m b ζ t) g).y ∈ tri n R b := by
  intro i k o
  have si := exchange_val_cases h i
  have sk := exchange_val_cases h k
  have z : g.y i k = 0 := hg _ _ o
  by_cases U : (c ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1) ∧ (c ≤ k.1 ∧ k.1 ≤ c + 2 * m + 1)
  · obtain ⟨w, hw⟩ := entryWeight_dvd_exchangeScalar_of_mem b ζ t U.1 U.2
    have e := entryWeight_mul_unipotentConj_eq h b ζ t g hg i k
    suffices H : frameTriangleWeight b t i k * (unipotentConj t (1 + xN c m b ζ t) g).y i k = 0 from hu _ (by rw [hw]; linear_combination w * H)
    rw [e, z]
    by_cases a : InFrameInterval c m b k <;> by_cases a' : InFrameInterval c m (!b) i
    · have := hr _ _ ((in_exchangeIndexMap_iff h b i).2 a') a
      simp only [if_pos a, if_pos a', rel, exchange_exchange_eq_self h] at *
      linear_combination xU c m ζ t * this
    · have a'' : InFrameInterval c m b i := by cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a' ⊢ <;> omega
      have := hr _ _ a'' a
      have z' : g.y (exchangeIndexMap c m i) (exchangeIndexMap c m k) = 0 := hg _ _ (by cases b <;> simp only [in_t, in_f, out_t, out_f] at a a'' o ⊢ <;> omega)
      simp only [if_pos a, if_neg a', rel, z, z'] at *
      linear_combination -this
    · have a'' : InFrameInterval c m (!b) k := by cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a ⊢ <;> omega
      have := hr _ _ ((in_exchangeIndexMap_iff h b i).2 a') ((in_exchangeIndexMap_iff h b k).2 a'')
      have z' : g.y (exchangeIndexMap c m i) (exchangeIndexMap c m k) = 0 := hg _ _ (by
        cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a' a'' o ⊢ <;> omega)
      simp only [if_neg a, if_pos a', rel, z, z', exchange_exchange_eq_self h] at *
      linear_combination this
    · exfalso
      cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a a' o <;> omega
  · refine uconj_zero h b ζ t g i k z (fun a => hg _ _ ?_) (fun a => hg _ _ ?_) fun a a' => hg _ _ ?_ <;>
      cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at * <;> omega

theorem turn_e (d : ∀ i, g.y i i = 1) (j : Fin n) (e : g.e j = 0) : (unipotentConj t (1 + xN c m b ζ t) g).e j = 0 := by
  by_cases hj : j.1 < c ∨ c + 2 * m < j.1
  · rw [uconj_e h b ζ t g j hj, e]
  have a := congrFun ((isUni_xN h b ζ t).a_unipotentConj t g) j
  simp only [El.a, minor_tri t hg, minor_tri t (turn_tri h hg hr hu), turn_diag h hg hr, d, e, Finset.prod_const_one] at a
  obtain ⟨w, hw⟩ : t j ∣ xU c m ζ t := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem t (by simp; omega)) ζ
  exact hu _ (by rw [hw]; linear_combination -w * a)
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W : Set (WildPrime F)}

theorem xMat_mem (ζ : R) (t : Fin n → R) {v : WildPrime F} (hv : v ∈ W) : xMat c m W ζ t v = 1 + xN c m (up v.1) ζ t := by
  simp only [xMat, xN, if_pos hv]
theorem xMat_not (ζ : R) (t : Fin n → R) {v : WildPrime F} (hv : v ∉ W) : xMat c m W ζ t v = 1 := by
  simp only [xMat, if_neg hv, add_zero]
theorem xMat_uni (h : c + 2 * m + 1 ≤ n) (ζ : R) (t : Fin n → R) (v : WildPrime F) : IsUni (!up v.1) (xMat c m W ζ t v) := by
  by_cases hv : v ∈ W
  · rw [xMat_mem ζ t hv]; exact isUni_xN h _ ζ t
  · rw [xMat_not ζ t hv]
    refine ⟨fun i k o => ?_, fun i => by simp⟩
    have : i ≠ k := by rintro rfl; exact not_out_self _ _ o
    simp [this]

theorem isLoc_xLoc (h : c + 2 * m + 1 ≤ n) (ζ : R) {P : Loc F n R} (hP : IsLoc P) : IsLoc (xLoc c m W ζ P) := by
  refine ⟨fun v i => hP.chr v _, fun v => ⟨?_, fun g g' => ?_, ArtinAllFieldsProofs.FrameExchangeSubstitution.cont_uconj _ _ _ (hP.comp v).cont⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩
  · simp only [xLoc, (hP.comp v).one]; exact (xMat_uni h ζ P.t v).uconj_one _
  · simp only [xLoc, (hP.comp v).mul]; exact (xMat_uni h ζ P.t v).uconj_gmul_distrib _ _ _
  · have e := congrArg (fun z => (toMat P.t z.y).det) ((xMat_uni (W := W) h ζ P.t v).uinv P.t).2.1
    simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one] at e
    simp only [xLoc, unipotentConj, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, (hP.tors v g hg).1, mul_one, e]
  · simp only [xLoc]; rw [(xMat_uni h ζ P.t v).a_unipotentConj]; exact (hP.tors v g hg).2 j

theorem map_xLoc {R' : Type} [CommRing R'] (f : R →+* R') (ζ : R) (P : Loc F n R) :
    (xLoc c m W ζ P).map f = xLoc c m W (f ζ) (P.map f) := by
  refine Loc.ext rfl rfl rfl (funext fun v => funext fun g => ?_)
  simp only [xLoc, Loc.map_c, map_uconj, Loc.map_t]
  congr 1
  ext i k
  simp only [xMat, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply]
  split_ifs <;> simp [apply_ite f]

variable {O : Type} [CommRing O] [IsScal p O]

theorem universalLocal_coord_mem_maximalIdeal (a : LCo F n) : (uL O F n).co a ∈ maximalIdeal _ := by rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem xLoc_mem (h : c + 2 * m + 1 ≤ n) (ζ : 𝕃 O F n) (a : LCo F n) : (xLoc c m W ζ (uL O F n)).co a ∈ maximalIdeal _ := by
  rw [← residue_eq_zero_iff, ← Rep.loc_co_map, map_xLoc]
  have z (a : LCo F n) : ((uL O F n).map (residue _)).co a = 0 := by rw [Rep.loc_co_map, residue_eq_zero_iff]; exact universalLocal_coord_mem_maximalIdeal a
  generalize (uL O F n).map (residue _) = Q at z ⊢
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩
  · exact z (.par .w)
  · exact z (.par (.δ v g _))
  · exact z (.t j)
  · have : Q.c v g = 1 := Rep.eq_one.2 fun a => z (.c v g a)
    simp only [Loc.co, xLoc, this]
    rw [(xMat_uni h _ _ v).uconj_one]; exact Rep.val_one a

theorem map_localExchangeSubstitution (h : c + 2 * m + 1 ≤ n) (ζ : O) :
    (uL O F n).map (localExchangeSubstitution O n c m W ζ) = xLoc c m W (algebraMap O _ ζ) (uL O F n) := Loc.map_hom (xLoc_mem h _)

def relSet (c m : ℕ) (W : Set (WildPrime F)) (ζ : R) (P : Loc F n R) : Set R :=
  {r | ∃ v ∈ W, ∃ g i k, InFrameInterval c m (up v.1) i ∧ InFrameInterval c m (up v.1) k ∧ r = rel c m (xU c m ζ P.t) (P.c v g).y i k}

theorem across_exchange_right (h : c + 2 * m + 1 ≤ n) {Z : Set ℕ} (hZ : ∀ j ∈ Z, j < c ∨ c + 2 * m < j) {i : ℕ} {k : Fin (n + 1)}
    (a : Across Z i k) : Across Z i (exchangeIndexMap c m k) := by
  obtain ⟨j, hj, e⟩ := a
  have := hZ j hj
  have := exchange_val_cases h k
  exact ⟨j, hj, by omega⟩
theorem across_exchange_left (h : c + 2 * m + 1 ≤ n) {Z : Set ℕ} (hZ : ∀ j ∈ Z, j < c ∨ c + 2 * m < j) {k : ℕ} {i : Fin (n + 1)}
    (a : Across Z i k) : Across Z (exchangeIndexMap c m i) k := by
  obtain ⟨j, hj, e⟩ := a
  have := hZ j hj
  have := exchange_val_cases h i
  exact ⟨j, hj, by omega⟩

theorem eqn_xLoc [Algebra O R] (h : c + 2 * m + 1 ≤ n) {𝔠 : Cond F} (ht : ∀ v ∈ W, v ∉ 𝔠.tie)
    (hc : ∀ v ∈ W, ∀ j ∈ 𝔠.cut v, j < c ∨ c + 2 * m < j) {ζ : R} {P : Loc F n R} (hP : IsLoc P)
    (hE : ∀ r, 𝔠.Eqn O P r → r = 0) (hr : ∀ r ∈ relSet c m W ζ P, r = 0) (hu : ∀ x, xU c m ζ P.t * x = 0 → x = 0) (r)
    (e : (xCond 𝔠 c m W).Eqn O (xLoc c m W ζ P) r) : r = 0 := by
  have tr (v g) : (P.c v g).y ∈ tri n R (up v.1) := fun i k o => hE _ (.tri v g i k o)
  have hr' (v) (hv : v ∈ W) (g) : ∀ i k, InFrameInterval c m (up v.1) i → InFrameInterval c m (up v.1) k → rel c m (xU c m ζ P.t) (P.c v g).y i k = 0 :=
    fun i k a a' => hr _ ⟨v, hv, g, i, k, a, a', rfl⟩
  have cn (v) (hv : v ∉ W) (g) : (xLoc c m W ζ P).c v g = P.c v g := by simp only [xLoc, xMat_not ζ _ hv, one_unipotentConj]
  have cm (v) (hv : v ∈ W) (g) : (xLoc c m W ζ P).c v g = unipotentConj P.t (1 + xN c m (up v.1) ζ P.t) (P.c v g) := by
    simp only [xLoc, xMat_mem ζ _ hv]
  cases e with
  | w => exact hE _ .w
  | tri v g i k o =>
    by_cases hv : v ∈ W
    · rw [cm v hv]; exact turn_tri h (tr v g) (hr' v hv g) hu i k o
    · rw [cn v hv]; exact tr v g i k o
  | chr v g i =>
    by_cases hv : v ∈ W
    · rw [cm v hv, turn_diag h (tr v g) (hr' v hv g)]
      simp only [xLoc, xPar, if_pos hv]; exact hE _ (.chr v g _)
    · rw [cn v hv]
      simp only [xLoc, xPar, if_neg hv]; exact hE _ (.chr v g _)
  | tors v g j hg =>
    by_cases hv : v ∈ W
    · rw [cm v hv]
      refine turn_e h (tr v g) (hr' v hv g) hu (fun i => ?_) j (hE _ (.tors v g j hg))
      rw [← (hP.chr v i).tors g hg]; exact sub_eq_zero.1 (hE _ (.chr v g i))
    · rw [cn v hv]; exact hE _ (.tors v g j hg)
  | wt v g i k e hg =>
    by_cases hv : v ∈ W
    · simp only [xLoc, xPar, xCond, if_pos hv] at e ⊢
      exact hE _ (.wt v g _ k (by rw [val_exchangeIndexMap h]; exact e) hg)
    · simp only [xLoc, xPar, xCond, if_neg hv] at e ⊢
      exact hE _ (.wt v g _ k e hg)
  | zero j e => exact hE _ (.zero j e)
  | cut v g i k a =>
    by_cases hv : v ∈ W
    · rw [cm v hv]
      exact uconj_zero h _ _ _ _ i k (hE _ (.cut v g _ _ a)) (fun _ => hE _ (.cut v g _ _ (across_exchange_right h (hc v hv) a)))
        (fun _ => hE _ (.cut v g _ _ (across_exchange_left h (hc v hv) a)))
        fun _ _ => hE _ (.cut v g _ _ (across_exchange_left h (hc v hv) (across_exchange_right h (hc v hv) a)))
    · rw [cn v hv]; exact hE _ (.cut v g i k a)
  | half v g i k hv a => rw [cn v fun w => ht v w hv]; exact hE _ (.half v g i k hv a)
  | tie v g i k hv => rw [cn v fun w => ht v w hv]; exact hE _ (.tie v g i k hv)
  | modp a e e' => exact hE _ (.modp a e e')

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
