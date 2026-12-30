import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceRelator
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters

namespace PadicSections
namespace MagnusFiltration
namespace NormalWordSpanning

open Classical WordCoefficientFiltration FirstLetterOperator NilpotentLetterRelator

variable (g n : ℕ)

theorem hg1 : 1 ≤ g + 1 := Nat.le_add_left 1 g

theorem fin0 : (⟨0, hg1 g⟩ : Fin (g + 1)) = 0 := rfl

theorem letterX_ne_letterY : ax g ≠ ay g := by simp [ax, ay]

theorem normal_cons_ne {a : SL (g + 1)} (ha : a ≠ ay g) (e : List (SL (g + 1))) :
    SNormal (hg1 g) (a :: e) ↔ SNormal (hg1 g) e := by
  cases e with
  | nil => simp [SNormal]
  | cons b e =>
    simp only [SNormal]
    have : ¬ (a = (⟨0, hg1 g⟩, false) ∧ b = (⟨0, hg1 g⟩, true)) := fun h => ha h.1
    tauto

theorem normal_tail {a : SL (g + 1)} {e : List (SL (g + 1))} (h : SNormal (hg1 g) (a :: e)) :
    SNormal (hg1 g) e := by
  cases e with
  | nil => trivial
  | cons b e => exact h.2

theorem normal_letterY_cons {a : SL (g + 1)} (ha : a ≠ ax g) {e : List (SL (g + 1))}
    (h : SNormal (hg1 g) (a :: e)) : SNormal (hg1 g) (ay g :: a :: e) :=
  ⟨fun h' => ha h'.2, h⟩

theorem not_normal_letterY_letterX (e : List (SL (g + 1))) : ¬ SNormal (hg1 g) (ay g :: ax g :: e) :=
  fun h => h.1 ⟨rfl, rfl⟩

def IsSupportedOnNormalWords (c : FreeAlgebra ℤ (SL (g + 1))) : Prop :=
  ∀ e : List (SL (g + 1)), ¬ SNormal (hg1 g) e → wordCoeff c e = 0

variable {g}

theorem normalWordSpan_add {c d : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c) (hd : IsSupportedOnNormalWords g d) : IsSupportedOnNormalWords g (c + d) :=
  fun e he => by rw [wordCoeff_add₄, hc e he, hd e he, add_zero]

theorem normalWordSpan_smul (r : ℤ) {c : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c) : IsSupportedOnNormalWords g (r • c) :=
  fun e he => by rw [wordCoeff_smul₄, hc e he, mul_zero]

theorem normalWordSpan_sum {ι : Type} (s : Finset ι) (f : ι → FreeAlgebra ℤ (SL (g + 1)))
    (h : ∀ i ∈ s, IsSupportedOnNormalWords g (f i)) : IsSupportedOnNormalWords g (∑ i ∈ s, f i) :=
  fun e he => by rw [wordCoeff_sum₃]; exact Finset.sum_eq_zero fun i hi => h i hi e he

theorem normalWordSpan_freeAlgebraWord {e : List (SL (g + 1))} (he : SNormal (hg1 g) e) : IsSupportedOnNormalWords g (freeAlgebraWord e) :=
  fun v hv => by rw [wordCoeff_freeAlgebraWord, if_neg]; rintro rfl; exact hv he

theorem normalWordSpan_one : IsSupportedOnNormalWords g (1 : FreeAlgebra ℤ (SL (g + 1))) := by
  rw [← freeAlgebraWord_nil]; exact normalWordSpan_freeAlgebraWord trivial

theorem normalWordSpan_iota_mul {a : SL (g + 1)} (ha : a ≠ ay g) {c : FreeAlgebra ℤ (SL (g + 1))}
    (hc : IsSupportedOnNormalWords g c) : IsSupportedOnNormalWords g (FreeAlgebra.ι ℤ a * c) := by
  intro v hv
  cases v with
  | nil => exact wordCoeff_iota_mul_nil a c
  | cons b v =>
    rw [wordCoeff_iota_mul_cons]
    split_ifs with h
    · subst h; exact hc v fun hn => hv ((normal_cons_ne g ha v).mpr hn)
    · rfl

variable (g)

def RemainingLettersSubalgebra : Subalgebra ℤ (FreeAlgebra ℤ (SL (g + 1))) :=
  Algebra.adjoin ℤ {x | ∃ a : SL (g + 1), a.1 ≠ 0 ∧ x = FreeAlgebra.ι ℤ a}

theorem iota_mem {a : SL (g + 1)} (ha : a.1 ≠ 0) : FreeAlgebra.ι ℤ a ∈ RemainingLettersSubalgebra g :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem truncatedInvOneAdd_mem {x : FreeAlgebra ℤ (SL (g + 1))} (hx : x ∈ RemainingLettersSubalgebra g) : truncatedInvOneAdd n x ∈ RemainingLettersSubalgebra g :=
  Subalgebra.sum_mem _ fun k _ => Subalgebra.pow_mem _ (Subalgebra.neg_mem _ hx) k

theorem Cr_mem_remainingLettersSubalgebra : TailCommutatorProduct g n ∈ RemainingLettersSubalgebra g := by
  refine Subalgebra.list_prod_mem _ fun k hk => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  have h1 : FreeAlgebra.ι ℤ (i.succ, true) ∈ RemainingLettersSubalgebra g := iota_mem g (Fin.succ_ne_zero i)
  have h2 : FreeAlgebra.ι ℤ (i.succ, false) ∈ RemainingLettersSubalgebra g := iota_mem g (Fin.succ_ne_zero i)
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _
    (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2) (Subalgebra.mul_mem _ h2 h1))
    (Subalgebra.mul_mem _ (truncatedInvOneAdd_mem g n h1) (truncatedInvOneAdd_mem g n h2)))

variable {g}

theorem normalWordSpan_mul_of_mem_remainingLetters {d : FreeAlgebra ℤ (SL (g + 1))} (hd : d ∈ RemainingLettersSubalgebra g) :
    ∀ c, IsSupportedOnNormalWords g c → IsSupportedOnNormalWords g (d * c) := by
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro c hc
    exact normalWordSpan_iota_mul (fun h => ha (by rw [h]; rfl)) hc
  | algebraMap r =>
    intro c hc
    rw [← Algebra.smul_def]
    exact normalWordSpan_smul r hc
  | add x y _ _ hx hy => intro c hc; rw [add_mul]; exact normalWordSpan_add (hx c hc) (hy c hc)
  | mul x y _ _ hx hy => intro c hc; rw [mul_assoc]; exact hx _ (hy c hc)

theorem normalWordSpan_Lyw {e : List (SL (g + 1))} (he : SNormal (hg1 g) e) : IsSupportedOnNormalWords g (Lyw g n e) := by
  induction e with
  | nil => rw [Lyw, show FreeAlgebra.ι ℤ (ay g) = freeAlgebraWord [ay g] by simp [freeAlgebraWord]]; exact normalWordSpan_freeAlgebraWord trivial
  | cons a e ih =>
    simp only [Lyw]
    split_ifs with h
    · subst h
      have he' := normal_tail g he
      exact normalWordSpan_add (normalWordSpan_mul_of_mem_remainingLetters (Subalgebra.sub_mem _ (Cr_mem_remainingLettersSubalgebra g n) (Subalgebra.one_mem _)) _
        (normalWordSpan_add (normalWordSpan_add (normalWordSpan_freeAlgebraWord he') (normalWordSpan_freeAlgebraWord he)) (ih he')))
        (normalWordSpan_mul_of_mem_remainingLetters (Cr_mem_remainingLettersSubalgebra g n) _ (normalWordSpan_iota_mul (letterX_ne_letterY g) (ih he')))
    · rw [← freeAlgebraWord_cons₂]; exact normalWordSpan_freeAlgebraWord (normal_letterY_cons g h he)

theorem normalWordSpan_letterOperator {c : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c) : IsSupportedOnNormalWords g (LetterOperator₂ g n c) := by
  rw [decomp c, map_sum]
  refine normalWordSpan_sum _ _ fun b hb => ?_
  rw [map_zsmul, letterOperator_freeAlgebraWord]
  refine normalWordSpan_smul _ (normalWordSpan_Lyw n ?_)
  by_contra hn; exact mem_supp hb (hc _ hn)

theorem normalWordSpan_Lop (a : SL (g + 1)) {c : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c) :
    IsSupportedOnNormalWords g (Lop g n a c) := by
  by_cases ha : a = ay g
  · subst ha; rw [lop_ay_eq_letterOperator]; exact normalWordSpan_letterOperator n hc
  · rw [Lop_ne g n ha]; exact normalWordSpan_iota_mul ha hc

theorem normalWordSpan_phi (d : FreeAlgebra ℤ (SL (g + 1))) : ∀ c, IsSupportedOnNormalWords g c → IsSupportedOnNormalWords g (phi g n d c) := by
  induction d using FreeAlgebra.induction with
  | grade0 r =>
    intro c hc
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact normalWordSpan_smul r hc
  | grade1 a => intro c hc; rw [phi_iota]; exact normalWordSpan_Lop n a hc
  | mul x y hx hy => intro c hc; rw [map_mul, Module.End.mul_apply]; exact hx _ (hy c hc)
  | add x y hx hy => intro c hc; rw [map_add, LinearMap.add_apply]; exact normalWordSpan_add (hx c hc) (hy c hc)

variable (p w : ℕ)

theorem pow_iota_eq (a : SL (g + 1)) (k : ℕ) :
    (FreeAlgebra.ι ℤ a) ^ k = ((p : FreeAlgebra ℤ (SL (g + 1))) ^ 0) * freeAlgebraWord (List.replicate k a) := by
  simp [freeAlgebraWord, List.map_replicate, List.prod_replicate]

theorem sq_mono {k : ℕ} {e : List (SL (g + 1))} (h : n ≤ k + w * e.length) :
    SurfaceWordRing.mk p (g + 1) w n ((p : FreeAlgebra ℤ (SL (g + 1))) ^ k * freeAlgebraWord e) = 0 := by
  have := RingQuot.mkRingHom_rel (r := SurfaceTruncRel p (g + 1) w n) (Or.inl ⟨rfl, k, e, h, rfl⟩)
  rw [map_zero] at this
  exact this

theorem sq_nil (hw : 1 ≤ w) (a : SL (g + 1)) :
    (SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ a)) ^ n = 0 := by
  rw [← map_pow, pow_iota_eq p a n]
  exact sq_mono n p w (by simp; nlinarith)

theorem sq_rel : SurfaceWordRing.mk p (g + 1) w n (truncatedSurfaceRelator (g + 1) n) = 1 := by
  have := RingQuot.mkRingHom_rel (r := SurfaceTruncRel p (g + 1) w n) (Or.inr ⟨rfl, rfl⟩)
  rw [map_one] at this
  exact this

theorem sq_swap (hw : 1 ≤ w) :
    (1 + SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g))) * (1 + SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ax g))) =
      SurfaceWordRing.mk p (g + 1) w n (TailCommutatorProduct g n) * ((1 + SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ax g))) *
        (1 + SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g)))) :=
  (ring_lemma g n (SurfaceWordRing.mk p (g + 1) w n) (sq_nil n p w hw)).mp (sq_rel n p w)

theorem sq_Lyw (hw : 1 ≤ w) (e : List (SL (g + 1))) :
    SurfaceWordRing.mk p (g + 1) w n (Lyw g n e) =
      SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g)) * SurfaceWordRing.mk p (g + 1) w n (freeAlgebraWord e) := by
  induction e with
  | nil => simp [Lyw, freeAlgebraWord_nil]
  | cons a e ih =>
    simp only [Lyw]
    split_ifs with h
    · subst h
      simp only [map_add, map_mul, map_sub, map_one, ih, freeAlgebraWord_cons₂]
      have hR := sq_swap (g := g) n p w hw
      set X := SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ax g))
      set Y := SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g))
      set C := SurfaceWordRing.mk p (g + 1) w n (TailCommutatorProduct g n)
      set s := SurfaceWordRing.mk p (g + 1) w n (freeAlgebraWord e)
      have hYX : Y * X = C * ((1 + X) * (1 + Y)) - 1 - X - Y := by rw [← hR]; noncomm_ring
      rw [← mul_assoc Y X s, hYX]
      noncomm_ring
    · rw [map_mul]

theorem mk_ly_eq_mk_iota_mul (hw : 1 ≤ w) (c : FreeAlgebra ℤ (SL (g + 1))) :
    SurfaceWordRing.mk p (g + 1) w n (LetterOperator₂ g n c) =
      SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g)) * SurfaceWordRing.mk p (g + 1) w n c := by
  have h : (SurfaceWordRing.mk p (g + 1) w n).toAddMonoidHom.comp (LetterOperator₂ g n).toAddMonoidHom =
      (AddMonoidHom.mulLeft (SurfaceWordRing.mk p (g + 1) w n (FreeAlgebra.ι ℤ (ay g)))).comp
        (SurfaceWordRing.mk p (g + 1) w n).toAddMonoidHom := by
    refine ext_words _ _ fun e => ?_
    simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_mulLeft, letterOperator_freeAlgebraWord]
    exact sq_Lyw n p w hw e
  have := DFunLike.congr_fun h c
  simpa using this

theorem sq_phi (hw : 1 ≤ w) (d : FreeAlgebra ℤ (SL (g + 1))) :
    ∀ c, SurfaceWordRing.mk p (g + 1) w n (phi g n d c) = SurfaceWordRing.mk p (g + 1) w n d * SurfaceWordRing.mk p (g + 1) w n c := by
  induction d using FreeAlgebra.induction with
  | grade0 r =>
    intro c
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_zsmul,
      eq_intCast (algebraMap ℤ (FreeAlgebra ℤ (SL (g + 1)))) r, map_intCast, zsmul_eq_mul]
  | grade1 a =>
    intro c
    rw [phi_iota]
    by_cases ha : a = ay g
    · subst ha; rw [lop_ay_eq_letterOperator]; exact mk_ly_eq_mk_iota_mul n p w hw c
    · rw [Lop_ne g n ha, map_mul]
  | mul x y hx hy => intro c; rw [map_mul, Module.End.mul_apply, hx, hy, map_mul, mul_assoc]
  | add x y hx hy => intro c; rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, add_mul]

theorem part1 (hw : 1 ≤ w) (q : SurfaceWordRing p (g + 1) w n) :
    ∃ c : FreeAlgebra ℤ (SL (g + 1)), IsSupportedOnNormalWords g c ∧ SurfaceWordRing.mk p (g + 1) w n c = q := by
  obtain ⟨c0, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p (g + 1) w n) q
  refine ⟨phi g n c0 1, normalWordSpan_phi n c0 1 normalWordSpan_one, ?_⟩
  rw [sq_phi n p w hw, map_one, mul_one]
  rfl

end NormalWordSpanning
end MagnusFiltration
end PadicSections
