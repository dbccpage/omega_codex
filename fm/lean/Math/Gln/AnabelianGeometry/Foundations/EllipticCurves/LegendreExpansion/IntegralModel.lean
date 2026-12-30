import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.PolarBasis
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0T
variable {O : Type} [NormedCommRing O] (a : O)

def IntPolynomialEvalHom : Polynomial ℤ →+* O := Polynomial.eval₂RingHom (Int.castRingHom O) a

theorem intPolynomialEvalHom_X : IntPolynomialEvalHom a Polynomial.X = a := by simp [IntPolynomialEvalHom]

theorem intPolynomialEvalHom_mem_closure (P : Polynomial ℤ) : IntPolynomialEvalHom a P ∈ Subring.closure {a} := by
  refine Polynomial.induction_on P (fun n => ?_) (fun p q hp hq => ?_) (fun n k ih => ?_)
  · convert intCast_mem (Subring.closure {a}) n using 1
    simp [IntPolynomialEvalHom]
  · rw [map_add]; exact add_mem hp hq
  · rw [pow_succ, ← mul_assoc, map_mul]
    exact mul_mem ih (by rw [intPolynomialEvalHom_X]; exact Subring.subset_closure rfl)

theorem norm_le_one_of_mem_closure_singleton (hu : IsUltrametricDist O) (h1 : ‖(1 : O)‖ ≤ 1) (ha : ‖a‖ ≤ 1) {z : O}
    (hz : z ∈ Subring.closure {a}) : ‖z‖ ≤ 1 := by
  induction hz using Subring.closure_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ha
  | zero => simp
  | one => exact h1
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => exact (norm_mul_le x y).trans (mul_le_one₀ hx (norm_nonneg _) hy)

def LegendreBasisCoeff (p : PolarIndex 0) : LaurentCoefficientFamily 0 O := fun _ i =>
  IntPolynomialEvalHom a ((LegendrePolarBasis (Polynomial.X : Polynomial ℤ) p.2).coeff i)

theorem fin_zero_add_one_eq_zero (j : Fin (0 + 1)) : j = 0 := Fin.fin_one_eq_zero j

theorem polarIndex_snd_ne_zero {p : PolarIndex 0} (hp : p ∉ ({(0, 0)} : Finset (PolarIndex 0))) : p.2 ≠ 0 := by
  intro h; apply hp; rw [Finset.mem_singleton]; exact Prod.ext (fin_zero_add_one_eq_zero _) h

theorem finite_support_residue_terms {f g : LaurentSeries (Polynomial ℤ)} :
    (Function.support fun i : ℤ => ((i : Polynomial ℤ)) * (f.coeff (-i) * g.coeff i)).Finite := by
  refine (Set.finite_Icc g.order (-f.order)).subset fun i hi => ?_
  simp only [Function.mem_support] at hi
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) (lt_of_not_ge h)] at hi; simp at hi
  · by_contra h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (x := f) (by omega)] at hi; simp at hi

def LegendrePolarGapData (hu : IsUltrametricDist O) (h1 : ‖(1 : O)‖ ≤ 1) (ha : ‖a‖ ≤ 1) : PolarGapData 0 O where
  Γ := {(0, 0)}
  a := LegendreBasisCoeff a
  ec p := by
    refine ⟨fun hp => ?_, ?_, fun p' hp' hp => ?_, fun j i => norm_le_one_of_mem_closure_singleton a hu h1 ha (intPolynomialEvalHom_mem_closure a _)⟩
    · rw [Finset.mem_singleton] at hp
      subst hp
      funext j i
      simp [LegendreBasisCoeff, legendrePolarBasis_zero]
    · simp [LegendreBasisCoeff, coeff_zero_legendrePolarBasis]
    · have h2 := polarIndex_snd_ne_zero hp'
      have h3 := polarIndex_snd_ne_zero hp
      unfold po LegendreBasisCoeff
      rw [coeff_legendrePolarBasis_polar _ _ _ (by omega)]
      have e : (p.2 = (-(-((p'.2 : ℤ) + 1)) - 1).toNat) ↔ p' = p := by
        constructor
        · intro h; exact Prod.ext (by rw [fin_zero_add_one_eq_zero p'.1, fin_zero_add_one_eq_zero p.1]) (by omega)
        · rintro rfl; omega
      by_cases hpp : p' = p
      · rw [if_pos (e.2 hpp), if_pos hpp, map_one]
      · rw [if_neg (fun h => hpp (e.1 h)), if_neg hpp, map_zero]
  ml p p' f hf j n := by
    haveI : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j => Fin.fin_one_eq_zero j⟩
    set c : Polynomial ℤ := Polynomial.X
    set F := LegendrePolarBasis c p.2 * LegendrePolarBasis c p'.2 with hFdef
    have hFA : F ∈ LegendreCoordinateRing c := mul_mem (legendrePolarBasis_mem c _) (legendrePolarBasis_mem c _)
    have hF : ∀ j n, f j n = IntPolynomialEvalHom a (F.coeff n) := by
      intro j n
      have hfs : (Function.support fun i : ℤ => (LegendrePolarBasis c p.2).coeff i * (LegendrePolarBasis c p'.2).coeff (n - i)).Finite :=
        (finite_support_weighted_convolution (LegendrePolarBasis c p.2) (LegendrePolarBasis c p'.2) n (fun _ => 1)).subset fun i hi => by
          simp only [Function.mem_support, mul_one] at hi ⊢; exact hi
      rw [hf, hFdef, laurent_coeff_mul_eq_finsum, map_finsum _ hfs]
      simp only [LegendreBasisCoeff, map_mul]
      rfl
    set K := (-F.order).toNat + 1
    have hz : ∀ m : ℕ, K ≤ m → F.coeff (-((m : ℤ) + 1)) = 0 := fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hfin : (Function.support fun m : ℕ => F.coeff (-((m : ℤ) + 1)) * (LegendrePolarBasis c m).coeff n).Finite := by
      refine (Set.finite_lt_nat K).subset fun m hm => ?_
      simp only [Function.mem_support] at hm
      by_contra h'
      exact hm (by rw [hz m (not_lt.1 h'), zero_mul])
    have e1 : ∑ᶠ s : PolarIndex 0, po f s * LegendreBasisCoeff a s j n =
        ∑ᶠ m : ℕ, IntPolynomialEvalHom a (F.coeff (-((m : ℤ) + 1)) * (LegendrePolarBasis c m).coeff n) := by
      rw [← finsum_comp_equiv (Equiv.uniqueProd ℕ (Fin (0 + 1))).symm]
      refine finsum_congr fun m => ?_
      simp only [Equiv.uniqueProd_symm_apply, po, LegendreBasisCoeff, map_mul, hF]
      push_cast; rfl
    change ∑ᶠ s : PolarIndex 0, po f s * LegendreBasisCoeff a s j n = _
    rw [e1, ← map_finsum _ hfin, legendrePolarBasis_expansion c hFA n, hF j n, hF 0 0]
    split_ifs <;> simp
  rs p p' := by
    haveI : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j => Fin.fin_one_eq_zero j⟩
    set c : Polynomial ℤ := Polynomial.X
    rw [Fintype.sum_unique]
    have h := finsum_mul_coeff_neg_mul_coeff_eq_zero c (legendrePolarBasis_mem c p.2) (legendrePolarBasis_mem c p'.2)
    have e : ∑ᶠ i : ℤ, (i : O) * (LegendreBasisCoeff a p default (-i) * LegendreBasisCoeff a p' default i) =
        IntPolynomialEvalHom a (∑ᶠ i : ℤ, (i : Polynomial ℤ) * ((LegendrePolarBasis c p.2).coeff (-i) * (LegendrePolarBasis c p'.2).coeff i)) := by
      rw [map_finsum _ finite_support_residue_terms]
      refine finsum_congr fun i => ?_
      simp only [LegendreBasisCoeff, map_mul, map_intCast]
      rfl
    change ∑ᶠ i : ℤ, (i : O) * (LegendreBasisCoeff a p default (-i) * LegendreBasisCoeff a p' default i) = 0
    rw [e, h, map_zero]

end G0T
end PadicSections.G.LocalCurveModels
