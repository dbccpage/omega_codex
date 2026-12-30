import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.NonconstantReduction
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.Lemmas
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem LtL_C_g {L : Type} [Field L] (W : ValuationSubring L) {a q : L} (h : a * q = 1) (hq : W.valuation q < 1) :
    a ∉ W := by
  intro ha
  have h1 := (W.valuation_le_one_iff _).2 ha
  have : W.valuation (a * q) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' h1).trans_lt hq
  rw [h, map_one] at this; exact lt_irrefl _ this

theorem LtL_C_g' {L : Type} [Field L] (W : ValuationSubring L) {a q : L} (h : a * q = 1) (ha : a ∉ W) :
    W.valuation q < 1 := by
  have h1 : 1 < W.valuation a := lt_of_not_ge fun h' => ha ((W.valuation_le_one_iff _).1 h')
  by_contra hq; push Not at hq
  have : 1 < W.valuation (a * q) := by rw [map_mul]; exact lt_of_lt_of_le h1 (le_mul_of_one_le_right' hq)
  rw [h, map_one] at this; exact lt_irrefl _ this

theorem LtL_C_ev {L : Type} [Field L] (S : ValuationSubring L) (Q : ℤ[X]) (y : S) :
    Subtype.val ((Q.map (Int.castRingHom S)).eval y) = (Q.map (Int.castRingHom L)).eval (y : L) := by
  have e : (Q.map (Int.castRingHom S)).map S.subtype = Q.map (Int.castRingHom L) := by
    rw [Polynomial.map_map]; congr 1
  rw [← e]
  have := Polynomial.eval₂_at_apply (p := Q.map (Int.castRingHom S)) S.subtype y
  rw [← Polynomial.eval_map] at this
  exact this.symm

theorem LtL_C_hom {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (Q : ℤ[X]) (x : A) :
    g ((Q.map (Int.castRingHom A)).eval x) = (Q.map (Int.castRingHom B)).eval (g x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _

theorem LtL_C_mul (M : GaussModel b F) (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  rw [gaussModel_reduction_of_mem M i ha, gaussModel_reduction_of_mem M i hc, gaussModel_reduction_of_mem M i ((M.V i).mul_mem _ _ ha hc), ← map_mul]; rfl

theorem LtL_C_one (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  rw [gaussModel_reduction_of_mem M i (M.V i).one_mem]; exact map_one (M.R i)

theorem LtL_C_poly (M : GaussModel b F) (i : Fin M.n) (Q : ℤ[X]) {a : F} (ha : a ∈ M.V i) :
    M.red i ((Q.map (Int.castRingHom F)).eval a) = (Q.map (Int.castRingHom (M.Fb i))).eval (M.red i a) := by
  have hm := LtL_V_mem (M.V i) Q ha
  rw [gaussModel_reduction_of_mem M i hm, gaussModel_reduction_of_mem M i ha, ← LtL_C_hom (M.R i) Q]
  congr 1; apply Subtype.ext
  exact (LtL_C_ev (M.V i) Q ⟨a, ha⟩).symm

theorem LtL_C_diff {L : Type} [Field L] (W : ValuationSubring L) (Q : ℤ[X]) {x s : L} (hs : s ∈ W)
    (hv : W.valuation (x - s) < 1) :
    W.valuation ((Q.map (Int.castRingHom L)).eval x - (Q.map (Int.castRingHom L)).eval s) < 1 := by
  have hxs : x - s ∈ W := (W.valuation_le_one_iff _).1 hv.le
  have hx : x ∈ W := by simpa using W.add_mem _ _ hxs hs
  obtain ⟨y, hy⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : W) ⟨s, hs⟩ (Q.map (Int.castRingHom W))
  have h2 := congrArg W.subtype hy
  rw [map_sub, map_mul] at h2
  have e1 := LtL_C_ev W Q ⟨x, hx⟩
  have e2 := LtL_C_ev W Q ⟨s, hs⟩
  have key : (Q.map (Int.castRingHom L)).eval x - (Q.map (Int.castRingHom L)).eval s = (x - s) * (y : L) := by
    rw [← e1, ← e2]; exact h2
  rw [key, map_mul]
  exact (mul_le_of_le_one_right' (W.valuation_le_one y)).trans_lt hv
end D
end PadicSections.G.LocalCurveModels
