import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.PrincipalPullback
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.DifferenceNotPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.CoordinateIntegral
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierValuations
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem unifY {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (b : k)
    (hY : Val U Y 0) (hw : Val U w b) : IsUnif U Y ∧ ∀ U' : HPlace k F, Val U' Y 0 → Val U' w b → U' = U := by
  haveI := hA.2.2.1
  have hder : ev (RingHom.id k) 0 b (derivative (X ^ l - X - C (X ^ 2) : P2 k)) ≠ 0 := by
    simp only [ev, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero, eval₂_sub, eval₂_mul,
      eval₂_C, eval₂_X_pow, eval₂_one, coe_eval₂RingHom, CharP.cast_eq_zero]
    simp
  have h := smoothPoint_holds k F Y w (X ^ l - X - C (X ^ 2)) 0 b U (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA) hA.2.2.2.2.2.1
    (root_eq hA.2.2.2.2.2.2) hder hY hw
  rw [map_zero, sub_zero] at h
  exact h

theorem rootv {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (hY : Val U Y 0) :
    ∃ a : k, a ^ l = a ∧ Val U w a := by
  haveI := hA.2.2.2.1
  have hYm : Y ∈ U.1 := by
    have : U.1.valuation Y < 1 := by simpa [Val, PadicSections.V.IsValueAtPlace] using hY
    exact (U.1.valuation_le_one_iff _).1 this.le
  have hdeg := (PadicSections.V.CBaseT_base k F (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA)).2.2.2.2.2.1 U
  obtain ⟨a, ha⟩ := res U hdeg w (wmem hA U hYm)
  refine ⟨a, ?_, ha⟩
  haveI := hA.2.2.1
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI : CharP F l := charP_of_injective_algebraMap (algebraMap k F).injective l
  have hs := small U l hA.1.two_le _ ha
  have hY2 : U.1.valuation (Y ^ 2) < 1 := by
    have : U.1.valuation Y < 1 := by simpa [Val, PadicSections.V.IsValueAtPlace] using hY
    rw [map_pow]; exact pow_lt_one₀ zero_le' this (by norm_num)
  have he : algebraMap k F (a ^ l - a) = Y ^ 2 - ((w - algebraMap k F a) ^ l - (w - algebraMap k F a)) := by
    rw [sub_pow_char, ← hA.2.2.2.2.2.2]; simp only [map_sub, map_pow]; ring
  have hlt : U.1.valuation (algebraMap k F (a ^ l - a)) < 1 := by
    rw [he]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hY2 (hs ▸ ha))
  by_contra hne
  rw [valuation_const_eq_one U _ (sub_ne_zero.2 hne)] at hlt
  exact lt_irrefl 1 hlt

theorem vpt {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (a : k) (ha : a ^ l = a)
    (hY : Val U Y 0) (hw : Val U w a) (u : F) (hu : IsUnif U u) :
    U.1.valuation (w - algebraMap k F a) = U.1.valuation u ^ 2 := by
  have hU := (unifY hA U a hY hw).1
  have h1 : U.1.valuation Y = U.1.valuation u := le_antisymm (hu.2 Y hU.1) (hU.2 u hu.1)
  rw [← h1, ← map_pow, ← ident hA a ha, small U l hA.1.two_le _ hw]

theorem artinSchreier_valuation_off {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (a : k) (ha : a ^ l = a)
    (hw : w ∈ U.1) (hn : ¬ (Val U Y 0 ∧ Val U w a)) : U.1.valuation (w - algebraMap k F a) = 1 := by
  have hle : U.1.valuation (w - algebraMap k F a) ≤ 1 :=
    (U.1.valuation_le_one_iff _).2 (sub_mem hw (U.2.1 a))
  refine le_antisymm hle (not_lt.1 fun hlt => hn ⟨?_, hlt⟩)
  have h := small U l hA.1.two_le _ hlt
  rw [ident hA a ha, map_pow] at h
  show U.1.valuation (Y - algebraMap k F 0) < 1
  rw [map_zero, sub_zero]
  by_contra hge
  rw [not_lt] at hge
  have : 1 ≤ U.1.valuation Y ^ 2 := one_le_pow₀ hge
  rw [h] at this
  exact absurd hlt (not_lt.2 this)

theorem valuation_sub_const_of_not_mem (U : HPlace k F) (w : F) (hw : w ∉ U.1) (c : k) :
    U.1.valuation (w - algebraMap k F c) = U.1.valuation w := by
  have h1 : 1 < U.1.valuation w := by rw [← not_le, U.1.valuation_le_one_iff]; exact hw
  exact Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ((U.1.valuation_le_one_iff _).2 (U.2.1 c)) h1)
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierValuations
