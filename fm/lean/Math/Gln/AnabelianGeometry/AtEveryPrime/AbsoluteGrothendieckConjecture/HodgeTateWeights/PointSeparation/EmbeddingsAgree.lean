import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.EmbeddingsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.EmbeddingsOnConstants

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Xc : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime Xc} (T : R.Pre0AtEveryPrime A) (V : Subgroup Xc.F)
  [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {n : ℕ} (G : GaussField₂ p n)

theorem embeddings_agree_of_same_place_atEveryPrime (O : ValuationSubring G.CC) {y : G.CC} (hy : y ∉ G.C') (a : Qb p)
    (hOP : ∀ P : (Qb p)[X], eval₂ (constantsEmbedding G) y P ∈ O ∧ (P.eval a = 0 ↔ O.valuation (eval₂ (constantsEmbedding G) y P) < 1))
    (io1 io2 : T.KK →+* G.CC)
    (hio1 : ∀ s : Qb p, io1 (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hio2 : ∀ s : Qb p, io2 (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx1 : io1 T.x = y) (hx2 : io2 T.x = y) (b : Place (Qb p) (T.M V))
    (hb1 : ∀ w : T.M V, w ∈ b.1 ↔ io1 (w : T.KK) ∈ O) (hb2 : ∀ w : T.M V, w ∈ b.1 ↔ io2 (w : T.KK) ∈ O)
    (π : T.M V) (hπ : IsUnif b π) (hπv : (π : T.KK) = T.x - algebraMap (Qb p) T.KK a) :
    ∀ z ∈ T.M V, io1 z = io2 z := by
  set γ := O.valuation (y - constantsEmbedding G a) with hγ
  have hXa : eval₂ (constantsEmbedding G) y (X - C a) = y - constantsEmbedding G a := by simp
  have hγ1 : γ < 1 := by
    have := ((hOP (X - C a)).2).mp (by simp)
    rwa [hXa] at this
  have hγ0 : γ ≠ 0 := by
    rw [hγ, Ne, Valuation.zero_iff, sub_eq_zero]
    intro h; exact hy (h ▸ constantsEmbedding_mem_constants G a)
  have h1 : ∀ P : (Qb p)[X], P.eval a ≠ 0 → O.valuation (eval₂ (constantsEmbedding G) y P) = 1 := fun P hP =>
    le_antisymm ((O.valuation_le_one_iff _).mpr (hOP P).1) (not_lt.mp fun h => hP ((hOP P).2.mpr h))
  set φ := io1.comp (algebraMap (RatFunc (Qb p)) T.KK) with hφ
  have hφP : ∀ P : (Qb p)[X], φ (algebraMap (Qb p)[X] (RatFunc (Qb p)) P) = eval₂ (constantsEmbedding G) y P := fun P => by
    have := congrArg (fun f => f P) (comp_algebraMap_ratFunc_eq_eval_atEveryPrime T G io1 hio1 hx1)
    simp only [RingHom.comp_apply, coe_eval₂RingHom] at this
    exact this
  have hφ2 : io2.comp (algebraMap (RatFunc (Qb p)) T.KK) = φ := (comp_algebraMap_ratFunc_eq_of_same_point_atEveryPrime T G io1 io2 hio1 hio2 hx1 hx2).symm
  have hL : ∀ c ∈ φ.fieldRange, c ≠ 0 → ∃ m e : ℕ, O.valuation c = γ ^ m * γ⁻¹ ^ e := by
    rintro c ⟨r, rfl⟩ hc
    have hr : r ≠ 0 := by rintro rfl; exact hc (map_zero φ)
    exact exists_valuation_ratFunc_eq_pow_mul_inv_pow O (constantsEmbedding G) y a h1 φ hφP r hr
  have hev : ∀ io : T.KK →+* G.CC, (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
      io T.x = y → ∀ (N : ℕ) (w w' : T.M V) (P : (Qb p)[X]), w = aeval π P + π ^ N * w' →
      io (w : T.KK) = eval₂ (constantsEmbedding G) (y - constantsEmbedding G a) P + (y - constantsEmbedding G a) ^ N * io (w' : T.KK) := by
    intro io hio hx N w w' P hP
    have hp : io (π : T.KK) = y - constantsEmbedding G a := by rw [hπv, map_sub, hx, hio]; rfl
    have e1 : (w : T.KK) = aeval (π : T.KK) P + (π : T.KK) ^ N * (w' : T.KK) := by
      rw [hP, IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow]
      congr 1
      exact (aeval_algebraMap_apply T.KK π P).symm
    rw [e1, map_add, map_mul, map_pow, hp, aeval_def, hom_eval₂, hp, comp_algebraMap_eq_constantsEmbedding_atEveryPrime T G io hio]
  have main : ∀ w : T.M V, w ∈ b.1 → io1 (w : T.KK) = io2 (w : T.KK) := by
    intro w hw
    have hal : IsAlgebraic (RatFunc (Qb p)) (w : T.KK) :=
      IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic w)
    have ha1 : IsAlgebraic φ.fieldRange (io1 (w : T.KK)) := isAlgebraic_fieldRange_comp_map io1 hal
    have ha2 : IsAlgebraic φ.fieldRange (io2 (w : T.KK)) := by
      have := isAlgebraic_fieldRange_comp_map io2 hal
      rwa [hφ2] at this
    have hmem : io1 (w : T.KK) - io2 (w : T.KK) ∈ O := sub_mem ((hb1 w).mp hw) ((hb2 w).mp hw)
    have hsm : ∀ N : ℕ, O.valuation (io1 (w : T.KK) - io2 (w : T.KK)) ≤ γ ^ N := by
      intro N
      obtain ⟨P, w', hw', hP⟩ := exists_uniformiser_expansion b hπ N w hw
      rw [hev io1 hio1 hx1 N w w' P hP, hev io2 hio2 hx2 N w w' P hP, add_sub_add_left_eq_sub, ← mul_sub,
        map_mul, map_pow]
      calc γ ^ N * O.valuation (io1 (w' : T.KK) - io2 (w' : T.KK)) ≤ γ ^ N * 1 :=
            mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (sub_mem ((hb1 w').mp hw') ((hb2 w').mp hw')))
        _ = γ ^ N := mul_one _
    exact sub_eq_zero.mp (eq_zero_of_isAlgebraic_of_valuation_le_pow O φ.fieldRange γ hγ0 hγ1 hL (ha1.sub ha2) hmem hsm)
  intro z hz
  let w : T.M V := ⟨z, hz⟩
  rcases b.1.mem_or_inv_mem w with h | h
  · exact main w h
  · have := main w⁻¹ h
    rw [IntermediateField.coe_inv, map_inv₀, map_inv₀] at this
    exact inv_inj.mp this

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
