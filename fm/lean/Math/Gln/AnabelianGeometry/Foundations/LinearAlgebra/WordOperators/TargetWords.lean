import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TargetDigitWords
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RankOneCoefficient
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.IdempotentBasis
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.RankOneBlock

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet TruncatedWittModel IdempotentCornerMaps WordOperatorAppend PsiRankOne IdempotentBasisDescent RankOneBlock

theorem targetIdempotentWordExists_of_model (h0 : IdempotentCornerMaps.S0) (hR : Hzk.R1c) : TargetIdempotentWordExists := by
  intro p _ K _ X hX om hA W0 Mv hW0 hAx hTr hTg ka m hm1 hmk g hg0 hgq hgG hgI
  classical
  obtain ⟨-, hfl, -, -⟩ := hR p K X hX om hA W0 hW0
  have hunit : ∀ (κ : ℕ) (w : W0),
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) w : PowerQuotientRing W0 (p : W0) 1) ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) w : PowerQuotientRing W0 (p : W0) κ) := by
    intro κ w hw
    rcases hW0.2.2.2 w with hu | hd
    · exact hu.map _
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.2
        (by rw [pow_one]; exact Ideal.mem_span_singleton.2 hd)) hw
  obtain ⟨⟨Lr, hLrL, hLr2, hLrs, hLrb, hSnz, ⟨u0, hu0, hu0S, hu0r⟩, ⟨uG, huG, huGG, huGLr⟩⟩, hSL⟩ := hTg
  obtain ⟨eF, hFF, heF, bF, hbF⟩ := idem_basis h0 Mv hAx hfl (BackgroundLetterSet X) u0 hu0 hu0S 1 hu0r
  obtain ⟨eE, hEF, heE, bE, hbE⟩ :=
    idem_basis h0 Mv hAx hfl (GapLetters X) uG huG huGG 2 (by rw [huGLr]; exact hLr2)
  obtain ⟨uF, huF, huFS, hFw⟩ := hFF ka
  obtain ⟨uE, huE, huEG, hEw⟩ := hEF ka
  obtain ⟨n, rfl⟩ : ∃ n, ka = n + 1 := ⟨ka - 1, by omega⟩
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) (n + 1)) := (hfl (n + 1) (by omega)).2
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (hfl 1 le_rfl).2
  have hq : 0 < qq X := by have := WittIntegralReciprocalRoots.q_gt_two p X hX; omega
  let lift : (Fin 3 → ℕ) → SiV X := fun l w => ⟨l w % qq X, Nat.mod_lt _ hq⟩
  let vw : SiV X → (Fin 3 → ℕ) := fun a w => (a w).val
  have hvw : Function.Injective vw := by
    intro a b h; funext w; exact Fin.ext (congrFun h w)
  let ug' : Fin X.J → List (SiV X) := fun j => (g j).map lift
  have hug : ∀ j, (ug' j).map vw = g j := by
    intro j
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g j)]
    apply List.map_congr_left
    intro l hl; funext w
    simp [lift, vw, Nat.mod_eq_of_lt (hgq j l hl w)]
  have hmidG : ∀ d ∈ (List.finRange X.J).flatMap ug', d ∈ GapLetters X := by
    intro d hd
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hd
    exact hgG j (ug' j) (hug j) d hj
  have hLrT : ∀ u : List (SiV X), ∀ z ∈ (Lr : Set (Mv.A 1)), Mv.ModelWordOperator 1 u z ∈ (Lr : Set (Mv.A 1)) := by
    intro u; induction u with
    | nil => intro z hz; simpa [tw_nil] using hz
    | cons d u ih => intro z hz; rw [tw_cons, Module.End.mul_apply]; exact ih _ (hLrs d z hz)
  have hLrI : ∀ u : List (SiV X), (∀ d ∈ u, d ∈ GapLetters X) →
      ∀ z ∈ (Lr : Set (Mv.A 1)), Mv.ModelWordOperator 1 u z = 0 → z = 0 := by
    intro u; induction u with
    | nil => intro _ z _ h; simpa [tw_nil] using h
    | cons d u ih =>
      intro hu z hz h
      rw [tw_cons, Module.End.mul_apply] at h
      have h1 := ih (fun d' hd' => hu d' (List.mem_cons_of_mem _ hd')) _ (hLrs d z hz) h
      exact (hLrb d (hu d (by simp))).injOn hz Lr.zero_mem (by rw [h1, map_zero])
  have hE1 : ∀ z ∈ (Lr : Set (Mv.A 1)), Mv.ModelWordOperator 1 uE z = z := by
    intro z hz
    have hz' : z ∈ (LinearMap.range (eE 1)).map (Mv.L 1).subtype := by
      rw [(heE 1).2, huGLr]; exact hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz'
    obtain ⟨y', rfl⟩ := LinearMap.mem_range.1 hy
    simp only [Submodule.subtype_apply]
    rw [← hEw 1 (by omega)]
    show ((eE 1 (eE 1 y') : Mv.L 1) : Mv.A 1) = ((eE 1 y' : Mv.L 1) : Mv.A 1)
    rw [← Module.End.mul_apply, (heE 1).1]
  have hdb := down_b Mv eE bE hbE n
  have hlift : ∀ z ∈ (Lr : Set (Mv.A 1)), ∃ c : Fin 2 → W0,
      z = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) (c 0) : PowerQuotientRing W0 (p : W0) 1) •
          down Mv n ((bE (n + 1) 0 : Mv.L (n + 1)) : Mv.A (n + 1)) +
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) (c 1) : PowerQuotientRing W0 (p : W0) 1) •
          down Mv n ((bE (n + 1) 1 : Mv.L (n + 1)) : Mv.A (n + 1)) := by
    intro z hz
    have hz' : z ∈ (LinearMap.range (eE 1)).map (Mv.L 1).subtype := by
      rw [(heE 1).2, huGLr]; exact hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz'
    obtain ⟨c0, hc0⟩ := Ideal.Quotient.mk_surjective ((bE 1).repr ⟨y, hy⟩ 0)
    obtain ⟨c1, hc1⟩ := Ideal.Quotient.mk_surjective ((bE 1).repr ⟨y, hy⟩ 1)
    refine ⟨![c0, c1], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdb 0, hdb 1, hc0, hc1]
    have hs := (bE 1).sum_repr ⟨y, hy⟩
    rw [Fin.sum_univ_two] at hs
    have h2 := congrArg (fun q : LinearMap.range (eE 1) => ((q : Mv.L 1) : Mv.A 1)) hs
    simp only [Submodule.coe_add, Submodule.coe_smul] at h2
    rw [Submodule.subtype_apply]
    exact h2.symm
  have hrk : Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (eE 1)) = 2 := by
    rw [Module.finrank_eq_card_basis (bE 1), Fintype.card_fin]
  obtain ⟨a, hdet, ha⟩ := pick_a Mv hAx n (hunit (n + 1)) (eF (n + 1)) (eE (n + 1)) (bF (n + 1))
    (bE (n + 1)) uF uE ((List.finRange X.J).flatMap ug') (hFw (n + 1) le_rfl) (hEw (n + 1) le_rfl)
    (Lr : Set (Mv.A 1)) hE1 (hLrT uF) (hLrT _) (hLrI _ hmidG) (hSnz uF huF huFS) hlift
    (Ideal.Quotient.mk _ ((p : W0) ^ m))
  obtain ⟨gg, hgg, hgga⟩ := hSL eE hEF (fun κ => (heE κ).1) hrk (n + 1) a hdet
  obtain ⟨ug, hug0, hugG, hgw⟩ := hgg (n + 1)
  refine ⟨uF.map vw, (uE ++ ug ++ uE).map vw, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl w; obtain ⟨a', _, rfl⟩ := List.mem_map.1 hl; exact (a' w).isLt
  · intro l hl w; obtain ⟨a', _, rfl⟩ := List.mem_map.1 hl; exact (a' w).isLt
  · intro u hu a' ha'
    have : u = uE ++ ug ++ uE := List.map_injective_iff.2 hvw hu
    subst this
    simp only [List.mem_append] at ha'
    rcases ha' with (h | h) | h
    exacts [huEG a' h, hugG a' h, huEG a' h]
  · refine ⟨by simpa using huF, fun u hu => ?_⟩
    have : u = uF := List.map_injective_iff.2 hvw hu
    rw [this]
    exact ⟨huFS, fun κ _ hκ2 => rank_one Mv hAx (n + 1) eF (fun κ => (heF κ).1) bF uF hFw κ hκ2⟩
  · refine ⟨(p : W0) ^ m, by simp, ?_⟩
    intro N hN ub uf hub huf x hx
    have huf' : uf = uF := List.map_injective_iff.2 hvw huf
    have hub2 : ub.map vw = uF.map vw ++ repeatedMiddleBlock X.J g N ++ ((uE ++ ug ++ uE).map vw ++ uF.map vw) := hub
    have hub' : ub = uF ++ (List.finRange X.J).flatMap (fun j => (List.replicate N (ug' j)).flatten) ++
        ((uE ++ ug ++ uE) ++ uF) := by
      apply List.map_injective_iff.2 hvw
      rw [hub2]
      simp only [List.map_append, repeatedMiddleBlock, List.map_flatMap, List.map_flatten, List.map_replicate, hug]
    rw [hub', huf']
    have hmid : Mv.ModelWordOperator (n + 1) (uF ++ (List.finRange X.J).flatMap (fun j => (List.replicate N (ug' j)).flatten) ++
        ((uE ++ ug ++ uE) ++ uF)) x =
        Mv.ModelWordOperator (n + 1) (uF ++ (List.finRange X.J).flatMap ug' ++ ((uE ++ ug ++ uE) ++ uF)) x := by
      simp only [tw_append, Module.End.mul_apply]
      rw [tw_flatMap Mv hAx (n + 1) ug' (fun j => hgI j (ug' j) (hug j)) N hN (List.finRange X.J) _
        (tw_mem Mv hAx _ uF x hx)]
    rw [hmid]
    exact RankOneBlock.blk_eq Mv hAx n (eF (n + 1)) (eE (n + 1)) (gg (n + 1)) (bF (n + 1)) uF uE ug _
      (hFw (n + 1) le_rfl) (hEw (n + 1) le_rfl) (hgw (n + 1) le_rfl) (heE (n + 1)).1 a hgga _ ha x hx

end WordOperatorStatements
end G
end PadicSections
