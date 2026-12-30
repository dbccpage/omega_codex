import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.PointLimits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.Pullback

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem valuation_lt_one_iff_of_comap_eq₃_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {O : Place (Qb p) T.KK} {b : Place (Qb p) (T.M V)}
    (hb : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (a : T.M V) :
    b.1.valuation a < 1 ↔ O.1.valuation (a : T.KK) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₅, ← hb, ValuationSubring.mem_comap]
  have e1 : algebraMap (T.M V) T.KK a⁻¹ = (a : T.KK)⁻¹ := by
    rw [map_inv₀]
    rfl
  rw [e1]
  constructor
  · rintro (h0 | h0)
    · left; rw [h0]; rfl
    · right; exact h0
  · rintro (h0 | h0)
    · left; exact Subtype.ext h0
    · right; exact h0

theorem value_eq_of_limit_places_atEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io io' : ℕ → (T.KK →+* G.CC))
    (hOv : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsEmbeddingOverAlgClosure₃AtEveryPrime T G (io i) ∧ IsEmbeddingOverAlgClosure₃AtEveryPrime T G (io' i))
    {O O' : Place (Qb p) T.KK}
    (hl : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun i => ‖io i a‖) (hyperfilter ℕ) (𝓝 0))
    (hl' : ∀ a, O'.1.valuation a < 1 ↔ Tendsto (fun i => ‖io' i a‖) (hyperfilter ℕ) (𝓝 0))
    (a : T.KK) (γ γ' : Qb p) (heq : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), io i a = io' i a)
    (h1 : O.1.valuation (a - algebraMap (Qb p) T.KK γ) < 1)
    (h2 : O'.1.valuation (a - algebraMap (Qb p) T.KK γ') < 1) : γ = γ' := by
  have t1 : Tendsto (fun i => io i a) (hyperfilter ℕ) (𝓝 (G.io (algebraMap (Qb p) ℂ_[p] γ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine ((hl _).mp h1).congr' ?_
    filter_upwards [hOv] with i hi
    rw [map_sub, hi.1 γ]
  have t2 : Tendsto (fun i => io' i a) (hyperfilter ℕ) (𝓝 (G.io (algebraMap (Qb p) ℂ_[p] γ'))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine ((hl' _).mp h2).congr' ?_
    filter_upwards [hOv] with i hi
    rw [map_sub, hi.2 γ']
  have t3 := t1.congr' heq
  exact (algebraMap (Qb p) ℂ_[p]).injective (G.io.injective (tendsto_nhds_unique t3 t2))

theorem pullback_div_dx_eq_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (hFL : FiniteSetInFiniteExtension p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ}
    (G : GaussField₂ p n) (T : PreAtEveryPrime A) (io io' : T.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {τ : T.KK} (hτ : io τ = io' τ) (hDτ : Dx τ ≠ 0)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : T.KK} (hg : T.IsFormOfHomomorphism M.V w g) :
    io (g / Dx τ) = io' (g / Dx τ) := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -, hnz⟩ := hFL n G {io T.x, io' T.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨k, hk⟩ := hnz _ hx hP.2.1
  have P1 := ((h.pnt X A T.toPre0AtEveryPrime).2 n G io hP.1 hP.2.1).2 L x0 F hL D hx hD
  obtain ⟨L', x1, F', hL', D', hLL', hsub', hD', hagree⟩ := P1.2.1 {τ}
  have hτL : io τ ∈ L' := hsub' τ (Finset.mem_singleton_self τ)
  have hxL : io T.x ∈ L' := hLL' hx
  have hxL' : io' T.x ∈ L' := hLL' hx'
  have c1 := (((h.pnt X A T.toPre0AtEveryPrime).2 n G io hP.1 hP.2.1).2 L' x1 F' hL' D' hxL hD').2.2.2 Dx hDx τ hτL k
  have c2 := (((h.pnt X A T.toPre0AtEveryPrime).2 n G io' hP'.1 hP'.2.1).2 L' x1 F' hL' D' hxL' hD').2.2.2 Dx hDx τ
    (hτ ▸ hτL) k
  have e1 := pullback_mul_derivation_eq_of_same_class_atEveryPrime h hSp M hfull G T T io io' q q' hP hP' hE L' x1 F' hL' D' hxL hxL' hD' hw hg hg k
  rw [hagree k _ hx] at e1 c1
  rw [← hτ] at c2
  have e2 : io (Dx τ) * D k (io T.x) = io' (Dx τ) * D' k (io' T.x) := c1.symm.trans c2
  have hI : io (Dx τ) ≠ 0 := (map_ne_zero io).mpr hDτ
  have hβ : D' k (io' T.x) ≠ 0 := fun hb => by
    rw [hb, mul_zero] at e2
    exact mul_ne_zero hI hk e2
  have k1 : io g = io' g * (D' k (io' T.x) / D k (io T.x)) := by
    rw [← mul_div_assoc, eq_div_iff hk, e1]
  have k2 : io (Dx τ) = io' (Dx τ) * (D' k (io' T.x) / D k (io T.x)) := by
    rw [← mul_div_assoc, eq_div_iff hk, e2]
  rw [map_div₀, map_div₀, k1, k2, mul_div_mul_right _ _ (div_ne_zero hβ hk)]

end

end AbsoluteGrothendieck.TowerFormsPoints.S8
