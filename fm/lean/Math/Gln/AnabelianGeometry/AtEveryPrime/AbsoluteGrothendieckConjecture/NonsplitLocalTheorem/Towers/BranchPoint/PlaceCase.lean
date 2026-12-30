import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.PlaceCaseReduction


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.LargerGroup₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
  AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductExtension.W82.Ff AbsoluteGrothendieck.CrossedProductExtension.W82.En Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tendsto_ept_zero_and_exists_valuation_lt₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {g : Fin (M'.d + 1) → T.KK} {𝒰 : Ultrafilter ℕ} {io : ℕ → (T.KK →+* z'.G.CC)} {q : ℕ → z'.G.De → X.F}
    (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (hz' : (L0.PtAtEveryPrime.AlgAtEveryPrime z') A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) (hne : ∃ j, g (s.ι j) ≠ 0)
    (hU : (𝒰 : Filter ℕ) ≤ atTop)
    (hev : ∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0)
    (O : Place (Qb p) T.KK) (hO : TendsToPlace 𝒰 (fun N => io N) O)
    (hOb : ∀ a, a ∈ O.1 ↔ ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N a‖ ≤ C) :
    (∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
      ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l) := by
  classical
  have hV : IsOpen (M'.V : Set X.F) := M'.ex.1
  haveI := (h.h.gal X A T.toPre0AtEveryPrime M'.V hV).1
  obtain ⟨b, hb⟩ := exists_place_below_level_atEveryPrime h.h.gal T.toPre0AtEveryPrime hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have hdt : dx (Qb p) (T.M M'.V) t ≠ 0 := dx_ne_zero_of_uniformiser b ht
  obtain ⟨ν, hν⟩ := ((h.h.gal X A T.toPre0AtEveryPrime M'.V hV).2.2.2.2.2.1 O).2.exists
  obtain ⟨Dx, hDx, hDxM⟩ := (h.h.om X A T M'.V hV).2
  have hw := (h.span X A M' z' hz').1
  set gF : Fin (M'.d + 1) → T.M M'.V := fun l => ⟨g l, mem_M_of_Om₂_atEveryPrime h.h.gal h.h.om T hV (hw l) (hg l)⟩ with hgFd
  set Gf : Fin (M'.d + 1) → T.M M'.V := fun l => gF l / dx (Qb p) (T.M M'.V) t with hGfd
  set ioF : ℕ → (T.M M'.V →+* z'.G.CC) := fun N => (io N).comp (algebraMap (T.M M'.V) T.KK) with hioF
  have hGg : ∀ l, Gf l * dx (Qb p) (T.M M'.V) t = gF l := fun l => div_mul_cancel₀ _ hdt
  have hgF : ∀ N l, io N (g l) = ioF N (Gf l) * ioF N (dx (Qb p) (T.M M'.V) t) := fun N l => by
    rw [← map_mul, hGg]; rfl
  have hov : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ s : Qb p,
      ioF N (algebraMap (Qb p) (T.M M'.V) s) = z'.G.io (algebraMap (Qb p) ℂ_[p] s) := by
    filter_upwards [hev] with N hN
    intro s
    show io N ((algebraMap (Qb p) (T.M M'.V) s : T.M M'.V) : T.KK) = _
    rw [AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.coe_algebraMap_M_atEveryPrime]; exact hN.1.1 s
  have hlim : ∀ w, b.1.valuation w < 1 → Tendsto (fun N => ioF N w) 𝒰 (𝓝 0) := fun w hw' => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (hO _).1 ((AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.valuation_lt_one_iff_of_comap₃_atEveryPrime T.toPre0AtEveryPrime hb w).1 hw')
  have hbd : ∀ w ∈ b.1, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖ioF N w‖ ≤ C := fun w hw' => by
    rw [← hb] at hw'
    exact (hOb _).1 hw'
  have hgne : ∀ l, g l ≠ 0 → Gf l ≠ 0 := fun l hl => div_ne_zero (fun e => hl (congrArg Subtype.val e)) hdt
  have hne' : ∃ j, Gf (s.ι j) ≠ 0 := let ⟨j, hj⟩ := hne; ⟨j, hgne _ hj⟩
  have hδ : ∀ N, ioF N (dx (Qb p) (T.M M'.V) t) ≠ 0 := fun N => (map_ne_zero _).2 hdt
  have hz0 : ∀ᶠ N in (𝒰 : Filter ℕ),
      ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * ioF N (Gf l)) = 0 := by
    filter_upwards [hev] with N hN
    have k := (ept_eq_neg_mul_div_sum_scalingFactor_atEveryPrime h T s hz' hg hne hN.1 hN.2).1
    have k2 : ioF N (dx (Qb p) (T.M M'.V) t) *
        ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * ioF N (Gf l)) =
          ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io N (g l)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hgF N l]; ring
    exact (mul_eq_zero.1 (k2.trans k)).resolve_left (hδ N)
  have hpole : ∀ l, Gf l ≠ 0 → -1 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l) := fun l hl => by
    have k := (Om_value_at_generator_atEveryPrime h.h.gal h.h.om T hV (hw l) (g := gF l) (hg l) hb hν ht).2.2
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul b hl ht.1, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_unif b ht] at k
    omega
  refine ⟨fun j k => ?_, ?_⟩
  · have tP := (tendsto_mul_div_derivative_sum_zero z'.G b 𝒰 ioF hov hlim s.ι hU hbd ht Gf hne' hz0 hpole j k).neg
    rw [neg_zero] at tP
    refine tP.congr' ?_
    filter_upwards [hev, hz0] with N hN hZ
    obtain ⟨-, k2⟩ := (ept_eq_neg_mul_div_sum_scalingFactor_atEveryPrime h T s hz' hg hne hN.1 hN.2).2 Dx hDx
    rw [k2 j k]
    have hD : ∀ l, io N (Dx (g l)) = ioF N (Gf l) * ioF N (dx (Qb p) (T.M M'.V) (dx (Qb p) (T.M M'.V) t)) +
        ioF N (dx (Qb p) (T.M M'.V) t) ^ 2 * ioF N (derivativeWrtParameter p t (Gf l)) := fun l => by
      have e1 : Dx (g l) = ((dx (Qb p) (T.M M'.V) (gF l) : T.M M'.V) : T.KK) := hDxM (gF l)
      have e2 : dx (Qb p) (T.M M'.V) (gF l) = Gf l * dx (Qb p) (T.M M'.V) (dx (Qb p) (T.M M'.V) t) +
          dx (Qb p) (T.M M'.V) t ^ 2 * derivativeWrtParameter p t (Gf l) := by
        rw [← hGg l, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivativeWrtParameter]
        field_simp
      rw [e1, ← map_pow (ioF N), ← map_mul (ioF N), ← map_mul (ioF N), ← map_add (ioF N), ← e2]
      rfl
    simp only [hD, hgF N]
    have e3 : ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l *
        (ioF N (Gf l) * ioF N (dx (Qb p) (T.M M'.V) (dx (Qb p) (T.M M'.V) t)) +
          ioF N (dx (Qb p) (T.M M'.V) t) ^ 2 * ioF N (derivativeWrtParameter p t (Gf l)))) = ioF N (dx (Qb p) (T.M M'.V) t) ^ 2 *
        ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * ioF N (derivativeWrtParameter p t (Gf l))) := by
      rw [← zero_add (_ * ∑ l, _), ← mul_zero (ioF N (dx (Qb p) (T.M M'.V) (dx (Qb p) (T.M M'.V) t))), ← hZ,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e3]
    by_cases hS : ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * ioF N (derivativeWrtParameter p t (Gf l))) = 0
    · simp [hS]
    · have := hδ N
      field_simp
  · obtain ⟨l, hl, hlt⟩ := exists_ord_lt_leading_order z'.G b 𝒰 ioF hov hlim s.ι hU hbd Gf hne' hz0
    have hgl : g l ≠ 0 := fun e => hl (by show gF l / _ = 0; rw [show gF l = 0 from Subtype.ext e, zero_div])
    refine ⟨l, fun j => ?_⟩
    by_cases hj : g (s.ι j) = 0
    · rw [hj, map_zero]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hgl)
    · rw [AbsoluteGrothendieck.CrossedProductExtension.W82.G3.valuation_lt_iff_valuation_div_lt_one]
      refine ⟨hgl, ?_⟩
      have e : g (s.ι j) / g l = ((Gf (s.ι j) / Gf l : T.M M'.V) : T.KK) := by
        rw [div_div_div_cancel_right₀ hdt]; rfl
      rw [e]
      refine (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.valuation_lt_one_iff_of_comap₃_atEveryPrime T.toPre0AtEveryPrime hb _).1 ?_
      rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.val_lt_one_iff]
      right
      rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_div b (hgne _ hj) hl]
      have := hlt j (hgne _ hj)
      omega

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.LargerGroup₂

end
