import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Moving
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Polynomial
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Reduction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Centres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Part02
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Polynomials
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Reduction

set_option autoImplicit false

open Filter

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open TranscendenceDegreeOne.E MumfordTateTateForms.LG MumfordTateTateForms.LU.S

theorem Cut.smallCentres {K₀ K : IntermediateField ℚ ℂ} [NumberField K] {n g l k δ p m a : ℕ}
    [Fact p.Prime] {Φ : Raw K₀ n g} {A : AbcFoundations.Arith} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} (s : Bse c p) (Λ : s.π.Loc) (hΦ : MumfordTateTateForms.LG.Std Φ K l)
    {φ : MumfordTateTateForms.LG.RegK Φ K →+* ℂ_[p]}
    (hφ : ∀ᶠ j in c.UU, ∀ f : MumfordTateTateForms.LG.RegK Φ K, s.π.φ j ⟨f, (c.X j).le f.2⟩ = φ f)
    (h : ∀ᶠ j in c.UU, ∃ w : Fin m → MvPolynomial (Fin n) ℂ_[p],
      Cut.SmallQuotients φ (a * c.κ j ^ (c.E * 17)) w ∧
        ∀ u, Λ.w j u = 0 ∨ ∃ b, Λ.w j u = (w b : MvPowerSeries (Fin n) ℂ_[p])) :
    SmallCentres Λ := by
  obtain ⟨_, hnum⟩ := s.num
  filter_upwards [h, hφ, hnum, c.κ_top.eventually_gt_atTop a] with j ⟨w, hw, hΛ⟩ hφ hnum hκ
  have hsize : a * c.κ j ^ (c.E * 17) ≤ c.Q₀ j ^ 3 := by
    have := c.CE.2.1
    refine (Nat.mul_le_mul_right _ hκ.le).trans ?_
    rw [hnum.1, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨d, hd, hv, hf⟩ := hw.mono hΦ hsize
  refine ⟨⟨d, (c.X j).le d.2⟩, d.2, hd _ _, by rwa [hφ], fun u β => ?_⟩
  obtain ⟨f, hf, he⟩ :
      ∃ f, hasUniformTowerSize Φ K (c.Q₀ j ^ 3) f ∧ φ d * MvPowerSeries.coeff β (Λ.w j u) = φ f := by
    obtain hu | ⟨b, hu⟩ := hΛ u
    · exact ⟨0, hasUniformTowerSize_zero hΦ _, by simp [hu]⟩
    · exact hu ▸ hf b β
  exact ⟨⟨f, (c.X j).le f.2⟩, f.2, hf _ _, by rwa [hφ, hφ]⟩

theorem existsCut : ExistsCut := by
  intro K₀ n g l _ Φ K hfam hle hfin hζ _ p k δ E b d _ io z x e i U hk hz hK hx _ hd he hU
  have hΦ : MumfordTateTateForms.LG.Std Φ K l := ⟨hfam, hle, hfin⟩
  obtain ⟨-, hnorm, -, φ, hφ, hadj, -⟩ := valuesAtPointStatement_holds K₀ n g l Φ K hfam hle hfin hζ p io z x hz hK hx
  have hev : Cut.IsEvaluation io z x φ := ⟨hz, hK, hx, fun f => (hφ f).2.1, hadj⟩
  obtain ⟨J, _, m, a, cc, hJ, hcc, hpoly⟩ := hev.exists_polynomials hΦ hζ (j := 2 * k) (by omega)
    (E * 17) {i} hd (fun f => Cut.isAlgebraic_of_mem_adjoin (isAlgebraic_values_over_adjoin hΦ hz hx.1 hx.2.1)
      (hadj.le (IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩))) e U he hU
  choose t ht using FC.exists_tensor_coordinate_eq (g := g) (δ := δ)
  obtain ⟨m', hcut⟩ := FC.cutTail (MumfordTateTateForms.LU.S.truncatedSeriesPolynomial_of_moving_presentation MumfordTateTateForms.LU.S.truncatedSeriesMoving_holds MumfordTateTateForms.LU.S.polynomialPresentation_holds)
    MumfordTateTateForms.LU.S.truncatedSeriesMoving_holds SA.order_statement_holds K₀ n g l Φ K hfam hle hfin hζ p k δ E b io z x e i J m a cc φ
    (fun κ => Cut.SmallQuotients φ (a * κ ^ (E * 17))) hx hev.eq_val
    (fun i => ⟨hnorm i, value_extendZero_coordinate hfam io hz x i⟩) hcc <| hpoly.mono fun κ h M hM => by
      obtain ⟨w, hw, h⟩ := h M hM
      choose S T hS hshows hT using fun α => h (t α)
      exact ⟨w, S, T, hw, hw.rat (hev.apply_mem hΦ) fun f => (hφ f).1, hS, hshows,
        fun α β hβ => Eq.trans (by exact hT α β hβ)
          (congrArg (MvPowerSeries.coeff β) (ht α (FC.PadicSeriesRing p n) _)).symm⟩
  refine ⟨m', fun A Ax _ _ c s W hE hb hi hover hW hf => ?_⟩
  obtain ⟨χ, hcard, hχ⟩ := hcut A Ax c s W hE hb hi hover hW hf
  subst hE
  exact ⟨χ, hcard.trans_le hJ, Cut.smallCentres s χ.Λ hΦ
    (hover.2.2.2.2.mono fun j h f => (h _).trans (hev.eq_val f).symm) hχ⟩

end MainClauses.AnabelianReciprocity.ProP.Bound
