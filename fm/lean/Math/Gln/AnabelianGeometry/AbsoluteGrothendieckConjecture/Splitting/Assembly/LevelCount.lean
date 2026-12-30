import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightOneTheorem

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_lev_fin (h k : ℕ) : (Lev p h k).Finite := by
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have h1 : {z : ℂ_[p] | z ^ p ^ k = 1}.Finite := by
    refine (Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p])).finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRootsFinset hp] using hz
  refine (Set.Finite.pi' (fun _ : Fin h => h1)).subset fun z hz => ?_
  exact fun i => hz i

theorem as_lev_inv {h k : ℕ} {ζ : Fin h → ℂ_[p]} (hz : ζ ∈ Lev p h k) : ζ⁻¹ ∈ Lev p h k := fun i => by
  rw [Pi.inv_apply, inv_pow, hz i, inv_one]

theorem as_count {h : ℕ} (h2 : 2 ≤ h) (Z Bad : (Fin h → ℂ_[p]) → Prop)
    (hB : ∀ ζ, Tor p ζ → Bad ζ → ζ = 1 ∨ Z ζ ∨ Z ζ⁻¹)
    (hZ : ∃ c : ℕ, ∀ k : ℕ, Set.ncard {ζ | ζ ∈ Lev p h k ∧ Z ζ} * p ^ (2 * k) ≤ c * p ^ (k * h)) :
    ∃ c : ℕ, ∀ k : ℕ, Set.ncard {ζ | ζ ∈ Lev p h k ∧ Bad ζ} * p ^ (2 * k) ≤ c * p ^ (k * h) := by
  obtain ⟨c, hc⟩ := hZ
  refine ⟨1 + c + c, fun k => ?_⟩
  set S := {ζ | ζ ∈ Lev p h k ∧ Z ζ} with hS
  have hSf : S.Finite := (as_lev_fin h k).subset fun _ hz => hz.1
  have hsub : {ζ | ζ ∈ Lev p h k ∧ Bad ζ} ⊆ {1} ∪ S ∪ (fun x => x⁻¹) '' S := by
    rintro ζ ⟨hz, hb⟩
    rcases hB ζ ⟨k, hz⟩ hb with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨ζ⁻¹, ⟨as_lev_inv hz, h⟩, inv_inv ζ⟩
  have hle : Set.ncard {ζ | ζ ∈ Lev p h k ∧ Bad ζ} ≤ 1 + S.ncard + S.ncard := by
    refine (Set.ncard_le_ncard hsub (((Set.finite_singleton _).union hSf).union (hSf.image _))).trans ?_
    refine (Set.ncard_union_le _ _).trans (add_le_add ((Set.ncard_union_le _ _).trans ?_) (Set.ncard_image_le hSf))
    rw [Set.ncard_singleton]
  have h1 : p ^ (2 * k) ≤ p ^ (k * h) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by nlinarith)
  have h3 := hc k
  calc _ ≤ (1 + S.ncard + S.ncard) * p ^ (2 * k) := Nat.mul_le_mul_right _ hle
    _ ≤ _ := by nlinarith

theorem as_twelve (hCnt : Cnt_Cut p) (hVan : Van_Cut p) (hLnk : Lnk_Cut p) (hCob : Cob_Cut p) (hMea : Mea_Cut p)
    (hRank : Rank_Cut p) (hD1 : TraceFormAndProjector p) (hD2 : TraceFormSemiInvariantWeight p) (hExt : Ext_Cut p) : Twelve_Cut p := by
  intro A act U N T s hG hC h4 hr
  have hJ := hRank A act U N T s hG (by omega) hr
  obtain ⟨⟨m, a, lam, g, hT⟩, hP⟩ := hD1 A (2 * neg s) hG.1 (by omega) hr hJ
  obtain ⟨u, hu, hw⟩ := hD2 A act U N T s hG (by omega) hJ m a lam g hT
  have hL : OpenSubgroupModule.Lat p act N := hG.2.1.1.1
  have hp2 : p ≠ 2 := by have := hL.1; omega
  obtain ⟨a', hE, hol, hbd, hlk, hfin⟩ := hLnk A.h act N g u hL hT.2.2.1 hu
  have hv : ∀ ζ, Tor p ζ → evA p ζ a' = 0 := by
    refine hVan A.h N g a' ?_ hT.2.2.1 hE hol hbd ?_
    · obtain ⟨c, w, hli, hwt⟩ := hL.2.2.2.1
      refine ⟨c, fun l => (w l).toNat, hli, fun l => ?_⟩
      have h0 := hC.1 (w l) (c l) (hwt l) (hli.ne_zero l)
      rw [hL.2.2.2.2 (w l) (c l) (hwt l)]
      congr 1
      have : (((w l).toNat : ℤ) : ℂ_[p]) = (w l : ℂ_[p]) := by rw [Int.toNat_of_nonneg h0]
      exact_mod_cast this.symm
    · refine as_count (by omega) (fun ζ => ∀ I, ev p ζ (lam I) = 0) _ (fun ζ hζ hb => ?_)
        (hCnt A.h _ lam (by omega) hT.2.2.2.2.1)
      by_contra hn
      push Not at hn
      obtain ⟨γ, hγ, hW⟩ := hw ζ hζ hn.1 hn.2.1 hn.2.2
      exact hb ⟨γ, hγ, hlk ζ hζ γ hW⟩
  obtain ⟨H, hHG, hA, hM, hS⟩ := hfin hv
  have hnf : ∀ (H' : Subgroup (padicInertiaSubgroup p)) (y : Fin A.h → ℤ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H →
      (∀ σ ∈ H', y ᵥ* openActionMatrixEntry p act σ = y) → y = 0 := fun H' y ho hle hy =>
    hC.2.2 H' y ho (hle.trans hHG) fun σ hσ => hy σ hσ
  obtain ⟨f, hf, hfu⟩ := hCob hp2 A.h H (openActionMatrixEntry p act) u hA hM hS hnf
  obtain ⟨f, rfl⟩ := hf
  have hne : g * (f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) ≠ 0 := mul_ne_zero hT.2.2.1 (Units.ne_zero _)
  obtain ⟨c, y, hcy⟩ := hMea hp2 A.h H (openActionMatrixEntry p act) (fun σ => DeterminantFactorization.lin p (u σ)) _ hA
    (fun i => hM.1 (Finsupp.single i 1)) hne (fun σ hσ => by
      obtain ⟨Rm, hRm⟩ := ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 A.h A.h (openActionMatrixEntry p act σ)).1
      have e1 : Rm g = u σ * g := (hRm g).trans (hu σ (hHG hσ))
      have e2 := hfu σ hσ
      rw [← hRm] at e2 ⊢
      have e3 : Rm (f : padicIntMvPowerSeries p A.h) * Rm ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have e4 : (f : padicIntMvPowerSeries p A.h) * ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h) = 1 := Units.mul_inv f
      rw [map_mul, e1]
      linear_combination (g * ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h) *
        Rm ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h)) * e2 +
        (DeterminantFactorization.grp p (DeterminantFactorization.lin p (u σ)) * g * ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h)) * e3 -
        (u σ * g * Rm ((f⁻¹ : (padicIntMvPowerSeries p A.h)ˣ) : padicIntMvPowerSeries p A.h)) * e4) hnf
  have hc : c ≠ 0 := by rintro rfl; exact hne (by simpa using hcy)
  have hgy : IsUnit (DeterminantFactorization.grp p y) := by
    refine IsUnit.of_mul_eq_one (DeterminantFactorization.grp p (-y)) ?_
    rw [← (DeterminantFactorization.w64_GR p A.h).2.1, add_neg_cancel, (DeterminantFactorization.w64_GR p A.h).1]
  refine hExt A act U N T s hG hC h4 hr hJ (hP m a lam g hT ⟨c.valuation,
    MvPowerSeries.C ((PadicInt.unitCoeff hc : ℤ_[p]ˣ) : ℤ_[p]) * DeterminantFactorization.grp p y * (f : padicIntMvPowerSeries p A.h),
    (((PadicInt.unitCoeff hc).isUnit.map _).mul hgy).mul f.isUnit, ?_⟩)
  have e : g = MvPowerSeries.C c * DeterminantFactorization.grp p y * (f : padicIntMvPowerSeries p A.h) := by rw [← hcy, Units.inv_mul_cancel_right]
  rw [e]
  conv_lhs => rw [PadicInt.unitCoeff_spec hc]
  rw [map_mul, map_pow, map_natCast]
  ring

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
