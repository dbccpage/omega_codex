import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.PolyradiusChain

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

theorem charpoly_radius_change_of_coordinate (hmid : intermediatePolyradiusData) (hstep : radiusChangeCoordinate) : radiusChangeSameOperator := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m _ _ d κ hdb X Y hXD hYD hYe hYU hε hε0 hε1 hc0 hκ
    b A hst b' A' hst' k q hq hq' hq1 hqc
  have hone := radius_change_atMostOne_of_coordinate hstep
  have : Fact (∀ j, 0 < chainPolyradius g r r' g j) := ⟨chainPolyradius_pos hr' hrr g⟩
  obtain ⟨W, hWε, hWe, hWD, hWU⟩ := hmid C' g r r' hr' hrr n m d κ hdb X hXD hκ (chainPolyradius g r r' g)
    (chainPolyradius_bounds hrr g)
  obtain ⟨bW, AW, hstW, -⟩ := W.exists_stable
  have hres := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (chainPolyradius g r r' g)
    (chainPolyradius_pos hr' hrr g) (fun j => (chainPolyradius_bounds hrr g j).2)
  have hqg : q ∈ polyradiusTateAlgebra C' g (chainPolyradius g r r' g) := hres.1 hq
  have h1 := radiusChange_chain hmid hone hr' hrr hr1 har har' d κ hdb X hXD hε0 hε1 hc0 hκ hst k q hq hq1 hqc g
    W hWD hWe hWU hWε bW AW hstW hqg
  exact hone C' g r r' hr' hrr hr1 har har' n m d κ hdb (chainPolyradius g r r' g) (fun _ => r')
    (chainPolyradius_vals g) (fun _ => Or.inr rfl) (fun j => (chainPolyradius_last j).ge)
    (fun j _ hj => absurd (chainPolyradius_last j).symm hj) W Y hWD hYD
    (fun l j => (hYe l j).trans (hWe l j).symm) (fun j l => (hYU j l).trans (hWU j l).symm)
    (fun l j => by rw [hWe]; exact (X.e l j).2) (fun j l => by rw [hWU]; exact (X.U (X.col j) l).2)
    (hWε.trans hε) (by rw [hWε]; exact hε0) (by rw [hWε]; exact hε1) (by rw [hWε]; exact hc0)
    (by rw [hWε]; exact hκ) bW AW hstW b' A' hst' k q hqg hq' ((hres.2 q hq).trans hq1) h1

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
