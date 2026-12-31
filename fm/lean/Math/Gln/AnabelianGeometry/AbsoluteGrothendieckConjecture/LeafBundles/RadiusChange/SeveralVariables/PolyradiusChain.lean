import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.AtMostOneCoordinate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.IntermediatePolyradius

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

def chainPolyradius (g : ℕ) (r r' : ℝ) (t : ℕ) : Fin g → ℝ := fun j => if (j : ℕ) < t then r' else r

variable {g : ℕ} {r r' : ℝ}

theorem chainPolyradius_vals (t : ℕ) (j : Fin g) : chainPolyradius g r r' t j = r ∨ chainPolyradius g r r' t j = r' := by
  unfold chainPolyradius; split_ifs <;> simp

theorem chainPolyradius_bounds (hrr : r' ≤ r) (t : ℕ) (j : Fin g) :
    r' ≤ chainPolyradius g r r' t j ∧ chainPolyradius g r r' t j ≤ r := by
  unfold chainPolyradius; split_ifs <;> exact ⟨by linarith, by linarith⟩

theorem chainPolyradius_pos (hr' : 0 < r') (hrr : r' ≤ r) (t : ℕ) (j : Fin g) : 0 < chainPolyradius g r r' t j :=
  hr'.trans_le (chainPolyradius_bounds hrr t j).1

theorem chainPolyradius_le (hrr : r' ≤ r) (t : ℕ) (j : Fin g) :
    chainPolyradius g r r' (t + 1) j ≤ chainPolyradius g r r' t j := by
  unfold chainPolyradius; split_ifs with h1 h2 h2
  · exact le_rfl
  · exact hrr
  · omega
  · exact le_rfl

theorem chainPolyradius_ne {t : ℕ} {j : Fin g} (h : chainPolyradius g r r' (t + 1) j ≠ chainPolyradius g r r' t j) :
    (j : ℕ) = t := by
  unfold chainPolyradius at h; split_ifs at h with h1 h2 h2
  · exact absurd rfl h
  · omega
  · omega
  · exact absurd rfl h

theorem chainPolyradius_zero (j : Fin g) : chainPolyradius g r r' 0 j = r := by
  simp [chainPolyradius]

theorem chainPolyradius_last (j : Fin g) : chainPolyradius g r r' g j = r' := by
  simp [chainPolyradius, j.isLt]

theorem radiusChange_chain {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (hmid : intermediatePolyradiusData) (hone : radiusChangeAtMostOneCoord)
    (hr' : 0 < r') (hrr : r' ≤ r) (hr1 : r < 1) (har : ∃ a : C', ‖a‖ = r) (har' : ∃ a : C', ‖a‖ = r')
    {n m : ℕ} [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C')
    (hdb : ∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)
    (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m)
    (hXD : ∀ f, (X.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f)
    (hε0 : 0 < X.ε0) (hε1 : X.ε0 < 1) (hc0 : ∃ c0 : C', ‖c0‖ = X.ε0) (hκ : ‖κ‖ / r' ≤ X.ε0)
    {b : Fin m → (Fin n → tateGaussField C' g (fun _ : Fin g => r))}
    {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g (fun _ : Fin g => r)))} (hst : X.IsStable b A)
    (k : ℕ) (q : MvPowerSeries (Fin g) C') (hq : q ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r))
    (hq1 : polyradiusGaussNorm (fun _ : Fin g => r) q ≤ 1)
    (hqc : ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨q, hq⟩ -
        (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ X.ε0) (t : ℕ) :
    ∀ [Fact (∀ j, 0 < chainPolyradius g r r' t j)] (W : gaussPointOperatorData (C' := C') (chainPolyradius g r r' t) n m),
    (∀ f, (W.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ l j, (W.e l j : MvPowerSeries (Fin g) C') = X.e l j) →
    (∀ j l, (W.U (W.col j) l : MvPowerSeries (Fin g) C') = X.U (X.col j) l) →
    W.ε0 = X.ε0 →
    ∀ b' A', W.IsStable b' A' → ∀ (hq' : q ∈ polyradiusTateAlgebra C' g (chainPolyradius g r r' t)),
      ‖algebraMap (polyradiusTateAlgebra C' g (chainPolyradius g r r' t)) (tateGaussField C' g (chainPolyradius g r r' t)) ⟨q, hq'⟩ -
        (A'.charpoly.coeff k : tateGaussField C' g (chainPolyradius g r r' t))‖ ≤ W.ε0 := by
  induction t with
  | zero =>
    intro _ W hWD hWe hWU hWε b' A' hst' hq'
    exact hone C' g r r' hr' hrr hr1 har har' n m d κ hdb (fun _ => r) (chainPolyradius g r r' 0)
      (fun _ => Or.inl rfl) (chainPolyradius_vals 0) (fun j => (chainPolyradius_zero j).le)
      (fun j _ hj => absurd (chainPolyradius_zero j) hj) X W hXD hWD hWe hWU
      (fun l j => (X.e l j).2) (fun j l => (X.U (X.col j) l).2) hWε.symm hε0 hε1 hc0 hκ b A hst b' A' hst'
      k q hq hq' hq1 hqc
  | succ t ih =>
    intro _ W' hW'D hW'e hW'U hW'ε b' A' hst' hq'
    have : Fact (∀ j, 0 < chainPolyradius g r r' t j) := ⟨chainPolyradius_pos hr' hrr t⟩
    obtain ⟨W, hWε, hWe, hWD, hWU⟩ := hmid C' g r r' hr' hrr n m d κ hdb X hXD hκ (chainPolyradius g r r' t)
      (chainPolyradius_bounds hrr t)
    obtain ⟨bW, AW, hstW, -⟩ := W.exists_stable
    have hres := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (chainPolyradius g r r' t)
      (chainPolyradius_pos hr' hrr t) (fun j => (chainPolyradius_bounds hrr t j).2)
    have hqt : q ∈ polyradiusTateAlgebra C' g (chainPolyradius g r r' t) := hres.1 hq
    have h1 := ih W hWD hWe hWU hWε bW AW hstW hqt
    exact hone C' g r r' hr' hrr hr1 har har' n m d κ hdb (chainPolyradius g r r' t) (chainPolyradius g r r' (t + 1))
      (chainPolyradius_vals t) (chainPolyradius_vals (t + 1)) (chainPolyradius_le hrr t)
      (fun j l hj hl => Fin.ext ((chainPolyradius_ne hj).trans (chainPolyradius_ne hl).symm)) W W' hWD hW'D
      (fun l j => (hW'e l j).trans (hWe l j).symm) (fun j l => (hW'U j l).trans (hWU j l).symm)
      (fun l j => by rw [hWe]; exact (X.e l j).2) (fun j l => by rw [hWU]; exact (X.U (X.col j) l).2)
      (hWε.trans hW'ε.symm) (by rw [hWε]; exact hε0) (by rw [hWε]; exact hε1) (by rw [hWε]; exact hc0)
      (by rw [hWε]; exact hκ) bW AW hstW b' A' hst' k q hqt hq' ((hres.2 q hq).trans hq1) h1

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
