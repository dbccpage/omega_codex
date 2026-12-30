import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.Laws

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] {g : ℕ}

theorem Coord.hasSubst {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z) : HasSubst Z :=
  hasSubst_of_constantCoeff_zero h.1
theorem coord_inv {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z) :
    ∃ W : Fin g → MvPowerSeries (Fin g) K, Coord W ∧ (∀ i, subst Z (W i) = X i) ∧
      ∀ i, subst W (Z i) = X i :=
  co_inv h
theorem Coord.inj {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    {f f' : MvPowerSeries (Fin g) K} (e : subst Z f = subst Z f') : f = f' :=
  co_inj h e
theorem coord_of_comp {Z Z' A : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    (h' : ∀ i, constantCoeff (Z' i) = 0) (hA : ∀ i, constantCoeff (A i) = 0)
    (e : ∀ i, Z i = subst Z' (A i)) : Coord Z' ∧ Coord A :=
  co_of_comp h h' hA e
theorem constantCoeff_subst_of_zero {σ τ : Type} [Fintype σ] {a : σ → MvPowerSeries τ K}
    (h0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ K) :
    constantCoeff (subst a f) = constantCoeff f :=
  co_cc_subst h0 f
theorem both_const {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (v : Fin g ⊕ Fin g) : constantCoeff (both Z v) = 0 :=
  co_both_const h v
theorem Coord.both_inj {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    {f f' : MvPowerSeries (Fin g ⊕ Fin g) K} (e : subst (both Z) f = subst (both Z) f') :
    f = f' :=
  co_both_inj h e
theorem inL_subst {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (f : MvPowerSeries (Fin g) K) : inL (subst Z f) = subst (both Z) (inL f) :=
  inL_subst_eq_subst_both h f
theorem inR_subst {Z : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (f : MvPowerSeries (Fin g) K) : inR (subst Z f) = subst (both Z) (inR f) :=
  co_inR_subst h f
theorem addV_subst {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (hF : ∀ i, constantCoeff (F i) = 0) (hL : Law Z F) (f : MvPowerSeries (Fin g) K) :
    addV (subst Z f) = subst (both Z) (subst F f) :=
  addV_subst_eq_subst_both h hF hL f
theorem both_comp {Z Z' A : Fin g → MvPowerSeries (Fin g) K}
    (h' : ∀ i, constantCoeff (Z' i) = 0) (hA : ∀ i, constantCoeff (A i) = 0)
    (e : ∀ i, Z i = subst Z' (A i)) (f : MvPowerSeries (Fin g ⊕ Fin g) K) :
    subst (both Z) f = subst (both Z') (subst (both A) f) :=
  co_both_comp h' hA e f
theorem law_unit {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (h : Coord Z)
    (hF : ∀ i, constantCoeff (F i) = 0) (hL : Law Z F) (i : Fin g) :
    subst (Sum.elim (fun l : Fin g => (X l : MvPowerSeries (Fin g) K)) (fun _ : Fin g => 0)) (F i) =
      X i :=
  co_law_unit h hF hL i

end

end AbsoluteGrothendieck.UltrametricPolydiscs
