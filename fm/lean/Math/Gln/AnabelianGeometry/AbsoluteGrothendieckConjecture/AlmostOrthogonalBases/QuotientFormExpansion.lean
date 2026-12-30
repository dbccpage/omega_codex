import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TriangularLowerBound.Denominators

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

def quotientFormCoeff (dA : S.Ainf →+ S.Ainf) (e : S.Ainf) {k : ℕ} (g d e' : Fin k → S.Ainf)
    (cc : Fin k → Fin k → S.Ainf) (δ : S.Ainf) (i : Fin k) : S.Ainf :=
  (∏ l ∈ univ.erase i, d l * e' l) * e' i *
      (dA (g i * d i) * δ - g i * d i * dA δ + e * (g i * d i * δ)) +
    ∑ j ∈ univ.filter (fun j => i < j), g j * ((∏ l ∈ univ.erase j, d l * e' l) * (δ * cc j i))

theorem quotient_form_eq_sum_quotientFormCoeff {q k : ℕ} (Φ : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (dA : S.Ainf →+ S.Ainf)
    (hdm : ∀ x y : S.Ainf, dA (x * y) = dA x * y + x * dA y)
    (b : Fin k → Fin q → S.Ainf) (cc : Fin k → Fin k → S.Ainf) (d e : Fin k → S.Ainf)
    (e0 e1 δ : S.Ainf) (g : Fin k → S.Ainf)
    (hL : ∀ j, Φ (g j • b j) = dA (g j) • b j + g j • Φ (b j))
    (hΦ : ∀ j, e j • (d j • Φ (b j) - dA (d j) • b j - e0 • (d j • b j)) =
      ∑ i ∈ univ.filter (fun i => i < j), cc j i • b i) :
    (∏ l, d l * e l) • (δ • (Φ (∑ j, g j • b j) - e1 • ∑ j, g j • b j) -
        dA δ • ∑ j, g j • b j) =
      ∑ i, quotientFormCoeff dA (e0 - e1) g d e cc δ i • b i := by
  have hu : Φ (∑ j, g j • b j) = ∑ j, (dA (g j) • b j + g j • Φ (b j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hL j
  rw [hu]
  funext x
  have hdx : ∀ j, e j * (d j * Φ (b j) x - dA (d j) * b j x - e0 * (d j * b j x)) =
      ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x := by
    intro j
    have := congrFun (hΦ j) x
    simpa only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] using this
  have hP : ∀ j, (∏ l, d l * e l) = d j * e j * ∏ l ∈ univ.erase j, d l * e l := fun j =>
    (Finset.mul_prod_erase univ (fun l => d l * e l) (Finset.mem_univ j)).symm
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hswap : ∑ j, g j * (∏ l ∈ univ.erase j, d l * e l) * δ *
        ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x =
      ∑ i, (∑ j ∈ univ.filter (fun j => i < j),
        g j * ((∏ l ∈ univ.erase j, d l * e l) * (δ * cc j i))) * b i x := by
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j, ((∏ l ∈ univ.erase j, d l * e l) * e j *
          (dA (g j * d j) * δ - g j * d j * dA δ + (e0 - e1) * (g j * d j * δ)) * b j x +
        g j * (∏ l ∈ univ.erase j, d l * e l) * δ *
          ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x) :=
        Finset.sum_congr rfl fun j _ => by
          rw [← hdx j, hP j, hdm (g j) (d j)]
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [quotientFormCoeff]
      ring

end

end AbsoluteGrothendieck.UniformSenBounds.Core
