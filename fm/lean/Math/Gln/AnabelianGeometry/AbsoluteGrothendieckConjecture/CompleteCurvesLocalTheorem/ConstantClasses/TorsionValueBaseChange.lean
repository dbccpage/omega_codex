import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.FieldDescent

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.L0 (ValAt)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {K K' : Type} [NontriviallyNormedField K] [CharZero K] [NontriviallyNormedField K'] [CharZero K']
  (φ : K →+* K') {h : ℕ} (β : (Fin h → ℤ_[p]) → K)

theorem exists_tors_addChar_eq_map [IsAlgClosed K] (ψ' : AddChar (Fin h → ℤ_[p]) K') (hψ : Tors (fun a => φ (β a)) ψ') :
    ∃ ψ : AddChar (Fin h → ℤ_[p]) K, Tors β ψ ∧ ∀ a, ψ' a = φ (ψ a) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := hψ
  have hr : ∀ a, ∃ c, φ c = ψ' a := fun a => by
    have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    refine (IsAlgClosed.splits (Polynomial.X ^ p ^ n - Polynomial.C (1 : K))).mem_range_of_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hN 1) ?_
    simp [hn a]
  choose c hc using hr
  refine ⟨⟨c, φ.injective (by simp [hc]), fun a b => φ.injective (by simp [hc, AddChar.map_add_eq_mul])⟩,
    ⟨⟨n, fun a => φ.injective ?_⟩, fun a ha => φ.injective ?_⟩, fun a => (hc a).symm⟩
  · show φ (c a ^ p ^ n) = φ 1
    rw [map_pow, map_one, hc, hn]
  · show φ (c a) = φ 1
    rw [map_one, hc, h0 a (by simp [ha])]

theorem valAt_map_eq₂ (hφ : ∀ a, ‖φ a‖ = ‖a‖) {ψ : AddChar (Fin h → ℤ_[p]) K} {ψ' : AddChar (Fin h → ℤ_[p]) K'}
    (hψ : ∀ a, ψ' a = φ (ψ a)) {f : PowerSeries K} (hf : Hol β f) {c : K} {c' : K'} (hc : ValAt β ψ f c)
    (hc' : ValAt (fun a => φ (β a)) ψ' (PowerSeries.map φ f) c') : c' = φ c := by
  obtain ⟨r0, h0⟩ := hc
  obtain ⟨r1, h1⟩ := hc'
  obtain ⟨T, g, h2, h3⟩ := hf (max (max r0 r1) 1) (lt_max_of_lt_right one_pos)
  rw [h0 (max (max r0 r1) 1) ((le_max_left _ _).trans (le_max_left _ _)) T g ⟨h2, h3⟩,
    h1 (max (max r0 r1) 1) ((le_max_right _ _).trans (le_max_left _ _)) T (fun a => PowerSeries.map φ (g a)) ⟨?_, fun a ha => ?_⟩]
  · simp only [map_sum, map_mul, hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  · rw [h2, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, es, es, ← PowerSeries.map_exp φ, PowerSeries.rescale_map]
  · simpa only [AbsoluteGrothendieck.L0.Conv, PowerSeries.coeff_map, hφ] using h3 a ha

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
