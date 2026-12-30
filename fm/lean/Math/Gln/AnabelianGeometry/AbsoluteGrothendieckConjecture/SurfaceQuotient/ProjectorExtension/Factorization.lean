import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.KoszulRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries

theorem exists_eq_X_smul_of_koszul_relations (L : SurfaceTowerFloor p ρ W) {i0 i1 i2 : Fin L.h} (h01n : i0 ≠ i1) (h02n : i0 ≠ i2) (h12n : i1 ≠ i2)
    (f0 f1 f2 : TT L) (h01 : (X i0 : padicIntMvPowerSeries p L.h) • f1 = (X i1 : padicIntMvPowerSeries p L.h) • f0)
    (h02 : (X i0 : padicIntMvPowerSeries p L.h) • f2 = (X i2 : padicIntMvPowerSeries p L.h) • f0)
    (h12 : (X i1 : padicIntMvPowerSeries p L.h) • f2 = (X i2 : padicIntMvPowerSeries p L.h) • f1) :
    ∃ m : TT L, f0 = (X i0 : padicIntMvPowerSeries p L.h) • m := by
  classical
  obtain ⟨b0, rfl⟩ := Submodule.mkQ_surjective _ f0
  obtain ⟨b1, rfl⟩ := Submodule.mkQ_surjective _ f1
  obtain ⟨b2, rfl⟩ := Submodule.mkQ_surjective _ f2
  have key : ∀ (a b : padicIntMvPowerSeries p L.h) (x y : L.P), a • cl L y = b • cl L x →
      ∃ c : padicIntMvPowerSeries p L.h, c • L.rel = a • y - b • x := by
    intro a b x y h
    have h' : cl L (a • y - b • x) = 0 := by rw [map_sub, map_smul, map_smul, h, sub_self]
    have hm : a • y - b • x ∈ Submodule.span (padicIntMvPowerSeries p L.h) {L.rel} := by
      rw [← Submodule.ker_mkQ (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel})]; exact h'
    exact Submodule.mem_span_singleton.mp hm
  obtain ⟨c01, hc01⟩ := key _ _ _ _ h01
  obtain ⟨c02, hc02⟩ := key _ _ _ _ h02
  obtain ⟨c12, hc12⟩ := key _ _ _ _ h12
  have hcoc : (X i0 : padicIntMvPowerSeries p L.h) • (c12 • L.rel) - (X i1 : padicIntMvPowerSeries p L.h) • (c02 • L.rel) +
      (X i2 : padicIntMvPowerSeries p L.h) • (c01 • L.rel) = 0 := by
    rw [hc12, hc02, hc01]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hab : ∃ α β : padicIntMvPowerSeries p L.h, c01 • L.rel = (X i0 * α + X i1 * β) • L.rel := by
    by_cases hr : L.rel = 0
    · exact ⟨0, 0, by simp [hr]⟩
    obtain ⟨j, hj⟩ : ∃ j, L.rel j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hr (funext hc)
    have hs : (X i0 * c12 - X i1 * c02 + X i2 * c01) * L.rel j = 0 := by
      have := congrFun hcoc j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    have hs0 := (mul_eq_zero.mp hs).resolve_right hj
    have h2 : (X i2 : padicIntMvPowerSeries p L.h) * c01 = X i0 * (-c12) + X i1 * c02 := by linear_combination hs0
    obtain ⟨α, β, h⟩ := ex_k2 h02n h12n h2
    exact ⟨α, β, by rw [h]⟩
  obtain ⟨α, β, hαβ⟩ := hab
  rw [hc01] at hαβ
  have hd : ∀ j, (X i0 : padicIntMvPowerSeries p L.h) ∣ b0 j + β * L.rel j := by
    intro j
    apply ex_k1 h01n (y := b1 j - α * L.rel j)
    have := congrFun hαβ j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  choose m' hm' using hd
  have hb0 : b0 = (X i0 : padicIntMvPowerSeries p L.h) • m' - β • L.rel := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hm' j
  have hrel : cl L L.rel = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)
  refine ⟨cl L m', ?_⟩
  show cl L b0 = _
  rw [hb0, map_sub, map_smul, map_smul, hrel, smul_zero, sub_zero]

theorem exists_quotBoundary_chain_eq_X (A : Act L V) (i : Fin L.h) : ∃ y : W, A.dT (A.D y) = (X i : padicIntMvPowerSeries p L.h) := by
  obtain ⟨v, hv, hab⟩ := L.onto (Pi.single i 1)
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [A.degree_distinguished_class]
  show th p (L.ab v) - 1 = X i
  rw [hab, show th p (Pi.single i (1 : ℤ_[p])) = 1 + X i from AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_single i]
  ring

theorem ex_fac (A : Act L V) (hh : 3 ≤ L.h) (G : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (hG : ∀ t, A.dT t = 0 → G t = 0) :
    ∃ m : TT L, ∀ t, G t = A.dT t • m := by
  let i0 : Fin L.h := ⟨0, by omega⟩
  let i1 : Fin L.h := ⟨1, by omega⟩
  let i2 : Fin L.h := ⟨2, by omega⟩
  obtain ⟨y0, hy0⟩ := exists_quotBoundary_chain_eq_X A i0
  obtain ⟨y1, hy1⟩ := exists_quotBoundary_chain_eq_X A i1
  obtain ⟨y2, hy2⟩ := exists_quotBoundary_chain_eq_X A i2
  have hrl : ∀ (a b : Fin L.h) (ya yb : W), A.dT (A.D ya) = X a → A.dT (A.D yb) = X b →
      (X a : padicIntMvPowerSeries p L.h) • G (A.D yb) = (X b : padicIntMvPowerSeries p L.h) • G (A.D ya) := by
    intro a b ya yb ha hb
    have h0 : A.dT ((X a : padicIntMvPowerSeries p L.h) • A.D yb - (X b : padicIntMvPowerSeries p L.h) • A.D ya) = 0 := by
      rw [map_sub, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have h := hG _ h0
    rw [map_sub, map_smul, map_smul, sub_eq_zero] at h
    exact h
  obtain ⟨m, hm⟩ := exists_eq_X_smul_of_koszul_relations L (i0 := i0) (i1 := i1) (i2 := i2) (by simp [i0, i1, Fin.ext_iff])
    (by simp [i0, i2, Fin.ext_iff]) (by simp [i1, i2, Fin.ext_iff]) (G (A.D y0)) (G (A.D y1)) (G (A.D y2))
    (hrl i0 i1 y0 y1 hy0 hy1) (hrl i0 i2 y0 y2 hy0 hy2) (hrl i1 i2 y1 y2 hy1 hy2)
  refine ⟨m, fun t => ?_⟩
  have h1 : A.dT ((X i0 : padicIntMvPowerSeries p L.h) • t - A.dT t • A.D y0) = 0 := by
    rw [map_sub, map_smul, map_smul, hy0, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h2 := hG _ h1
  rw [map_sub, map_smul, map_smul, hm] at h2
  have h3 : (X i0 : padicIntMvPowerSeries p L.h) • (G t - A.dT t • m) = 0 := by
    rw [smul_sub, smul_comm (X i0 : padicIntMvPowerSeries p L.h) (A.dT t) m]; exact h2
  rcases A.tf _ _ h3 with h | h
  · exact absurd h (ex_X_ne_zero i0)
  · exact sub_eq_zero.mp h

theorem ex_ne (A : Act L V) (hh : 1 ≤ L.h) : ∃ t : TT L, A.dT t ≠ 0 := by
  obtain ⟨y0, hy0⟩ := exists_quotBoundary_chain_eq_X A (⟨0, by omega⟩ : Fin L.h)
  exact ⟨A.D y0, by rw [hy0]; exact ex_X_ne_zero _⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
