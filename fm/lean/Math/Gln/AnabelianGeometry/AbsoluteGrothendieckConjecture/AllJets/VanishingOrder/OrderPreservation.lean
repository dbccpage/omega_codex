import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.GeneratorDerivatives

namespace AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_Th {d e R k : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up t u)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) {a b : Fin R → padicComplexPowerSeries p (d + 1 + e)}
    (H : a - b ∈ as_P p (d + 1 + e) R k) : Thc p c t T 0 a - Thc p c t T 0 b ∈ as_P p (d + 1 + e) R k := by
  have ht : ∀ j, MvPowerSeries.constantCoeff (t j) = 0 := fun j => by
    rw [O.th_eq_logCoordinate_castAdd₂ hHT hL j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, CurveHodgeTateWeights.CurveSenOperator.constantCoeff_log_eq_zero, mul_zero]
  intro r _
  have e1 : (Thc p c t T 0 a - Thc p c t T 0 b) r = senDerivation₂ p d e c t ((a - b) r) + ∑ l, T r l * (a - b) l := by
    simp only [Thc, senDerivation₂, zero_smul, add_zero, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, map_sub,
      mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1]
  refine add_mem (Submodule.sum_mem _ fun i _ => as_O_der ?_ (H r trivial) i)
    (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (H l trivial))
  rw [map_mul, map_sum]
  simp [ht]

theorem foxDerivation_preserves_order {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V N : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
    {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (hN : N ≤ V) (hk : ∀ y ∈ N, ab y = 0)
    {ζ : Fin h → ℂ_[p]} (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) :
    ∀ m ∈ D '' (N : Set F), dz p (fun r : Fin R => ab (b r)) ζ (vectorAtPoint p ζ m) = 0 := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := ClosedSurfaceGroupGalois.CycleJets.cycleJet_fund hb hP hD ⟨z, hN hz⟩
  have h2 : (ClosedSurfaceGroupGalois.CycleJets.groupLikeCharacter hP ⟨z, hN hz⟩ : padicIntMvPowerSeries p h) = ClosedSurfaceGroupGalois.CycleJets.groupLikeCharacter hP 1 := by
    rw [ClosedSurfaceGroupGalois.CycleJets.groupLikeCharacter_val, ClosedSurfaceGroupGalois.CycleJets.groupLikeCharacter_val]
    exact congrArg _ ((hk z hz).trans (hk 1 N.one_mem).symm)
  rw [h2, map_one, Units.val_one, sub_self] at h1
  have h3 := congrArg (OpenSubgroupModule.GaussPointLeaf.iwasawaShiftRingHom hζ) h1
  rw [map_zero, map_sum] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_sub, map_one, OpenSubgroupModule.GaussPointLeaf.shZ_apply, OpenSubgroupModule.GaussPointLeaf.shZ_apply, ← OpenSubgroupModule.GaussPointLeaf.iA_eq_zA, ← OpenSubgroupModule.GaussPointLeaf.iA_eq_zA]
  rfl

theorem as_lift {h R m n j : ℕ} {π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])} (hπ : Coord p h n j π) :
    ∃ mq : Fin R × Fin m → Fin R → padicIntMvPowerSeries p h, ∀ q, pc p π (mq q) = Pi.single q 1 := by
  choose s hs using hπ.1
  exact ⟨fun q r => s fun a => (Pi.single q 1 : Fin R × Fin m → ℤ_[p]) (r, a), fun q => funext fun x => by
    simp only [pc, hs]⟩

theorem as_comb {h R m k : ℕ} {ζ : Fin h → ℂ_[p]} {π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])}
    {J : (Fin R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p h)}
    (hJ : ∀ x : Fin R → padicIntMvPowerSeries p h, VanishesToOrderModuloSpan p ∅ ζ k (vectorAtPoint p ζ x - J (complexPadicCoordinates p π x))) {ι : Type} [Fintype ι] (a : ι → ℂ_[p])
    (mm : ι → Fin R → padicIntMvPowerSeries p h) (x : Fin R × Fin m → ℂ_[p]) (hx : ∀ i, x i = ∑ q, complexPadicCoordinates p π (mm q) i * a q) :
    ∑ q, a q • vectorAtPoint p ζ (mm q) - J x ∈ as_P p h R k := by
  have e : x = ∑ q, a q • complexPadicCoordinates p π (mm q) := funext fun i => by
    rw [hx, Finset.sum_apply]; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [e, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul, ← smul_sub, ← as_Csmul]
  exact Submodule.smul_mem _ _ (mem_highOrder_of_jet_vanishing_empty (hJ _))

theorem as_iter {h R k L : ℕ} {S : Set (Fin R → padicIntMvPowerSeries p h)} {ζ : Fin h → ℂ_[p]} {δ : Fin R → Fin h → ℤ_[p]}
    (hS : ∀ m ∈ S, dz p δ ζ (vectorAtPoint p ζ m) = 0) {la : padicComplexPowerSeries p h} {y v : Fin R → padicComplexPowerSeries p h} {I : Type}
    {J : (I → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p h)} {A : Module.End ℂ_[p] (I → ℂ_[p])}
    (hA : ∀ x, (A ^ L) x = 0 → VanishesToOrderModuloSpan p S ζ k (J (A x) - Nil p δ ζ la y (J x))) {x : I → ℂ_[p]} (hx : (A ^ L) x = 0)
    (hv : v - J x ∈ as_P p h R k) (i : ℕ) : J ((A ^ i) x) - (Nil p δ ζ la y)^[i] v ∈ as_Z S ζ k := by
  induction i with
  | zero => simpa using neg_mem (mem_vanishing_of_mem_highOrder (S := S) (ζ := ζ) hv)
  | succ i ih =>
    have h0 : (A ^ L) ((A ^ i) x) = 0 := by
      rw [← Module.End.mul_apply, (Commute.pow_pow_self A L i).eq, Module.End.mul_apply, hx, map_zero]
    have h1 := add_mem (as_iff.1 (hA _ h0)) (as_N_mem hS la y ih)
    rw [map_sub, as_N_apply, as_N_apply, sub_add_sub_cancel] at h1
    rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply]
    exact h1

end
end AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
