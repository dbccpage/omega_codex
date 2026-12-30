import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_deg_add {h : ℕ} (I J : Fin h →₀ ℕ) : multiIndexTotalDegree (I + J) = multiIndexTotalDegree I + multiIndexTotalDegree J :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem as_deg_pos {h : ℕ} {I : Fin h →₀ ℕ} (hI : I ≠ 0) : 1 ≤ multiIndexTotalDegree I := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hI
  exact (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)).trans
    (Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) hi)

variable (p) in
def as_O (h k : ℕ) : Ideal (padicComplexPowerSeries p h) where
  carrier := {f | ∀ I : Fin h →₀ ℕ, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I f = 0}
  add_mem' ha hb I hI := by rw [map_add, ha I hI, hb I hI, add_zero]
  zero_mem' I _ := map_zero _
  smul_mem' a f hf I hI := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := as_deg_add q.1 q.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this
    rw [hf q.2 (by omega), mul_zero]

theorem as_O_der {h k : ℕ} {a f : padicComplexPowerSeries p h} (ha : MvPowerSeries.constantCoeff a = 0) (hf : f ∈ as_O p h k)
    (i : Fin h) : a * MvPowerSeries.pderiv (R := ℂ_[p]) i f ∈ as_O p h k := by
  classical
  intro I hI
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  by_cases h0 : q.1 = 0
  · rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha, zero_mul]
  · have h1 := as_deg_add q.1 q.2
    have h2 := as_deg_add q.2 (Finsupp.single i 1)
    have h3 : multiIndexTotalDegree (Finsupp.single i 1) = 1 := Finsupp.sum_single_index rfl
    have h4 := as_deg_pos h0
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at h1
    rw [MvPowerSeries.coeff_pderiv, hf _ (by omega), zero_mul, mul_zero]

variable (p) in
def as_P (h R k : ℕ) : Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h) := Submodule.pi Set.univ fun _ => as_O p h k
def as_Z {h R : ℕ} (S : Set (Fin R → padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p]) (k : ℕ) :
    Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h) := Submodule.span _ (vectorAtPoint p ζ '' S) ⊔ as_P p h R k

variable {h R : ℕ} {S : Set (Fin R → padicIntMvPowerSeries p h)} {ζ : Fin h → ℂ_[p]} {k : ℕ}

theorem as_iff {u : Fin R → padicComplexPowerSeries p h} : VanishesToOrderModuloSpan p S ζ k u ↔ u ∈ as_Z S ζ k := by
  constructor
  · rintro ⟨n, f, m, hm, H⟩
    refine Submodule.mem_sup.2 ⟨∑ i, f i • vectorAtPoint p ζ (m i), Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m i, hm i, rfl⟩), u - ∑ i, f i • vectorAtPoint p ζ (m i),
      fun r _ I hI => ?_, by abel⟩
    simpa [Finset.sum_apply] using H r I hI
  · intro H
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 H
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 ha
    choose m hm e using fun i => (g i).2
    refine ⟨n, f, m, hm, fun r I hI => ?_⟩
    simpa [Finset.sum_apply, e] using hb r trivial I hI

theorem mem_highOrder_of_jet_vanishing_empty {u : Fin R → padicComplexPowerSeries p h} (H : VanishesToOrderModuloSpan p ∅ ζ k u) : u ∈ as_P p h R k := by
  simpa [as_Z] using as_iff.1 H

theorem mem_vanishing_of_mem_highOrder {u : Fin R → padicComplexPowerSeries p h} (H : u ∈ as_P p h R k) : u ∈ as_Z S ζ k := Submodule.mem_sup_right H

theorem as_Csmul (a : ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h) : (MvPowerSeries.C a : padicComplexPowerSeries p h) • v = a • v := by
  funext r
  simp [MvPowerSeries.smul_eq_C_mul]

def as_d (δ : Fin R → Fin h → ℤ_[p]) (ζ : Fin h → ℂ_[p]) : (Fin R → padicComplexPowerSeries p h) →ₗ[padicComplexPowerSeries p h] padicComplexPowerSeries p h where
  toFun := dz p δ ζ
  map_add' a b := by simp [dz, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by simp [dz, Finset.mul_sum, mul_assoc]

def as_N (δ : Fin R → Fin h → ℤ_[p]) (ζ : Fin h → ℂ_[p]) (la : padicComplexPowerSeries p h) (y : Fin R → padicComplexPowerSeries p h) :
    (Fin R → padicComplexPowerSeries p h) →ₗ[padicComplexPowerSeries p h] (Fin R → padicComplexPowerSeries p h) := (as_d δ ζ).smulRight y - la • LinearMap.id

theorem as_N_apply (δ : Fin R → Fin h → ℤ_[p]) (la : padicComplexPowerSeries p h) (y v : Fin R → padicComplexPowerSeries p h) :
    as_N δ ζ la y v = Nil p δ ζ la y v := rfl

theorem as_N_mem {δ : Fin R → Fin h → ℤ_[p]} (hS : ∀ m ∈ S, dz p δ ζ (vectorAtPoint p ζ m) = 0) (la : padicComplexPowerSeries p h)
    (y : Fin R → padicComplexPowerSeries p h) {u : Fin R → padicComplexPowerSeries p h} (hu : u ∈ as_Z S ζ k) : as_N δ ζ la y u ∈ as_Z S ζ k := by
  have key : as_Z S ζ k ≤ Submodule.comap (as_d δ ζ) (as_O p h k) := by
    refine sup_le (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨m, hm, rfl⟩
      show dz p δ ζ (vectorAtPoint p ζ m) ∈ as_O p h k
      rw [hS m hm]; exact zero_mem _
    · show dz p δ ζ v ∈ as_O p h k
      unfold dz
      exact Submodule.sum_mem _ fun r _ => Ideal.mul_mem_right _ _ (hv r trivial)
  exact sub_mem (mem_vanishing_of_mem_highOrder fun r _ => Ideal.mul_mem_right _ _ (key hu)) (Submodule.smul_mem _ _ hu)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
