import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.OpenSubgroups.AbelianizationKernel
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.FIL
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))

def coordinatesLinearMap (R : ℕ) : (Fin R → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] (Fin R × Fin m → ℤ_[p]) where
  toFun := pc p π
  map_add' x y := by funext q; simp [pc]
  map_smul' c x := by funext q; simp [pc]

theorem coordinatesLinearMap_apply (x : Fin R → padicIntMvPowerSeries p h) : coordinatesLinearMap p π R x = pc p π x := rfl

theorem fil_surj (hs : Function.Surjective π) (y : Fin R × Fin m → ℤ_[p]) : ∃ x, pc p π x = y := by
  choose s hs using hs
  exact ⟨fun r => s fun a => y (r, a), by funext q; simp only [pc, hs]⟩

theorem fil_ker {n j : ℕ} (hπ : Coord p h n j π) {f : padicIntMvPowerSeries p h} (hf : π f = 0) (l : padicIntMvPowerSeries p h) :
    π (l * f) = 0 := by
  obtain ⟨e, he⟩ := (hπ.2.1 f).1 hf
  exact (hπ.2.1 _).2 ⟨e, by rw [← mul_smul_comm]; exact Ideal.mul_mem_left _ _ he⟩

theorem fil_zero {n j : ℕ} (hπ : Coord p h n j π) {f : padicIntMvPowerSeries p h} (hf : f ∈ OmegaIdeal p h n ^ j) :
    π f = 0 := (hπ.2.1 _).2 ⟨0, by simpa using hf⟩

theorem fil_mat {n j : ℕ} (hπ : Coord p h n j π) (R : ℕ) (l : padicIntMvPowerSeries p h) :
    ∃ M : Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p],
      ∀ x : Fin R → padicIntMvPowerSeries p h, pc p π (l • x) = M *ᵥ pc p π x := by
  classical
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (coordinatesLinearMap p π R)
    (LinearMap.range_eq_top.2 (fil_surj p π hπ.1))
  let g : (Fin R → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] (Fin R → padicIntMvPowerSeries p h) :=
    { toFun := fun x => l • x
      map_add' := fun x y => smul_add l x y
      map_smul' := fun c x => smul_comm l c x }
  refine ⟨LinearMap.toMatrix' (coordinatesLinearMap p π R ∘ₗ g ∘ₗ s), fun x => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have h1 : pc p π (s (pc p π x)) = pc p π x := LinearMap.congr_fun hs (pc p π x)
  funext q
  show π (l * x q.1) q.2 = π (l * s (pc p π x) q.1) q.2
  have h2 : π (x q.1 - s (pc p π x) q.1) = 0 := by
    funext a
    have := congrFun h1 (q.1, a)
    simp only [pc] at this
    simp only [map_sub, Pi.sub_apply, Pi.zero_apply, pc]
    exact sub_eq_zero.2 this.symm
  have h3 := fil_ker p π hπ h2 l
  rw [mul_sub, map_sub, sub_eq_zero] at h3
  rw [h3]

theorem padicComplexCoordinates_add (x y : Fin R → padicIntMvPowerSeries p h) : complexPadicCoordinates p π (x + y) = complexPadicCoordinates p π x + complexPadicCoordinates p π y := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_sub (x y : Fin R → padicIntMvPowerSeries p h) : complexPadicCoordinates p π (x - y) = complexPadicCoordinates p π x - complexPadicCoordinates p π y := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_zero : complexPadicCoordinates p π (0 : Fin R → padicIntMvPowerSeries p h) = 0 := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_smul (c : ℤ_[p]) (x : Fin R → padicIntMvPowerSeries p h) :
    complexPadicCoordinates p π (c • x) = padicIntToComplexPadic p c • complexPadicCoordinates p π x := by
  funext q; simp [complexPadicCoordinates, pc]

theorem padicComplexCoordinates_sum {ι : Type} (s : Finset ι) (x : ι → Fin R → padicIntMvPowerSeries p h) :
    complexPadicCoordinates p π (∑ i ∈ s, x i) = ∑ i ∈ s, complexPadicCoordinates p π (x i) := by
  funext q; simp [complexPadicCoordinates, pc, Finset.sum_apply]

theorem matrix_apply_padicComplexCoordinates_eq_smul {l : padicIntMvPowerSeries p h} {M : Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p]}
    (hM : ∀ x : Fin R → padicIntMvPowerSeries p h, pc p π (l • x) = M *ᵥ pc p π x) (x : Fin R → padicIntMvPowerSeries p h) :
    OpenSubgroupAbelianization.two_lin p M (complexPadicCoordinates p π x) = complexPadicCoordinates p π (l • x) := by
  funext q
  show ∑ i, padicIntToComplexPadic p (M q i) * complexPadicCoordinates p π x i = _
  simp only [complexPadicCoordinates, hM, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem fil_top (hs : Function.Surjective π) (n : ℕ) : GG p n R π 0 = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin R × Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := fil_surj p π hs (Pi.single q 1)
  refine Submodule.subset_span ⟨x, fun r => by simp, ?_⟩
  funext q'
  simp only [complexPadicCoordinates, hx, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp

theorem fil_mem (n a : ℕ) (x : Fin R → padicIntMvPowerSeries p h) (hx : ∀ r, x r ∈ OmegaIdeal p h n ^ a) :
    complexPadicCoordinates p π x ∈ GG p n R π a := Submodule.subset_span ⟨x, hx, rfl⟩

theorem fil_single (n a : ℕ) (r : Fin R) {f : padicIntMvPowerSeries p h} (hf : f ∈ OmegaIdeal p h n ^ a) (r' : Fin R) :
    (Pi.single r f : Fin R → padicIntMvPowerSeries p h) r' ∈ OmegaIdeal p h n ^ a := by
  rw [Pi.single_apply]
  split_ifs
  · exact hf
  · exact Ideal.zero_mem _

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.FIL
