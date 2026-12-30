import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightOneTheorem

namespace AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def negOneMatrix (p : ℕ) [Fact p.Prime] (h : ℕ) : Matrix (Fin h) (Fin h) ℤ_[p] := -1
theorem ap_inv_eq (f : padicIntMvPowerSeries p h) : inv p h f = DeterminantFactorization.push p (negOneMatrix p h) f := by
  unfold UniformWeightSurfaceGroups.inv
  congr 1
  funext i j
  simp [negOneMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
def inversionAlgHom (p : ℕ) [Fact p.Prime] (h : ℕ) : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h :=
  ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (negOneMatrix p h)).1.choose
theorem inversionAlgHom_apply (f : padicIntMvPowerSeries p h) : inversionAlgHom p h f = inv p h f := by
  rw [ap_inv_eq]; exact ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (negOneMatrix p h)).1.choose_spec f
theorem ap_inv_add (f g : padicIntMvPowerSeries p h) : inv p h (f + g) = inv p h f + inv p h g := by
  simp only [← inversionAlgHom_apply, map_add]
theorem ap_inv_mul (f g : padicIntMvPowerSeries p h) : inv p h (f * g) = inv p h f * inv p h g := by
  simp only [← inversionAlgHom_apply, map_mul]
theorem ap_inv_neg (f : padicIntMvPowerSeries p h) : inv p h (-f) = -inv p h f := by simp only [← inversionAlgHom_apply, map_neg]
theorem ap_inv_sub (f g : padicIntMvPowerSeries p h) : inv p h (f - g) = inv p h f - inv p h g := by
  simp only [← inversionAlgHom_apply, map_sub]
theorem ap_inv_zero : inv p h 0 = 0 := by simp only [← inversionAlgHom_apply, map_zero]
theorem ap_inv_one : inv p h 1 = 1 := by simp only [← inversionAlgHom_apply, map_one]
theorem ap_inv_inv (f : padicIntMvPowerSeries p h) : inv p h (inv p h f) = f := by
  rw [ap_inv_eq, ap_inv_eq, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (negOneMatrix p h)).2.2.1 h (negOneMatrix p h) f]
  have : negOneMatrix p h * negOneMatrix p h = 1 := by simp [negOneMatrix]
  rw [this, (DeterminantFactorization.groupRingSubstitutionRules_holds p).1]
theorem ap_inv_inj : Function.Injective (inv p h) := Function.LeftInverse.injective ap_inv_inv
theorem ap_inv_eq_zero {f : padicIntMvPowerSeries p h} : inv p h f = 0 ↔ f = 0 :=
  ⟨fun e => ap_inv_inj (e.trans ap_inv_zero.symm), fun e => by rw [e, ap_inv_zero]⟩
def inversionRingEquiv (p : ℕ) [Fact p.Prime] (h : ℕ) : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h :=
  { toFun := inv p h, invFun := inv p h, left_inv := ap_inv_inv, right_inv := ap_inv_inv, map_mul' := ap_inv_mul,
    map_add' := ap_inv_add }
theorem inversionRingEquiv_apply (f : padicIntMvPowerSeries p h) : inversionRingEquiv p h f = inv p h f := rfl
theorem ap_th_grp (a : Fin h → ℤ_[p]) : th p a = DeterminantFactorization.grp p a := rfl
theorem ap_inv_th (a : Fin h → ℤ_[p]) : inv p h (th p a) = th p (-a) := by
  rw [ap_inv_eq, ap_th_grp, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (negOneMatrix p h)).2.1, ap_th_grp]
  congr 1
  simp [negOneMatrix, Matrix.vecMul_neg]
theorem ap_inv_const (f : padicIntMvPowerSeries p h) : MvPowerSeries.constantCoeff (inv p h f) = MvPowerSeries.constantCoeff f := by
  rw [ap_inv_eq]; exact (((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (negOneMatrix p h)).2.2.2 f).1
theorem ap_inv_natCast (n : ℕ) : inv p h (n : padicIntMvPowerSeries p h) = n := by simp only [← inversionAlgHom_apply, map_natCast]
theorem ap_tor_inv {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : Tor p ζ⁻¹ := by
  obtain ⟨n, hn⟩ := hζ
  exact ⟨n, fun i => by rw [Pi.inv_apply, inv_pow, hn i, inv_one]⟩
theorem ap_tor_one : Tor p (1 : Fin h → ℂ_[p]) := ⟨0, fun i => by simp⟩
def torsionEvalHom {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : padicIntMvPowerSeries p h →+* ℂ_[p] :=
  ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).1.choose
theorem torsionEvalHom_apply {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (f : padicIntMvPowerSeries p h) : torsionEvalHom hζ f = ev p ζ f :=
  ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).1.choose_spec.1 f
theorem ap_ev_X {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (i : Fin h) : ev p ζ (MvPowerSeries.X i) = ζ i - 1 := by
  rw [← torsionEvalHom_apply hζ]; exact ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).1.choose_spec.2.2 i
theorem ap_ev_C {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (r : ℤ_[p]) : ev p ζ (MvPowerSeries.C r) = SenOperatorDepthTwo.Top.padicIntToComplexPadic p r := by
  rw [← torsionEvalHom_apply hζ]; exact ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).1.choose_spec.2.1 r
theorem ap_ev_inv {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (f : padicIntMvPowerSeries p h) : ev p ζ (inv p h f) = ev p ζ⁻¹ f := by
  rw [ap_inv_eq, ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).2.2.1]
  congr 1
  funext i
  have e : negOneMatrix p h i = -(Pi.single i 1 : Fin h → ℤ_[p]) := by
    funext j; simp [negOneMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  have h1 : DeterminantFactorization.grp p (negOneMatrix p h i) * DeterminantFactorization.grp p (Pi.single i 1) = 1 := by
    rw [← (DeterminantFactorization.w64_GR p h).2.1, e, neg_add_cancel, (DeterminantFactorization.w64_GR p h).1]
  have h2 := congrArg (torsionEvalHom hζ) h1
  rw [map_mul, map_one, (DeterminantFactorization.w64_GR p h).2.2.2.1, map_add, map_one, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_X hζ] at h2
  rw [Pi.inv_apply]
  exact eq_inv_of_mul_eq_one_left (by simpa using h2)

variable (A : ChainFormData p)
theorem ap_b_add_left (v v' w : A.P) : A.b (v + v') w = A.b v w + A.b v' w := by
  simp [ChainFormData.b, Matrix.mulVec_add, dotProduct_add]
theorem ap_b_smul_left (c : padicIntMvPowerSeries p A.h) (v w : A.P) : A.b (c • v) w = c * A.b v w := by
  simp [ChainFormData.b, Matrix.mulVec_smul, dotProduct_smul]
theorem ap_b_add_right (v w w' : A.P) : A.b v (w + w') = A.b v w + A.b v w' := by
  simp [ChainFormData.b, dotProduct, ap_inv_add, add_mul, Finset.sum_add_distrib]
theorem ap_b_smul_right (c : padicIntMvPowerSeries p A.h) (v w : A.P) : A.b v (c • w) = inv p A.h c * A.b v w := by
  simp [ChainFormData.b, dotProduct, ap_inv_mul, Finset.mul_sum, mul_assoc]
theorem ap_b_zero_left (w : A.P) : A.b 0 w = 0 := by simp [ChainFormData.b]
theorem ap_b_zero_right (v : A.P) : A.b v 0 = 0 := by simp [ChainFormData.b, dotProduct, ap_inv_zero]
def formLeftLinearMap (w : A.P) : A.P →ₗ[padicIntMvPowerSeries p A.h] padicIntMvPowerSeries p A.h :=
  { toFun := fun v => A.b v w, map_add' := fun v v' => ap_b_add_left A v v' w,
    map_smul' := fun c v => ap_b_smul_left A c v w }
theorem formLeftLinearMap_apply (w v : A.P) : formLeftLinearMap A w v = A.b v w := rfl
def boundaryLinearMap : A.P →ₗ[padicIntMvPowerSeries p A.h] padicIntMvPowerSeries p A.h :=
  { toFun := A.d, map_add' := fun v v' => by simp [ChainFormData.d, L0.dZ, add_mul, Finset.sum_add_distrib],
    map_smul' := fun c v => by simp [ChainFormData.d, L0.dZ, Finset.mul_sum, mul_assoc] }
theorem boundaryLinearMap_apply (v : A.P) : boundaryLinearMap A v = A.d v := rfl
theorem ap_mem_rad {v : A.P} : v ∈ A.rad ↔ v ∈ A.J ∧ ∀ w ∈ A.J, A.b v w = 0 := by
  refine and_congr_right fun _ => ⟨fun hv w hw => ?_, fun hv => Submodule.subset_span hv⟩
  have hle : Submodule.span (padicIntMvPowerSeries p A.h) {v | ∀ w ∈ A.J, A.b v w = 0} ≤ LinearMap.ker (formLeftLinearMap A w) :=
    Submodule.span_le.2 fun x hx => hx w hw
  exact hle hv
theorem mem_orthogonalComplementAt {ζ : Fin A.h → ℂ_[p]} {v : Fin A.R → ℂ_[p]} :
    v ∈ A.orthogonalComplementAt ζ ↔ ∀ w ∈ A.SpanOfValuesAt ζ⁻¹, A.bz ζ v w = 0 := by
  refine ⟨fun hv w hw => ?_, fun hv => Submodule.subset_span hv⟩
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx w hw
  | zero => simp [ChainFormData.bz]
  | add x y _ _ hx hy => simp only [ChainFormData.bz] at hx hy ⊢; rw [Matrix.mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => simp only [ChainFormData.bz] at hx ⊢; rw [Matrix.mulVec_smul, dotProduct_smul, hx, smul_zero]
theorem ap_ev_b {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (v w : A.P) :
    ev p ζ (A.b v w) = A.bz ζ (fun r => ev p ζ (v r)) (fun r => ev p ζ⁻¹ (w r)) := by
  rw [← torsionEvalHom_apply hζ]
  simp only [ChainFormData.b, ChainFormData.bz, dotProduct, Matrix.mulVec, map_sum, map_mul, torsionEvalHom_apply, ap_ev_inv hζ, Matrix.map_apply]
theorem ap_ev_d {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (v : A.P) :
    ev p ζ (A.d v) = A.dz ζ ⬝ᵥ fun r => ev p ζ (v r) := by
  rw [← torsionEvalHom_apply hζ]
  simp only [ChainFormData.d, L0.dZ, ChainFormData.dz, dotProduct, map_sum, map_mul, torsionEvalHom_apply, mul_comm]
theorem ap_rho_mem_rad (hA : A.Ok) : A.ρ ∈ A.rad :=
  (ap_mem_rad A).2 ⟨hA.2.2.2.2.2.1, fun w hw => by rw [hA.2.2.1, hA.2.2.2.2.2.2 w hw, ap_inv_zero]⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
