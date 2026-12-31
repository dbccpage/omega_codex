import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.CoordinatesModuloSubspace

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ shift eps)
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.TransportRankOne.Fl
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
attribute [local irreducible] evZ

section
variable (hS : TorsionTranslationRingHom p) {h R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ

def torsionEvalRingHom : padicIntMvPowerSeries p h →+* ℂ_[p] where
  toFun f := evZ p ζ (iA p f)
  map_one' := by rw [iA, map_one]; simpa using evZ_C₂ hS hζ 1
  map_mul' f g := by rw [iA, map_mul]; exact evZ_mul hS hζ ((hS _).1 _) ((hS _).1 _)
  map_zero' := by rw [iA, map_zero]; exact evZ_zero hS hζ
  map_add' f g := by rw [iA, map_add]; exact evZ_add hS hζ ((hS _).1 _) ((hS _).1 _)

theorem vz_eq_torsionEvalRingHom (m : Fin R → padicIntMvPowerSeries p h) : vz p ζ m = fun r => torsionEvalRingHom hS hζ (m r) := rfl

theorem vz_dotProduct_dv (δ : Fin R → Fin h → ℤ_[p]) (m : Fin R → padicIntMvPowerSeries p h) :
    vz p ζ m ⬝ᵥ dv p δ ζ = evZ p ζ (iA p (dZ p δ m)) := by
  show _ = torsionEvalRingHom hS hζ (dZ p δ m)
  simp only [dZ, map_sum, map_mul, map_sub, map_one]
  rfl

theorem vz_mem_Cz_of_mem_span {S : Set (Fin R → padicIntMvPowerSeries p h)} {m : Fin R → padicIntMvPowerSeries p h}
    (hm : m ∈ Submodule.span (padicIntMvPowerSeries p h) S) : vz p ζ m ∈ ValueSpanAtPoint p S ζ := by
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact (show vz p ζ (0 : Fin R → padicIntMvPowerSeries p h) = 0 from funext fun r => map_zero (torsionEvalRingHom hS hζ)) ▸ zero_mem _
  | add x y _ _ hx hy =>
    exact (show vz p ζ (x + y) = vz p ζ x + vz p ζ y from funext fun r => map_add (torsionEvalRingHom hS hζ) _ _) ▸ add_mem hx hy
  | smul a x _ hx =>
    exact (show vz p ζ (a • x) = torsionEvalRingHom hS hζ a • vz p ζ x from funext fun r => map_mul (torsionEvalRingHom hS hζ) _ _) ▸
      Submodule.smul_mem _ _ hx

theorem dotProduct_dv_eq_zero_of_mem_Cz {S : Set (Fin R → padicIntMvPowerSeries p h)} {δ : Fin R → Fin h → ℤ_[p]} (hd : ∀ m ∈ S, dZ p δ m = 0) :
    ∀ x ∈ ValueSpanAtPoint p S ζ, x ⬝ᵥ dv p δ ζ = 0 := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, hm, rfl⟩ := hx; rw [vz_dotProduct_dv hS hζ, hd m hm]; exact map_zero (torsionEvalRingHom hS hζ)
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem constantCoeff_shift_eq_eval (f : padicIntMvPowerSeries p h) : constantCoeff (shift p ζ (iA p f)) = evZ p ζ (iA p f) :=
  (((hS h).2.2.2.2.2 ζ hζ).1 _ ((hS _).1 _)).2

theorem constantCoeff_mem_Cz_of_JZ {S : Set (Fin R → padicIntMvPowerSeries p h)} {u : Fin R → padicComplexPowerSeries p h} (hu : ClosedSurfaceClasses.VanishesToOrderModuloSpan p S ζ 0 u) :
    (fun r => constantCoeff (u r)) ∈ ValueSpanAtPoint p S ζ := by
  obtain ⟨n, f, m, hm, h0⟩ := hu
  have : (fun r => constantCoeff (u r)) = ∑ i, constantCoeff (f i) • vz p ζ (m i) := funext fun r => by
    have := h0 r 0 (by simp [multiIndexTotalDegree])
    rw [coeff_zero_eq_constantCoeff, map_sub, sub_eq_zero, map_sum] at this
    rw [this, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ClosedSurfaceClasses.vectorAtPoint, constantCoeff_shift_eq_eval hS hζ]; rfl
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hm i, rfl⟩)

theorem constantCoeff_dz_eq_dotProduct_dv (δ : Fin R → Fin h → ℤ_[p]) (v : Fin R → padicComplexPowerSeries p h) :
    constantCoeff (ClosedSurfaceClasses.dz p δ ζ v) = (fun r => constantCoeff (v r)) ⬝ᵥ dv p δ ζ := by
  simp only [ClosedSurfaceClasses.dz, map_sum, map_mul, map_sub, map_one, constantCoeff_shift_eq_eval hS hζ]
  rfl
end

theorem constantCoeff_log_coordinate_eq_zero {h : ℕ} (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  show logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]

theorem constantCoeff_lg_eq_zero {h : ℕ} (a : Fin h → ℂ_[p]) : constantCoeff (OpenSubgroupModule.lg p a) = 0 := by
  simp [OpenSubgroupModule.lg, constantCoeff_log_coordinate_eq_zero]

variable {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {ζ : Fin (d + 1 + e) → ℂ_[p]}

theorem constantCoeff_euler_eq_zero {c up t u} (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (f : padicComplexPowerSeries p (d + 1 + e)) : constantCoeff (senDerivation₂ p d e c t f) = 0 := by
  rw [sz_E_eq, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate]
  simp [constantCoeff_log_coordinate_eq_zero]

theorem value_action_eq_fibre_action (hS : TorsionTranslationRingHom p) (hζ : IsPrimePowerTorsionPoint p ζ)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) {σ : padicInertiaSubgroup p}
    (hσ : ∀ f, ConvergesOnOpenPolydisc₂ p f → evZ p ζ (semilinearSeriesAction₂ p act σ f) = σ • evZ p ζ f) (m : Fin R → padicIntMvPowerSeries p (d + 1 + e)) :
    vz p ζ (auxiliaryActionDatum p act U σ m) = fib p U ζ σ (vz p ζ m) := by
  funext r
  refine (map_sum (torsionEvalRingHom hS hζ) _ _).trans (Finset.sum_congr rfl fun k _ => (map_mul (torsionEvalRingHom hS hζ) _ _).trans ?_)
  congr 1
  show evZ p ζ (iA p (openActionSubst p act σ (m k))) = σ • evZ p ζ (iA p (m k))
  rw [← polydiscAction_iA, ← actA_eq_inertiaActionPowerSeriesHom, hσ _ ((hS _).1 _)]

theorem evZ_act_eq_smul_of_matrix_congr_one (hS : TorsionTranslationRingHom p) {n : ℕ} (hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1) {σ : padicInertiaSubgroup p}
    (h3 : isOneModPow p (n + 1) (inertiaCyclotomicCharVal p σ) ∧
      ∀ i j, (p : ℤ_[p]) ^ (n + 1) ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0) :
    ∀ f, ConvergesOnOpenPolydisc₂ p f → evZ p ζ (semilinearSeriesAction₂ p act σ f) = σ • evZ p ζ f := by
  have hε := isCompatibleRootsOfUnity_eps₂ (p := p)
  have hζ : IsPrimePowerTorsionPoint p ζ := ⟨_, hn1⟩
  simp only [actA_eq_inertiaActionPowerSeriesHom]
  refine (evZ_inertiaAction_eq_smul_evZ hS hζ σ ζ fun i => ?_).2
  haveI : NeZero (p ^ (n + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have h4 : ∀ i, ∃ l : ℕ, eps p (n + 1) ^ l = ζ i := fun i => by
    obtain ⟨l, -, hl⟩ := (isCompatibleRootsOfUnity_isPrimitiveRoot hε (n + 1)).eq_pow_of_pow_eq_one (hn1 i)
    exact ⟨l, hl⟩
  choose l hl using h4
  have he := isCompatibleRootsOfUnity_pow_eq_one hε (n + 1)
  have hψ : ∀ a, sz_chr (p := p) (n + 1) _ he l a ^ p ^ (n + 1) = 1 := fun a => by
    rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]
  rw [((hS _).2.2.2.2.2 ζ hζ).2.2.2.2.1 (sz_chr (n + 1) _ he l) ⟨_, hψ⟩ fun i => by rw [sz_chr_single, hl]]
  choose b hb using h3.2 i
  have e1 : openActionMatrixEntry p act σ i = Pi.single i 1 + (p ^ (n + 1)) • b := by
    funext j
    have := hb j
    rw [sub_eq_iff_eq_add'] at this
    rw [this, Pi.add_apply, Pi.single_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    simp only [eq_comm]
  rw [e1, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hψ, mul_one, sz_chr_single, hl]
  exact AbsoluteGrothendieck.MultivariableSenOperator.J.smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one (S := rankOneBaseCp p) (by omega) (hn1 i) σ h3.1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
