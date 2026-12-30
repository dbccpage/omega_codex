import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

theorem zc_eq_rankOneBaseCp_iota : GaussFieldAbelConverse.zc p = (rankOneBaseCp p).ι := rfl

theorem chi_inertia_eq (σ : padicInertiaSubgroup p) : chi p (σ : padicAbsGaloisGroup p) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) := rfl

theorem g_ι (s : padicAbsGaloisGroup p) (x : ℤ_[p]) :
    MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] s ((rankOneBaseCp p).ι x) = (rankOneBaseCp p).ι x := ps_smul_ι s x

theorem absGalois_smul_smul₂ (s t : padicAbsGaloisGroup p) (x : ℂ_[p]) : s • t • x = (s * t) • x :=
  (mul_smul (s : padicAbsGaloisGroup p) t x).symm

theorem absGalois_apply_inv_smul (s : padicAbsGaloisGroup p) (x : ℂ_[p]) : MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] s (s⁻¹ • x) = x :=
  smul_inv_smul s x

theorem form_eq_sum_mul (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form c a = ∑ i, (rankOneBaseCp p).ι (a i) * c i := rfl

theorem acZ_sum (act : OpenInertiaAction p h') (σ : padicInertiaSubgroup p) (a : Fin h → ℤ_[p]) (π : Fin h → Fin h' → ℤ_[p]) :
    acZ p act σ (∑ i, a i • π i) = ∑ i, a i • acZ p act σ (π i) := by
  funext j
  simp only [acZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem form_sum_eq_form_mulVec (c : Fin h' → ℂ_[p]) (a : Fin h → ℤ_[p]) (π : Fin h → Fin h' → ℤ_[p]) :
    form c (∑ i, a i • π i) = form ((latticeMapMatrix π).mulVec c) a := by
  simp only [form_eq_sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul,
    Matrix.mulVec, dotProduct, latticeMapMatrix, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem form_galois_smul (s : padicAbsGaloisGroup p) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (fun i => s • c i) a = s • form c a := by
  rw [form_eq_sum_mul, form_eq_sum_mul]
  change _ = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] s _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, g_ι]
  rfl

theorem smul_cyclotomic_zpow_mul (s : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p) (w : ℤ) (x : ℂ_[p]) :
    s • (chi p (τ : padicAbsGaloisGroup p) ^ w * x) = chi p (τ : padicAbsGaloisGroup p) ^ w * s • x := by
  change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] s _ = _
  rw [map_mul, map_zpow₀, chi_inertia_eq, g_ι]
  rfl

theorem isCj_mulAut_conj (σ : padicInertiaSubgroup p) : IsConjugationBy p (σ : padicAbsGaloisGroup p) (MulAut.conj σ) := fun τ => by
  simp [MulAut.conj_apply]

theorem isOpen_comap_conj (σ : padicInertiaSubgroup p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    IsOpen ((H.comap (MulAut.conj σ).toMonoidHom : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
  hH.preimage (f := fun τ => σ * τ * σ⁻¹) ((continuous_const.mul continuous_id).mul continuous_const)

variable {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {σ : padicInertiaSubgroup p} {π : Fin h → Fin h' → ℤ_[p]}
  {H : Subgroup (padicInertiaSubgroup p)}

theorem weightForm_pullback (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hI : ∀ τ ∈ H, ∀ i, ∑ j, openActionMatrixEntry p act τ i j • π j = acZ p act' (σ * τ * σ⁻¹) (π i))
    {w : ℤ} {c : Fin h' → ℂ_[p]} (hc : WtF p act' w c) :
    WtF p act w fun i => (σ : padicAbsGaloisGroup p)⁻¹ • (latticeMapMatrix π).mulVec c i := by
  obtain ⟨K, hK, -, hKc⟩ := hc
  refine ⟨(H ⊓ K.comap (MulAut.conj σ).toMonoidHom) ⊓ act.G, (hH.inter (isOpen_comap_conj σ hK)).inter act.G_open,
    inf_le_right, fun τ hτ a => ?_⟩
  have hτK : σ * τ * σ⁻¹ ∈ K := hτ.1.2
  have e1 : ∑ j, acZ p act τ a j • π j = acZ p act' (σ * τ * σ⁻¹) (∑ i, a i • π i) := by
    rw [acZ_sum]
    simp only [← hI τ hτ.1.1, acZ, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have e2 : chi p ((σ * τ * σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = chi p (τ : padicAbsGaloisGroup p) := by
    rw [chi_inertia_eq, chi_inertia_eq]
    exact congrArg _ (SenEquivariantTransport.cyclotomicChar_conj (isCj_mulAut_conj σ) τ)
  rw [form_galois_smul, form_galois_smul, ← form_sum_eq_form_mulVec, ← form_sum_eq_form_mulVec, e1, hKc _ hτK, e2, smul_cyclotomic_zpow_mul, absGalois_smul_smul₂,
    absGalois_smul_smul₂]
  congr 2
  push_cast
  group

theorem senMatrix_intertwine {N : Matrix (Fin h) (Fin h) ℂ_[p]} {N' : Matrix (Fin h') (Fin h') ℂ_[p]}
    (hL : Lat p act N) (hL' : Lat p act' N') (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hI : ∀ τ ∈ H, ∀ i, ∑ j, openActionMatrixEntry p act τ i j • π j = acZ p act' (σ * τ * σ⁻¹) (π i)) :
    N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π = latticeMapMatrix π * N' := by
  obtain ⟨c, w, hc, hw⟩ := hL'.2.2.2.1
  have hM : IsUnit (Matrix.of c).transpose := by
    rw [Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have key : ∀ k, (N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π).mulVec (c k) =
      (latticeMapMatrix π * N').mulVec (c k) := by
    intro k
    have h1 := hL.2.2.2.2 _ _ (weightForm_pullback hH hI (hw k))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL'.2.2.2.2 _ _ (hw k), Matrix.mulVec_smul]
    funext i
    have h2 := congrArg (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) (congrFun h1 i)
    generalize (latticeMapMatrix π).mulVec (c k) = y at h2 ⊢
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast, absGalois_apply_inv_smul] at h2
    exact h2
  have h3 : (N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π) * (Matrix.of c).transpose =
      (latticeMapMatrix π * N') * (Matrix.of c).transpose := by
    ext i k
    exact congrFun (key k) i
  have h4 := congrArg (· * ((Matrix.of c).transpose)⁻¹) h3
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hd] using h4

theorem sen_lattice_matrix_unique {N N' : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : Lat p act N) (hL' : Lat p act N') : N = N' := by
  obtain ⟨c, w, hc, hw⟩ := hL'.2.2.2.1
  have hM : IsUnit (Matrix.of c).transpose := by
    rw [Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have h3 : N * (Matrix.of c).transpose = N' * (Matrix.of c).transpose := by
    ext i k
    exact congrFun ((hL.2.2.2.2 _ _ (hw k)).trans (hL'.2.2.2.2 _ _ (hw k)).symm) i
  have h4 := congrArg (· * ((Matrix.of c).transpose)⁻¹) h3
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hd] using h4

theorem act_senDerivation_comm {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : Lat p act N) {τ : padicInertiaSubgroup p} (hτ : τ ∈ act.G)
    (f : padicComplexPowerSeries p h) : semilinearSeriesAction₂ p act τ (LogarithmicVectorField p N f) = LogarithmicVectorField p N (semilinearSeriesAction₂ p act τ f) := by
  refine pshC_E N N τ (openActionMatrixEntry p act τ) (senMatrix_intertwine hL hL act.G_open fun ρ hρ i => ?_) f
  have hc : τ * ρ * τ⁻¹ ∈ act.G := act.G.mul_mem (act.G.mul_mem hτ hρ) (act.G.inv_mem hτ)
  have h1 := of_openActionMatrixEntry_mul act hL.2.1 τ ρ hτ hρ
  have h2 := of_openActionMatrixEntry_mul act hL.2.1 _ τ hc hτ
  rw [inv_mul_cancel_right, h1] at h2
  funext j
  have h3 := congrFun (congrFun h2 i) j
  simpa only [Matrix.mul_apply, Matrix.of_apply, acZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
