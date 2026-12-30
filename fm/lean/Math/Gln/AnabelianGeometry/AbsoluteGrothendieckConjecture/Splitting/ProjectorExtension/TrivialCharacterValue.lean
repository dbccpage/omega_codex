import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.SelfAdjointLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.SquareZero

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

theorem ex_B_rho (hA : A.Ok) (j : Fin A.R) : (A.B *ᵥ A.ρ) j = th p (-A.δ j) - 1 := by
  rw [← ex_b_single, hA.2.2.1]
  have : A.d (Pi.single j 1) = th p (A.δ j) - 1 := by simp [ChainFormData.d, dZ, Pi.single_apply]
  rw [this, ap_inv_sub, ap_inv_th, ap_inv_one]

theorem ex_rho_const (hA : A.Ok) (r : Fin A.R) : constantCoeff (A.ρ r) = 0 := by
  have h1 : A.ρ = A.B⁻¹ *ᵥ (A.B *ᵥ A.ρ) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hA.2.1, one_mulVec]
  rw [h1]
  show constantCoeff (∑ l, A.B⁻¹ r l * (A.B *ᵥ A.ρ) l) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, ex_B_rho hA, map_sub, map_one, ap_th_grp, ((w64_GR p A.h).2.2.1 _).1, sub_self, mul_zero]

theorem ev_one_eq_constantCoeff₂ (f : LA) : ev p 1 f = GaussFieldAbelConverse.zc p (constantCoeff f) := (w64_EV p A.h).1 f

theorem ex_lin_rho (hA : A.Ok) (N : Matrix (Fin A.R) (Fin A.R) LA) (l : Fin A.h) (i : Fin A.R) :
    (N.map (ev p 1) *ᵥ fun r => GaussFieldAbelConverse.zc p (lin p (A.ρ r) l)) i = GaussFieldAbelConverse.zc p (lin p ((N *ᵥ A.ρ) i) l) := by
  have h1 : lin p ((N *ᵥ A.ρ) i) l = ∑ r, lin p (N i r * A.ρ r) l := by
    simp only [lin, mulVec, dotProduct, map_sum]
  rw [h1, map_sum]
  show ∑ r, ev p 1 (N i r) * GaussFieldAbelConverse.zc p (lin p (A.ρ r) l) = _
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(w64_GR p A.h).2.2.2.2.1, ex_rho_const hA]
  simp [ev_one_eq_constantCoeff₂]

theorem dz_trivialCharacter_eq_zero : A.dz 1 = 0 := funext fun r => by
  show ev p 1 _ = 0
  rw [ev_one_eq_constantCoeff₂, map_sub, map_one, ap_th_grp, ((w64_GR p A.h).2.2.1 _).1, sub_self, map_zero]

theorem rhoz_one_eq_zero (hA : A.Ok) : A.ρz 1 = 0 := funext fun r => by
  show ev p 1 _ = 0
  rw [ev_one_eq_constantCoeff₂, ex_rho_const hA, map_zero]

theorem ex_eig (hPt : Pt_Cut p) {act : OpenInertiaAction p A.h} {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)}
    {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]} {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)} {s : ℤ → ℕ}
    (hG : A.Gal act U N T s) (hC : A.Clean act U) (F : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (hρ : F A.ρ = 0)
    (hJ : ∀ z ∈ A.J, F z = 0) (hsa : ∀ y z, A.b (F y) z = A.b y (F z)) (n : ℕ) (v : A.P)
    (hv : F v = (p : LA) ^ n • v) : v = 0 := by
  have hA := hG.1
  obtain ⟨m, a, k, I, ha, -, hsp, -, hI, -, hI0⟩ := hG.2.2.2.2.2 1 ap_tor_one
  have hP := (hPt A act U N T hA hG.2.1).1 1 ap_tor_one
  rw [inv_one] at hP
  let M : Matrix (Fin A.R) (Fin A.R) LA := LinearMap.toMatrix' F
  have hM : ∀ t, F t = M *ᵥ t := fun t => (LinearMap.toMatrix'_mulVec F t).symm
  let E : LA →+* ℂ_[p] := torsionEvalHom (ap_tor_one (p := p) (h := A.h))
  have hE : ∀ f, ev p 1 f = E f := fun f => (torsionEvalHom_apply _ f).symm
  have hE' : (ev p 1 : LA → ℂ_[p]) = E := funext hE
  have hB : IsUnit (A.B.map (ev p 1)).det := by
    rw [hE', ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hA.2.1.map E
  have horth : ∀ i j v, k i + k j ≠ 1 → A.B.map (ev p 1) *ᵥ v = a j → a i ⬝ᵥ v = 0 :=
    fun i j v h1 h2 => hP _ _ _ _ v (ha i) (ha j) h1 h2
  have h2 : M.map (ev p 1) * M.map (ev p 1) = 0 := by
    refine ex_wt (A.B.map (ev p 1)) _ hB a k (fun x => ?_) horth ?_ (fun j v hj hv => ?_)
    · obtain ⟨c, e, h⟩ := hsp x (by rw [rhoz_one_eq_zero hA, dotProduct_zero])
      exact ⟨c, by rw [h, dz_trivialCharacter_eq_zero, smul_zero, add_zero]⟩
    · ext j i
      have h := hsa (Pi.single i 1) (Pi.single j 1)
      rw [ex_b_single, hM, hM] at h
      have h' := congrArg E h
      simp only [ChainFormData.b, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, map_sum, map_mul] at h'
      simp only [← hE, ap_ev_inv ap_tor_one, inv_one] at h'
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply] using h'
    · by_cases hj1 : k j = 1
      · obtain ⟨c, hc⟩ := hC.2.1 (a j) (hj1 ▸ ha j)
        have hv0 : A.B.map (ev p 1) *ᵥ (∑ l, (-c l) • fun r => GaussFieldAbelConverse.zc p (lin p (A.ρ r) l)) = a j := by
          rw [hc, mulVec_sum]
          funext i
          simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, ex_lin_rho hA, ex_B_rho hA, L0.form]
          refine Finset.sum_congr rfl fun l _ => ?_
          have : lin p (th p (-A.δ i) - 1) l = -A.δ i l := by
            have h := congrFun ((w64_GR p A.h).2.2.1 (-A.δ i)).2 l
            simp only [lin] at h ⊢
            rw [map_sub, ap_th_grp, h, coeff_one, if_neg (by simp)]
            simp
          rw [this, map_neg, smul_eq_mul]; ring
        have := congrArg (fun x => (A.B.map (ev p 1))⁻¹ *ᵥ x) (hv.trans hv0.symm)
        simp only [mulVec_mulVec _ (A.B.map (ev p 1))⁻¹, nonsing_inv_mul _ hB, one_mulVec] at this
        rw [this, mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [mulVec_smul]
        funext i
        rw [Pi.smul_apply, ex_lin_rho hA, ← hM, hρ]
        simp [lin]
      · funext r
        obtain ⟨c, e, hc, hx⟩ := (hI (M.map (ev p 1) r)).1 (fun z hz => by
          refine Submodule.span_induction (p := fun z _ => M.map (ev p 1) r ⬝ᵥ z = 0) ?_ (by simp)
            (fun x y _ _ hx hy => by rw [dotProduct_add, hx, hy, add_zero])
            (fun t x _ hx => by rw [dotProduct_smul, hx, smul_zero]) hz
          rintro _ ⟨z', hz', rfl⟩
          have h := congrArg E (congrFun ((hM z').symm.trans (hJ z' hz')) r)
          simpa only [mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero, hE, Matrix.map_apply]
            using h)
        show M.map (ev p 1) r ⬝ᵥ v = 0
        rw [hx, dz_trivialCharacter_eq_zero, smul_zero, add_zero, sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ I
        · have := hI0 i hi
          rw [smul_dotProduct, horth i j v (by omega) hv, smul_zero]
        · rw [hc i hi, zero_smul, zero_dotProduct]
  have h3 := ex_det_ne _ h2 (a := (p : ℂ_[p]) ^ n) (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := M - (p : LA) ^ n • 1) (fun h0 => h3 ?_) ?_
  · have h4 := congrArg E h0
    rw [RingHom.map_det, map_zero] at h4
    rw [← h4, hE']
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · rw [sub_mulVec, ← hM, hv, smul_mulVec, one_mulVec, sub_self]

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
