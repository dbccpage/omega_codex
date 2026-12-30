import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.EulerProductSplitting
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.TestFunctionTransform
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {S P : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)}
  {χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} {Uw : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))}
  {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} {V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ}

def tateLocalFactor (D : Dat ι χ k V) (P : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (s : ℂ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) : ℂ :=
  if w ∈ S then (if w ∈ P then phi (V w) (D.cW w) x * ArtinAllFieldsProofs.Z.X.quasiCharacterFun (D.cW w) x * localAbsCpow w s x else if x ∈ V w then 1 else 0)
  else if lv w x ≤ 0 then (D.cW w x : ℂ) * localAbsCpow w s x else 0

theorem v_le_iff {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (x : (w.adicCompletion K)ˣ) : Valued.v (x : w.adicCompletion K) ≤ 1 ↔ lv w x ≤ 0 := by
  rw [v_eq, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero, Multiplicative.ofAdd_le]

theorem tateLocalFactor_mul_of_mem (D : Dat ι χ k V) (hp : ∀ w ∈ P, (p : 𝓞 K) ∈ w.asIdeal) (s : ℂ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)
    (x : (w.adicCompletion K)ˣ) (u : (w.adicCompletion K)ˣ) (hu : u ∈ V w) : tateLocalFactor D P s w (x * u) = tateLocalFactor D P s w x := by
  have hv := D.unit w u hu
  have hl : localAbsCpow w s (x * u) = localAbsCpow w s x := by rw [localAbsCpow_mul, localAbsCpow_eq_one_of_unit s hv, mul_one]
  unfold tateLocalFactor
  by_cases hw : w ∈ S
  · rw [if_pos hw, if_pos hw]
    by_cases hP : w ∈ P
    · rw [if_pos hP, if_pos hP, hl, phi_inv (D.isOpen w) (D.unit w) (D.isLocallyConstant_localComponent (hp w hP)) x hu]
    · rw [if_neg hP, if_neg hP, Subgroup.mul_mem_cancel_right _ hu]
  · rw [if_neg hw, if_neg hw, hl, map_mul, D.localComponent_eq_one_of_notMem hw hv, mul_one, logValuation_mul₂, valuation_eq_one_iff_lv_eq_zero.1 hv, add_zero]

theorem tateLocalFactor_eq_one_of_not_mem (D : Dat ι χ k V) (s : ℂ) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : w ∉ S) {x : (w.adicCompletion K)ˣ}
    (hx : Valued.v (x : w.adicCompletion K) = 1) : tateLocalFactor D P s w x = 1 := by
  rw [tateLocalFactor, if_neg hw, if_pos (valuation_eq_one_iff_lv_eq_zero.1 hx).le, D.localComponent_eq_one_of_notMem hw hx, localAbsCpow_eq_one_of_unit s hx, Units.val_one, mul_one]

theorem psiF_fin (D : Dat ι χ k (LocalDeterminantGroup Uw)) (s : ℂ) (g : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) :
    ∏ᶠ w, tateLocalFactor D P s w (loc w g) =
      if ∀ w, w ∉ S → Valued.v ((loc w g : (w.adicCompletion K)ˣ) : w.adicCompletion K) ≤ 1 then
        D.C g * (finiteIdeleNorm g : ℂ) ^ s * ∏ w ∈ D.fin.toFinset,
          (if w ∈ P then phi (LocalDeterminantGroup Uw w) (D.cW w) else fU (LocalDeterminantGroup Uw w) (D.cW w)⁻¹) (loc w g : w.adicCompletion K)
      else 0 := by
  let T := (D.fin.union (finite_nonunit g)).toFinset
  have hT : ∀ w, w ∉ T → w ∉ S ∧ Valued.v (g.val w) = 1 := fun w hw => by
    simpa [T, not_or] using hw
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw => by
    by_contra h
    exact hw (tateLocalFactor_eq_one_of_not_mem D s (hT w h).1 (hT w h).2)]
  split_ifs with hc
  · have hC : D.C g = ∏ w ∈ T, (D.cW w (loc w g) : ℂ) := by
      rw [D.C_prod, finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw => by
        by_contra h
        exact hw (show (D.cW w (loc w g) : ℂ) = 1 by rw [D.localComponent_eq_one_of_notMem (hT w h).1 (x := loc w g) (hT w h).2, Units.val_one])]
    have hab : (finiteIdeleNorm g : ℂ) ^ s = ∏ w ∈ T, localAbsCpow w s (loc w g) := by
      rw [finiteIdeleNorm_def, finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw => by
        by_contra h
        exact hw (localAbs_eq_one_of_unit (hT w h).2)]
      simp only [localAbsCpow]
      generalize T = T'
      induction T' using Finset.induction_on with
      | empty => simp
      | @insert v F hv ih => rw [Finset.prod_insert hv, Finset.prod_insert hv, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (localAbs_pos _).le (Finset.prod_nonneg fun w _ => (localAbs_pos _).le), ih]
    have hsub : D.fin.toFinset ⊆ T := fun w hw => by
      simp only [T, Set.Finite.mem_toFinset] at hw ⊢
      exact Or.inl hw
    rw [hC, hab, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun w (hw : w ∈ D.fin.toFinset) => (if_pos (D.fin.mem_toFinset.1 hw)).symm :
        ∀ w ∈ D.fin.toFinset, _ = if w ∈ S then
          (if w ∈ P then phi (LocalDeterminantGroup Uw w) (D.cW w) else fU (LocalDeterminantGroup Uw w) (D.cW w)⁻¹) (loc w g : w.adicCompletion K) else 1),
      Finset.prod_subset hsub fun w _ hw => if_neg (mt D.fin.mem_toFinset.2 hw), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold tateLocalFactor
    by_cases hw : w ∈ S
    · rw [if_pos hw, if_pos hw]
      by_cases hP : w ∈ P
      · rw [if_pos hP, if_pos hP, cfun_units_val]; ring
      · rw [if_neg hP, if_neg hP]
        by_cases hV : loc w g ∈ LocalDeterminantGroup Uw w
        · rw [if_pos hV, restrictedChar_coe_of_mem _ _ hV, localAbsCpow_eq_one_of_unit s (D.unit w _ hV), MonoidHom.inv_apply, mul_one, Units.mul_inv]
        · rw [if_neg hV, restrictedChar_eq_zero_of_notMem _ fun ⟨u, hu, e⟩ => hV (Units.ext e ▸ hu), mul_zero]
    · rw [if_neg hw, if_neg hw, if_pos ((v_le_iff _).1 (hc w hw)), mul_one]
  · push Not at hc
    obtain ⟨w, hw, hv⟩ := hc
    refine Finset.prod_eq_zero (i := w) (by_contra fun h => hv.ne' (hT w h).2) ?_
    rw [tateLocalFactor, if_neg hw, if_neg fun h => hv.not_ge ((v_le_iff _).2 h)]

theorem cpow_inv_ofReal {x : ℝ} (hx : 0 ≤ x) (s : ℂ) : ((x⁻¹ : ℝ) : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem term_eq (hI : ArtinAllFieldsProofs.Z.X.HeadFourierInv) (D : Dat ι χ k (LocalDeterminantGroup Uw)) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w)
    (hP : P ⊆ S) (hne : P.Nonempty) (hp : ∀ w ∈ P, (p : 𝓞 K) ∈ w.asIdeal) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)
    (ha : ∀ w ∈ S, loc w (dt a) = 1) (l : Kˣ) (s : ℂ) :
    (ArtinAllFieldsProofs.Z.X.absA a : ℂ) ^ (-s) * (ArtinSoluble.X.Katz.ft P (ArtinAllFieldsProofs.Z.X.hA ι S P U a χ k) (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val *
      (∏ σ, σ (l : K) ^ (-k σ)) * (((|Algebra.norm ℚ (l : K)| : ℚ) : ℂ) ^ (-s))) =
      ∏ᶠ w, tateLocalFactor D P s w (loc w (ArtinAllFieldsProofs.Z.X.principalIdele K l * (dt a)⁻¹)) := by
  rw [fourier_testFunction_eq hI D hm hP hne hp a ha l, psiF_fin]
  split_ifs with h
  · have hC : D.C (ArtinAllFieldsProofs.Z.X.principalIdele K l * (dt a)⁻¹) = (∏ σ, σ (l : K) ^ (-k σ)) * (D.C (dt a))⁻¹ := by
      rw [map_mul, D.C_alg]
      congr 1
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
    have hab : ((finiteIdeleNorm (ArtinAllFieldsProofs.Z.X.principalIdele K l * (dt a)⁻¹) : ℝ) : ℂ) ^ s =
        (ArtinAllFieldsProofs.Z.X.absA a : ℂ) ^ (-s) * (((|Algebra.norm ℚ (l : K)| : ℚ) : ℂ) ^ (-s)) := by
      have e : finiteIdeleNorm (dt a)⁻¹ = (finiteIdeleNorm (dt a))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
      rw [map_mul, e, finiteIdeleNorm_principalIdele, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.2 (abs_nonneg _))
        (inv_nonneg.2 (finiteIdeleNorm_pos _).le), cpow_inv_ofReal (abs_nonneg _), cpow_inv_ofReal (finiteIdeleNorm_pos _).le, finiteIdeleNorm_ideleDet, mul_comm]
      norm_cast
    rw [hC, hab]
    ring
  · ring

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
