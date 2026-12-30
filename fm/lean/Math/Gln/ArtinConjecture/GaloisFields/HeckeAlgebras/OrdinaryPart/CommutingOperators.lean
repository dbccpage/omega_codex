import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.HeckeOperatorFixedVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)}
variable (hχ : IsChi c ϖ χ)
include hχ

theorem star_comp (hc : 1 ≤ c) {a b : GeneralLinearSucc x m} (ha : ∀ u ∈ NN x m, a * u * a⁻¹ ∈ NN x m)
    (hb : ∀ u ∈ NN x m, b * u * b⁻¹ ∈ NN x m) (fa : Finite (ConjugateSubgroupQuotient (NN x m) a)) (fb : Finite (ConjugateSubgroupQuotient (NN x m) b))
    {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) : star σ m a (star σ m b v) = star σ m (a * b) v := by
  rw [star_eq_cosetSum, star_eq_cosetSum, star_eq_cosetSum, ← cosetSum_comp_eq_cosetSum_mul ha hb (F := fun h => σ.π h v)
    (fun g k hk => by rw [map_mul, Module.End.mul_apply, apply_eq_self_of_mem_EJ_of_mem_NN hχ hc hv hk])]
  refine congrArg (ConjugateQuotientSum (NN x m) a) (funext fun g => ?_)
  rw [ConjugateQuotientSum, ConjugateQuotientSum, map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun u => by simp only [map_mul, Module.End.mul_apply]

theorem z_fin : Finite (ConjugateSubgroupQuotient (NN x m) (lp m ϖ : GeneralLinearSucc x m)) := finite_conjugateSubgroupQuotient_leviElement hχ.1 le_rfl

def CentralOperatorLinearMap (σ : LocalCorrespondence.Irr x (m + 1)) : σ.V →ₗ[ℂ] σ.V where
  toFun := centralBlockOperator σ m ϖ
  map_add' v w := star_add (z_fin hχ) v w
  map_smul' a v := star_smul (z_fin hχ) a v

theorem centralOperatorLinearMap_apply (v : σ.V) : CentralOperatorLinearMap hχ σ v = centralBlockOperator σ m ϖ v := rfl

theorem z_comm {g : GeneralLinearSucc x m} (hg : IsLev m g) : g * lp m ϖ = lp m ϖ * g :=
  Subgroup.mem_centralizer_singleton_iff.1 ((lev_iff_comm hχ.1).1 hg)

theorem heckeOperator_centralBlockOperator_comm (hc : 1 ≤ c) {j : ℕ} (hj : j ≤ m) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) :
    hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) (centralBlockOperator σ m ϖ v) = centralBlockOperator σ m ϖ (hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v) := by
  rw [heckeOperator_eq_sum_orbit hχ hj, heckeOperator_eq_sum_orbit hχ hj, ← centralOperatorLinearMap_apply hχ (Finset.sum _ _), map_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [map_smul, centralOperatorLinearMap_apply, centralBlockOperator, centralBlockOperator]
  congr 1
  have hp := (PP_and_card_eq_pow_of_mem_Ob hχ hj hδ).1
  have hz := PP.of_lp (m := m) hχ.1 le_rfl
  rw [star_comp hχ hc hp.2.1 hz.2.1 (finite_QN_of_mem_Ob hχ hj hδ) (z_fin hχ) hv,
    star_comp hχ hc hz.2.1 hp.2.1 (z_fin hχ) (finite_QN_of_mem_Ob hχ hj hδ) hv, z_comm hχ hp.1]

theorem heckeOperator_top_eq_centralBlockOperator (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) :
    hkJ σ m χ (lp m ϖ : GeneralLinearSucc x m) v = centralBlockOperator σ m ϖ v := by
  obtain ⟨s, hs, es⟩ := out_mk (U := LOm x m) (lp m ϖ : GeneralLinearSucc x m)
  have hO : LeviElementOrbit hχ le_rfl = {((lp m ϖ : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ LOm x m)} := by
    ext δ
    rw [mem_leviElementOrbit_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, k', hk', e⟩
      rw [← QuotientGroup.out_eq' δ, e, z_comm hχ ((mem_integralLevi_succ_iff hχ.1).1 hk).1,
        QuotientGroup.mk_mul_of_mem _ hk', QuotientGroup.mk_mul_of_mem _ hk]
    · rintro rfl
      exact doubleCoset_out_iff.2 ⟨1, one_mem _, 1, one_mem _, by group⟩
  rw [heckeOperator_eq_sum_orbit hχ le_rfl, hO, Finset.sum_singleton, es]
  have hsP := PP.of_integralLevi (c := 1) hχ.1 le_rfl hs
  have hz := PP.of_lp (m := m) hχ.1 le_rfl
  have fs : Finite (ConjugateSubgroupQuotient (NN x m) s) := Nat.finite_of_card_ne_zero (by rw [card_conjugateSubgroupQuotient_integralLevi hχ.1 hs]; exact one_ne_zero)
  rw [← star_comp hχ hc hz.2.1 hsP.2.1 (z_fin hχ) fs hv, lev_mul_last hz.1, lp_apply, if_pos rfl,
    if_neg (by simp), one_mul]
  have e1 : star σ m s v = χ (s.val (LastIndex₄ m) (LastIndex₄ m)) • v := by
    obtain ⟨hsub, -⟩ := (Nat.card_eq_one_iff_unique.1 (card_conjugateSubgroupQuotient_integralLevi hχ.1 hs))
    let u0 : ConjugateSubgroupQuotient (NN x m) s := ((1 : NN x m) : ConjugateSubgroupQuotient (NN x m) s)
    rw [star_eq_cosetSum, ConjugateQuotientSum, finsum_eq_single _ u0 (fun u hu => absurd (Subsingleton.elim u u0) hu), map_mul,
      Module.End.mul_apply, apply_eq_character_smul_of_mem_EJ hχ hc hv (hasSmallLastRow_of_mem_integralLevi hχ.1 hs), map_smul, apply_eq_self_of_mem_EJ_of_mem_NN hχ hc hv (Quotient.out u0 : NN x m).2]
  rw [e1, star_smul (z_fin hχ), smul_smul, inv_mul_cancel₀, one_smul]
  · rfl
  · exact chi_ne χ (lev_last_ne hsP.1)

theorem centralBlockOperator_mem_eigenspace (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) : centralBlockOperator σ m ϖ v ∈ ParahoricEigenvectors σ m c ϖ χ := by
  rw [← heckeOperator_top_eq_centralBlockOperator hχ hc hv]; exact heckeOperator_leviElement_mem_eigenspace hχ le_rfl hc hv

theorem chi_one {z : x.K} (h : Valued.v (z - 1) ≤ Valued.v ((ϖ : x.K) ^ c)) : χ z = 1 := hχ.2.2 z h

theorem finiteDimensional_twistedFixedSubmodule (hc : 1 ≤ c) : FiniteDimensional ℂ (TwistedFixedSubmodule σ c ϖ χ) := by
  have hu := hχ.1
  let H : Subgroup (GeneralLinearSucc x m) :=
    { carrier := {g | HasSmallLastRow m c ϖ g ∧ χ (g.val (LastIndex₄ m) (LastIndex₄ m)) = 1}
      one_mem' := ⟨HasSmallLastRow.one, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨ha.1.mul hb.1, by rw [chi_mul hχ hc ha.1 hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨ha.1.inv hu hc, by
        have := chi_mul hχ hc ha.1 (ha.1.inv hu hc)
        rw [mul_inv_cancel, ha.2, one_mul] at this
        simpa using this.symm⟩ }
  have hne : ((ϖ : x.K) ^ c) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hH : IsOpen (H : Set (GeneralLinearSucc x m)) := by
    refine H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (x := (RamanujanSelberg.KO x.v (m + 1) : Set (GeneralLinearSucc x m)) ∩
      ⋂ a, ⋂ b, {g : GeneralLinearSucc x m | ‖(g.val a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b) / (ϖ : x.K) ^ c‖ < 1}) ?_ ?_)
    · refine Filter.inter_mem (IsOpen.mem_nhds ?_ (one_mem _)) (IsOpen.mem_nhds ?_ ?_)
      · rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
      · exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
          isOpen_lt (continuous_norm.comp (((Units.continuous_val.matrix_elem a b).sub continuous_const).div_const _))
            continuous_const
      · simp only [Set.mem_iInter]; intro a b; simp
    · rintro g ⟨hK, hg⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hg
      have hv : ∀ a b, Valued.v (g.val a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b) ≤ Valued.v ((ϖ : x.K) ^ c) := by
        intro a b
        have h1 := Valued.toNormedField.norm_le_one_iff.1 (hg a b).le
        rw [← div_mul_cancel₀ (g.val a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b) hne, map_mul]
        exact mul_le_of_le_one_left' h1
      refine ⟨⟨hK, fun a ha => by simpa [Matrix.one_apply_ne (Ne.symm ha)] using hv (LastIndex₄ m) a⟩, chi_one hχ ?_⟩
      simpa using hv (LastIndex₄ m) (LastIndex₄ m)
  have hadm : SymplecticTransfer.Admis σ.π := (LocalHarmonicAnalysis.Jac.glD x.v (Fin (m + 1))).irr_adm (LocalCorrespondence.GenericIrreducibleCharacters.good σ).1 (LocalCorrespondence.GenericIrreducibleCharacters.good σ).2
  obtain ⟨W, hW, hW'⟩ := hadm.2 H hH
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun v hv => hW' v fun g hg => by
    rw [apply_eq_character_smul_of_mem_EJ hχ hc hv hg.1, hg.2, one_smul]
end ArtinGaloisProofs.f42
