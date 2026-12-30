import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CommutingOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)}

abbrev jacquetQuotientMap (σ : LocalCorrespondence.Irr x (m + 1)) : σ.V →ₗ[ℂ] Jac σ m := (JacquetKernel σ m).mkQ

theorem jacquetKernel_le_comap_levi_succ {g : GeneralLinearSucc x m} (hg : IsLev m g) : JacquetKernel σ m ≤ (JacquetKernel σ m).comap (σ.π g) := by
  conv_lhs => unfold JacquetKernel
  rw [Submodule.span_le]
  rintro _ ⟨u, a, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, blockUnipotent_eq_upperUnipotent, ← Module.End.mul_apply, ← map_mul, lev_conj hg, map_mul,
    Module.End.mul_apply]
  exact Submodule.subset_span ⟨_, _, rfl⟩

def LeviJacquetAction (σ : LocalCorrespondence.Irr x (m + 1)) (g : GeneralLinearSucc x m) : Jac σ m →ₗ[ℂ] Jac σ m :=
  if h : IsLev m g then (JacquetKernel σ m).mapQ (JacquetKernel σ m) (σ.π g) (jacquetKernel_le_comap_levi_succ h) else 0

theorem PJ_jacquetQuotientMap {g : GeneralLinearSucc x m} (hg : IsLev m g) (a : σ.V) : LeviJacquetAction σ g (jacquetQuotientMap σ a) = jacquetQuotientMap σ (σ.π g a) := by
  rw [LeviJacquetAction, dif_pos hg]; rfl

theorem leviJacquetAction_mul (hu : RamanujanSelberg.Unif x.v ϖ) {g h : GeneralLinearSucc x m} (hg : IsLev m g) (hh : IsLev m h) (y : Jac σ m) :
    LeviJacquetAction σ (g * h) y = LeviJacquetAction σ g (LeviJacquetAction σ h y) := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [PJ_jacquetQuotientMap (lev_mul hu hg hh), PJ_jacquetQuotientMap hh, PJ_jacquetQuotientMap hg, map_mul, Module.End.mul_apply]

theorem PJ_eq_character_smul_of_mem_JE (hu : RamanujanSelberg.Unif x.v ϖ) {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) {l : GeneralLinearSucc x m} (hl : l ∈ LOm x m) :
    LeviJacquetAction σ l y = χ (l.val (LastIndex₄ m) (LastIndex₄ m)) • y := by
  have hlev : IsLev m l := ((mem_integralLevi_succ_iff hu).1 hl).1
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl, h⟩ := hz
    rw [← secondBlockDet_eq_last_entry]
    exact (PJ_jacquetQuotientMap hlev a).trans (h l hl)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul t a _ ha => rw [map_smul, ha, smul_comm]

variable (hχ : IsChi c ϖ χ) {j : ℕ} (hj : j ≤ m)

def HeckeJacquetOperator (σ : LocalCorrespondence.Irr x (m + 1)) : Jac σ m →ₗ[ℂ] Jac σ m :=
  ∑ δ ∈ LeviElementOrbit hχ hj, (χ (δ.out.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • LeviJacquetAction σ δ.out

theorem hk_eq_HJ_jacquetQuotientMap (a : σ.V) : hk σ m χ (lp j ϖ : GeneralLinearSucc x m) a = HeckeJacquetOperator hχ hj σ (jacquetQuotientMap σ a) := by
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ (orb_finite hχ.1 (PP.of_lp (m := m) hχ.1 hj).1), HeckeJacquetOperator,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [secondBlockDet_eq_last_entry, LinearMap.smul_apply, PJ_jacquetQuotientMap (PP_and_card_eq_pow_of_mem_Ob hχ hj hδ).1.1]
  rfl

theorem heckeOnJacquet_eq_heckeJacquetOperator (y : Jac σ m) : hkQ σ m χ (lp j ϖ : GeneralLinearSucc x m) y = HeckeJacquetOperator hχ hj σ y := by
  rw [hkQ, hk_eq_HJ_jacquetQuotientMap hχ hj]
  exact congrArg _ (Quotient.out_eq y)

include hχ hj in
theorem jacquetQuotientMap_heckeOperator (hF : ∀ (l : GeneralLinearSucc x m) (v : σ.V), Pos m ϖ l → jacquetQuotientMap σ (star σ m l v) = (idx (x := x) (n := m + 1) m l : ℂ) • jacquetQuotientMap σ (σ.π l v))
    (v : σ.V) : jacquetQuotientMap σ (hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v) = ((x.q : ℂ) ^ j) • HeckeJacquetOperator hχ hj σ (jacquetQuotientMap σ v) := by
  rw [heckeOperator_eq_sum_orbit hχ hj, map_sum, HeckeJacquetOperator, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  obtain ⟨h1, h2⟩ := PP_and_card_eq_pow_of_mem_Ob hχ hj hδ
  rw [map_smul, hF _ _ (h1.pos hχ.1), idx_card, h2, LinearMap.smul_apply, PJ_jacquetQuotientMap h1.1, smul_comm, Nat.cast_pow]

theorem heckeJacquetOperator_comm (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ m) {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) :
    HeckeJacquetOperator hχ hi σ (HeckeJacquetOperator hχ hj σ y) = HeckeJacquetOperator hχ hj σ (HeckeJacquetOperator hχ hi σ y) := by
  have hu := hχ.1
  have key : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m), HeckeJacquetOperator hχ ha σ (HeckeJacquetOperator hχ hb σ y) =
      ∑ h ∈ LeviElementOrbit hχ ha, ∑ h' ∈ LeviElementOrbit hχ hb, (χ ((h.out * h'.out).val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • LeviJacquetAction σ (h.out * h'.out) y := by
    intro a b ha hb
    simp only [HeckeJacquetOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => ?_
    have l1 := (PP_and_card_eq_pow_of_mem_Ob hχ ha hh).1.1
    have l2 := (PP_and_card_eq_pow_of_mem_Ob hχ hb hh').1.1
    rw [leviJacquetAction_mul hu l1 l2, lev_mul_last l1, map_mul, mul_inv, smul_smul, mul_comm]
  rw [key hi hj, key hj hi]
  let H : Subgroup (GeneralLinearSucc x m) := Subgroup.centralizer {(lp m ϖ : GeneralLinearSucc x m)}
  refine orb_comm tr H (fun k hk => (lev_iff_comm hu).1 ((mem_integralLevi_succ_iff hu).1 hk).1) tr_mul tr_tr (fun k hk => transpose_mem_integralLevi₂ hu hk)
    (fun g hg => transpose_mem_doubleCoset_integralLevi hu hm ((lev_iff_comm hu).2 hg)) ((lev_iff_comm hu).1 (PP.of_lp hu hi).1)
    ((lev_iff_comm hu).1 (PP.of_lp hu hj).1) (F := fun g => (χ (g.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • LeviJacquetAction σ g y) ?_
    (fun δ => mem_leviElementOrbit_iff hχ hi) (fun δ => mem_leviElementOrbit_iff hχ hj)
  intro g k hk
  have hkl : IsLev m k := ((mem_integralLevi_succ_iff hu).1 hk).1
  by_cases hg : IsLev m g
  · show _ • LeviJacquetAction σ (g * k) y = _
    rw [leviJacquetAction_mul hu hg hkl, PJ_eq_character_smul_of_mem_JE hu hy hk, map_smul, smul_smul, lev_mul_last hg, map_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ (chi_ne χ (lev_last_ne hkl)), mul_one]
  · have hgk : ¬ IsLev m (g * k) := fun h => hg (by simpa using lev_mul hu h (lev_inv hu hkl))
    simp [LeviJacquetAction, dif_neg hg, dif_neg hgk]

include hχ in
theorem heckeOnJacquet_eq_leviJacquetAction_of_central (l : GeneralLinearSucc x m) (hl : IsLev m l) (hc' : ∀ g, IsLev m g → g * l = l * g) (hL : χ (l.val (LastIndex₄ m) (LastIndex₄ m)) = 1)
    {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) : hkQ σ m χ l y = LeviJacquetAction σ l y := by
  have hu := hχ.1
  have horb : MulAction.orbit (LOm x m) (l : GeneralLinearSucc x m ⧸ LOm x m) = {(l : GeneralLinearSucc x m ⧸ LOm x m)} := by
    ext δ
    rw [mem_orb, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, k', hk', e⟩
      rw [← QuotientGroup.out_eq' δ, e, hc' k ((mem_integralLevi_succ_iff hu).1 hk).1,
        QuotientGroup.mk_mul_of_mem _ hk', QuotientGroup.mk_mul_of_mem _ hk]
    · rintro rfl
      exact doubleCoset_out_iff.2 ⟨1, one_mem _, 1, one_mem _, by group⟩
  obtain ⟨s, hs, es⟩ := out_mk (U := LOm x m) l
  have hsl : IsLev m s := ((mem_integralLevi_succ_iff hu).1 hs).1
  rw [hkQ, hk]
  show ∑ᶠ h ∈ MulAction.orbit (LOm x m) (l : GeneralLinearSucc x m ⧸ LOm x m), _ = _
  rw [horb, finsum_mem_singleton, es, secondBlockDet_eq_last_entry, lev_mul_last hl, map_mul, hL, one_mul]
  show _ • jacquetQuotientMap σ _ = _
  rw [← PJ_jacquetQuotientMap (lev_mul hu hl hsl), show jacquetQuotientMap σ (Quotient.out y) = y from Quotient.out_eq y, leviJacquetAction_mul hu hl hsl,
    PJ_eq_character_smul_of_mem_JE hu hy hs, map_smul, smul_smul, inv_mul_cancel₀ (chi_ne χ (lev_last_ne hsl)), one_smul]

theorem lm_apply (a b : Fin (m + 1)) : (lm m 1 ϖ : GeneralLinearSucc x m).val a b = if a = b then (if a = LastIndex₄ m then (ϖ : x.K) else 1) else 0 := by
  rw [ArtinGalois.CyclicBaseChangeInputs.lm, diag_apply]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab]
    by_cases ha : a = LastIndex₄ m
    · subst ha; simp
    · rw [if_neg ha, if_neg (fun h => ha (Fin.ext (by have := a.isLt; simp; omega)))]
      simp
  · rw [if_neg hab, if_neg hab]

theorem lm_lev : IsLev m (lm m 1 ϖ : GeneralLinearSucc x m) :=
  isLev_iff.2 fun a ha => ⟨by rw [lm_apply, if_neg ha], by rw [lm_apply, if_neg (Ne.symm ha)]⟩

theorem lm_comm {g : GeneralLinearSucc x m} (hg : IsLev m g) : g * lm m 1 ϖ = lm m 1 ϖ * g := by
  have e : (lm m 1 ϖ : GeneralLinearSucc x m).val = Matrix.diagonal fun a => if a = LastIndex₄ m then (ϖ : x.K) else 1 :=
    Matrix.ext fun a b => by rw [lm_apply, Matrix.diagonal_apply]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, e, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hb : b = LastIndex₄ m <;> by_cases ha : a = LastIndex₄ m
  · simp [ha, hb, mul_comm]
  · subst hb; simp [(isLev_iff.1 hg a ha).1]
  · subst ha; simp [(isLev_iff.1 hg b hb).2]
  · simp [ha, hb]

theorem lp_mul_lm : (lp m ϖ : GeneralLinearSucc x m) * lm m 1 ϖ = RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ := by
  have e : (lm m 1 ϖ : GeneralLinearSucc x m).val = Matrix.diagonal fun a => if a = LastIndex₄ m then (ϖ : x.K) else 1 :=
    Matrix.ext fun a b => by rw [lm_apply, Matrix.diagonal_apply]
  have e' : (RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ : GeneralLinearSucc x m).val = Matrix.diagonal fun a => if a.val < m + 1 then (ϖ : x.K) else 1 := rfl
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, e, e', Matrix.mul_diagonal, lp_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = LastIndex₄ m
    · simp [ha]
    · simp [ha, lt_iff.2 ha, a.isLt]
  · simp [hab]
end ArtinGaloisProofs.f42
