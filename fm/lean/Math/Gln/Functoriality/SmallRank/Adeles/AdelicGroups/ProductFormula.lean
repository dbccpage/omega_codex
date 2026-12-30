import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem finiteAdelicAbs_toFiniteAdelesAway (x : F) : finiteAdelicAbs F S0 (toFiniteAdelesAway F S0 x) = finiteAbsAway S0 x := rfl
theorem semilocalAbs_toSemilocalRing (x : F) : semilocalAbs F S0 (toSemilocalRing F S0 x) = absR S0 x := by
  rw [semilocalAbs, absR, ← Finset.prod_coe_sort S0]
  congr 1; exact Finset.prod_congr rfl fun w _ => abs_re w x
theorem semilocalAbs_mul_finiteAbs_eq_one {x : F} (hx : x ≠ 0) : absR S0 x * finiteAbsAway S0 x = 1 := by
  rw [← CellEstimates.product_formula S0 hx, finiteAbsAway_eq_finiteAbsOutside, absR]
  simp only [absv_eq_fun_absv]
  congr 2
  exact Fintype.prod_equiv (plE F) _ _ fun w => (abs_re w _).symm
theorem prod_formula {x : F} (hx : x ≠ 0) : semilocalAbs F S0 (toSemilocalRing F S0 x) * finiteAdelicAbs F S0 (toFiniteAdelesAway F S0 x) = 1 := by
  rw [semilocalAbs_toSemilocalRing, finiteAdelicAbs_toFiniteAdelesAway, semilocalAbs_mul_finiteAbs_eq_one hx]
theorem finiteAbs_pos {x : F} (hx : x ≠ 0) : 0 < finiteAbsAway S0 x := by rw [finiteAbsAway_eq_finiteAbsOutside]; exact CellEstimates.finiteAbsOutside_pos hx
theorem absR_pos {x : F} (hx : x ≠ 0) : 0 < absR S0 x :=
  (pos_iff_pos_of_mul_pos (by rw [semilocalAbs_mul_finiteAbs_eq_one hx]; exact one_pos)).2 (finiteAbs_pos hx)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem adelicAbsDet_rationalGL (γ : GL ι F) : abDet (rationalToAdelicGL₃ γ : AdelicGL F S0 ι) = 1 := by
  rw [← prod_formula (S0 := S0) γ.det_ne_zero, RingHom.map_det, RingHom.map_det]; rfl
theorem rationalPointsGL_le_normOne : ΓL F S0 ι ≤ G1 F S0 ι :=
  Subgroup.closure_mono (by rintro _ ⟨γ, rfl⟩; exact adelicAbsDet_rationalGL γ)
end
namespace GlobalAddCharacter
variable (ψ : GlobalAddCharacter F S0)
theorem f_eq (q : F) : ψ.toPsi.f q = ∏ᶠ v, (ψ.loc v (toV v.1 q) : ℂ) := ψ.prod q
theorem re_add (w) (x y : ℝ) : ψ.re w (x + y) = ψ.re w x * ψ.re w y := by
  simp [GlobalAddCharacter.re, mul_add, Complex.exp_add]
@[simp] theorem re_zero (w) : ψ.re w 0 = 1 := by simp [GlobalAddCharacter.re]
theorem re_neg (w) (x : ℝ) : ψ.re w (-x) = (ψ.re w x)⁻¹ := by simp [GlobalAddCharacter.re, Complex.exp_neg]
theorem re_norm (w) (x : ℝ) : ‖ψ.re w x‖ = 1 := by
  rw [GlobalAddCharacter.re, Complex.norm_exp]; simp
theorem re_cont (w) : Continuous (ψ.re w) := by unfold GlobalAddCharacter.re; fun_prop
def af (x : Af F S0) : ℂ := ∏ᶠ v, (ψ.loc v (finiteAdeleEval v x) : ℂ)
theorem finite_mulSupport_localCharacter (x : Af F S0) : (Function.mulSupport fun v => (ψ.loc v (finiteAdeleEval v x) : ℂ)).Finite :=
  (eventually_cofinite.1 (eventually_norm_finiteAdeleEval_le_one x)).subset fun v hv h => hv (by simp [ψ.loc_triv v _ h])
theorem finiteAdelicChar_add (x y : Af F S0) : ψ.af (x + y) = ψ.af x * ψ.af y := by
  rw [af, af, af, ← finprod_mul_distrib (ψ.finite_mulSupport_localCharacter x) (ψ.finite_mulSupport_localCharacter y)]
  simp [AddChar.map_add_eq_mul]
@[simp] theorem finiteAdelicChar_zero : ψ.af 0 = 1 := by simp [af]
theorem finiteAdelicChar_neg (x : Af F S0) : ψ.af (-x) = (ψ.af x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← finiteAdelicChar_add, neg_add_cancel, finiteAdelicChar_zero])
theorem norm_finiteAdelicChar (x : Af F S0) : ‖ψ.af x‖ = 1 :=
  finprod_induction (fun z : ℂ => ‖z‖ = 1) norm_one (fun a b ha hb => by rw [norm_mul, ha, hb, one_mul])
    fun _ => Circle.norm_coe _
theorem finiteAdelicChar_eq_one_of_integral {x : Af F S0} (h : ∀ v, ‖finiteAdeleEval v x‖ ≤ 1) : ψ.af x = 1 := by
  simp [af, fun v => ψ.loc_triv v _ (h v)]
theorem isLocallyConstant_finiteAdelicChar : IsLocallyConstant ψ.af := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, y - x ∈ IntegralFiniteAdeles₃ F S0 :=
    (continuous_sub_right x).continuousAt.eventually (isOpen_integralFiniteAdeles₃.mem_nhds (by simp))
  filter_upwards [this] with y hy
  rw [← sub_add_cancel y x, finiteAdelicChar_add, ψ.finiteAdelicChar_eq_one_of_integral hy, one_mul]
theorem continuous_finiteAdelicChar : Continuous ψ.af := ψ.isLocallyConstant_finiteAdelicChar.continuous
theorem finiteAdelicChar_toFiniteAdelesAway (q : F) : ψ.af (toFiniteAdelesAway F S0 q) = ψ.toPsi.f q := (ψ.prod q).symm
def rr (x : RR F S0) : ℂ := (∏ w, ψ.re w (x.1 w)) * ∏ v, (ψ.ψS v (x.2 v) : ℂ)
theorem semilocalChar_add (x y : RR F S0) : ψ.rr (x + y) = ψ.rr x * ψ.rr y := by
  simp only [rr, Prod.fst_add, Prod.snd_add, Pi.add_apply, re_add, AddChar.map_add_eq_mul,
    Circle.coe_mul, Finset.prod_mul_distrib]; ring
@[simp] theorem semilocalChar_zero : ψ.rr 0 = 1 := by simp [rr]
theorem semilocalChar_neg (x : RR F S0) : ψ.rr (-x) = (ψ.rr x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← semilocalChar_add, neg_add_cancel, semilocalChar_zero])
theorem norm_semilocalChar₂ (x : RR F S0) : ‖ψ.rr x‖ = 1 := by
  rw [rr, norm_mul, norm_prod, norm_prod, Finset.prod_eq_one fun w _ => ψ.re_norm w _,
    Finset.prod_eq_one fun v _ => Circle.norm_coe _, one_mul]
theorem continuous_semilocalChar : Continuous ψ.rr :=
  (continuous_finsetProd _ fun w _ => (ψ.re_cont w).comp (by fun_prop)).mul
    (continuous_finsetProd _ fun v _ => continuous_subtype_val.comp ((ψ.cont v).comp (by fun_prop)))
theorem finiteChar_eq_semilocalChar_neg (q : F) : ψ.toPsi.f q = ψ.rr (toSemilocalRing F S0 (-q)) := by
  rw [Psi.f, rr, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]; rfl
theorem semilocalChar_mul_finiteAdelicChar_eq_one (q : F) : ψ.rr (toSemilocalRing F S0 q) * ψ.af (toFiniteAdelesAway F S0 q) = 1 := by
  rw [finiteAdelicChar_toFiniteAdelesAway, finiteChar_eq_semilocalChar_neg, ← semilocalChar_add, map_neg, add_neg_cancel, semilocalChar_zero]
theorem genericCharacterArg_finiteAdeleEval (v : Pf F S0) (x : FiniteAdelicSymplecticGroup F S0 n) :
    genericCharacterArg 2⁻¹ (spMap (finiteAdeleEval v) x) = finiteAdeleEval v (genericCharacterArg (toFiniteAdelesAway F S0 2⁻¹) x) := by
  rw [← genericCharacterArg_spMap]; congr 1
  exact ((map_inv₀ (toV v.1) 2).trans (by rw [map_ofNat])).symm
theorem N_eq (x : GA F S0 n) : ψ.N x = ψ.rr (fun w => genericCharacterArg 2⁻¹ (x.1.1 w), fun v => genericCharacterArg 2⁻¹ (x.1.2 v)) *
    ψ.af (genericCharacterArg (toFiniteAdelesAway F S0 2⁻¹) x.2) := by
  simp only [N, rr, af, genericCharacterArg_finiteAdeleEval]
theorem N_norm (x : GA F S0 n) : ‖ψ.N x‖ = 1 := by rw [N_eq, norm_mul, norm_semilocalChar₂, norm_finiteAdelicChar, one_mul]
theorem N_ne (x : GA F S0 n) : ψ.N x ≠ 0 := norm_ne_zero_iff.1 (by rw [N_norm]; exact one_ne_zero)
theorem N_cont : Continuous (ψ.N : GA F S0 n → ℂ) := by
  rw [funext ψ.N_eq]
  exact (ψ.continuous_semilocalChar.comp ((continuous_pi fun w => (continuous_genericCharacterArg _).comp (by fun_prop)).prodMk
    (continuous_pi fun v => (continuous_genericCharacterArg _).comp (by fun_prop)))).mul
    (ψ.continuous_finiteAdelicChar.comp ((continuous_genericCharacterArg _).comp continuous_snd))
@[simp] theorem N_one : ψ.N (1 : GA F S0 n) = 1 := by simp [N_eq, rr]
theorem N_split (x : GA F S0 n) : ψ.N x = ψ.N (x.1, 1) * ψ.N (1, x.2) := by simp [N_eq, rr]
theorem N_mul {x y : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) (hy : y ∈ adelicUnipotentRadicalSp S0 (wtB n)) :
    ψ.N (x * y) = ψ.N x * ψ.N y := by
  obtain ⟨a, b, c⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  obtain ⟨a', b', c'⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hy
  rw [N_eq, N_eq, N_eq, mul_mul_mul_comm, ← semilocalChar_add, ← finiteAdelicChar_add, ← genericCharacterArg_mul _ c c']
  congr 2
  exact Prod.ext (funext fun w => genericCharacterArg_mul _ (a w) (a' w)) (funext fun v => genericCharacterArg_mul _ (b v) (b' v))
theorem N_inv {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) : ψ.N x⁻¹ = (ψ.N x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ψ.N_mul (inv_mem hx) hx, inv_mul_cancel, N_one])
theorem N_rat (γ : Sp n F) : ψ.N (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ) = 1 := by
  rw [N_eq, genericCharacterArg_spMap, ← ψ.semilocalChar_mul_finiteAdelicChar_eq_one (genericCharacterArg 2⁻¹ γ)]
  congr 2
  exact Prod.ext (funext fun w => genericCharacterArg_spMap_half _ γ) (funext fun v => genericCharacterArg_spMap_half _ γ)
theorem N_Γ {γ : GA F S0 n} (h : γ ∈ ΓG S0 n) : ψ.N γ = 1 := by
  obtain ⟨γ, rfl⟩ := mem_ΓG.1 h; exact ψ.N_rat γ
theorem unipotentChar_realPlaceEmbedding (w) (x : Sp n ℝ) : ψ.N (realPlaceEmbeddingSp w x : GA F S0 n) = ψ.re w (genericCharacterArg 2⁻¹ x) := by
  classical
  simp only [N_eq, rr, realPlaceEmbeddingSp, Pi.one_apply, genericCharacterArg_one, finiteAdelicChar_zero, AddChar.map_zero_eq_one,
    Circle.coe_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single w (fun w' _ h => by simp [h]) (by simp)]; simp
theorem genericCharacter_sPlaceEmbeddingSp (v : S0) (x : Sp n (Fv F v.1)) : ψ.N (jS v x) = ψ.ψS v (genericCharacterArg 2⁻¹ x) := by
  classical
  simp only [N_eq, rr, jS, Pi.one_apply, genericCharacterArg_one, finiteAdelicChar_zero, re_zero, Finset.prod_const_one, mul_one,
    one_mul]
  rw [Finset.prod_eq_single v (fun w' _ h => by simp [h]) (by simp)]; simp
theorem genericCharacter_finitePlaceEmbeddingSp (v : Pf F S0) (x : Sp n (Fv F v.1)) :
    ψ.N ((1, finitePlaceEmbeddingSp v x) : GA F S0 n) = ψ.loc v (genericCharacterArg 2⁻¹ x) := by
  rw [N, finprod_eq_single _ v fun v' h => by simp [eval_finitePlaceEmbeddingSp_of_ne h]]
  simp [eval_finitePlaceEmbeddingSp_self]
end GlobalAddCharacter
end SymplecticTransfer
