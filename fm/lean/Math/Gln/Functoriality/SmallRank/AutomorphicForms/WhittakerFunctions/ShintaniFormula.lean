import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.WhittakerCoefficient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {𝔣 : Fam n v}
theorem casselman_shalika_spherical_section (hc : Continuous ψ) (hψ : Unram v ψ) (hU : 𝔣.Unr) {χ : 𝔣.Z} (hχ : 𝔣.IsSat χ) {Λ} (hΛ : 𝔣.Jac ψ Λ) (e : 𝔣.Y ≃ₗ[ℂ] ℂ) :
    ∃ (c : ℂ) (m : Fin 𝔣.β.r → ℤ), c ≠ 0 ∧ ∀ z, ∃ W, ∃ ξ ∈ 𝔣.InducedFamilySpace z, IsCasselmanShalika ψ (𝔣.y χ z) W ∧ ∀ a,
      Λ z (rt a ξ) =
        c * (∏ i, (qv v : ℂ) ^ (m i * z i)) * (∏ i, ∏ j ∈ Finset.Ioi i, (1 - 𝔣.y χ z i / 𝔣.y χ z j / (qv v : ℂ))) * W a := by
  have fl : 𝔣.Flat fun z => ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) n) := ⟨fun z => ofL_mem_Pi e hU hχ _, fun z z' k hk => by
    classical simp only [ofL_apply₂, fE, Set.indicator_apply, (Φy_L (y_ne hU.1 hχ _)).K (mul_mem w0_K hk)]⟩
  obtain ⟨c, m, c1, c2⟩ := unit_laurent (by simpa using hΛ.2.1 _ fl 1) (open_ne e hc hψ hU hχ hΛ)
  refine ⟨c, m, c1, fun z => ?_⟩
  obtain ⟨W, hW⟩ := exists_isCasselmanShalika hψ (𝔣.y χ z)
  refine ⟨W, _, ofL_mem_Pi e hU hχ (fE (Φy_L (y_ne hU.1 hχ z)) 0), hW, fun a => ?_⟩
  have := whittaker_fE_zero_eq_mul_prod (y_ne hU.1 hχ z) hψ (whittaker_comp_ofL_unipotent e hU hχ (hΛ.1 z).1)
  simp only [LinearMap.comp_apply] at this
  rw [cs_fam e hψ hU hχ (hΛ.1 z).1 hW, this, c2]
end LocalHarmonicAnalysis.Sph
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
def trivialSquareIntegrableRep (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι] (v : Pl K) : SymplecticTransfer.SqInt v ι where
  V := ℂ
  π := 1
  smooth := fun ξ => by simp
  irr := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
  ip := innerₛₗ ℂ
  ip_pos := fun x hx => by
    show 0 < RCLike.re (inner ℂ x x)
    rw [inner_self_eq_norm_sq]; have := norm_pos_iff.2 hx; positivity
  ip_symm := fun x y => by simp [mul_comm]
  ip_inv := fun g x y => by simp
  sq := fun x y => by
    have h1 := (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen (H := GL ι (Fv K v)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).2
    have hS : {g : GL ι (Fv K v) | ‖g.val.det‖ = 1} ⊆ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v))) := fun g hg => by
      refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, hg⟩
      have hd : ‖g.val default default‖ = 1 := by simpa [Matrix.det_unique] using hg
      rw [Subsingleton.elim i default, Subsingleton.elim j default, hd]
    have h2 : SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v))) {g : GL ι (Fv K v) | ‖g.val.det‖ = 1} ≤ 1 :=
      (measure_mono hS).trans h1.le
    show ∫⁻ g in {g : GL ι (Fv K v) | ‖g.val.det‖ = 1}, ‖(innerₛₗ ℂ x) y‖ₑ ^ 2 ∂(SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v)))) < ⊤
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) (h2.trans_lt ENNReal.one_lt_top)
instance uqB (n : ℕ) (i : Fin (borel n).r) : Unique ((borel n).B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
def tF (n : ℕ) (v : Pl K) : SymplecticTransfer.Fam n v := ⟨borel n, fun i => trivialSquareIntegrableRep _ v⟩
theorem unr_tF (n : ℕ) : (tF n v).Unr := ⟨Function.injective_id, fun i k hk => rfl⟩
theorem trivialFamily_isSatake_one (n : ℕ) : (tF n v).IsSat fun _ => 1 := fun i g hg => by
  show (1 : _) = _
  simp
theorem tF_y_one_eq_cpow_neg (n : ℕ) (z : Fin n → ℂ) : (tF n v).y (fun _ => 1) z = fun a => (qv v : ℂ) ^ (-z a) := funext fun a => by
  show 1 * _ = _
  rw [one_mul]; rfl
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow rt FSmooth)
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem map_scal {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (f : ∀ i, V i →ₗ[ℂ] V i) (c : ι → ℂ) (h : ∀ i, f i = c i • LinearMap.id) (x : ⨂[ℂ] i, V i) :
    PiTensorProduct.map f x = (∏ i, c i) • x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm]
    congr 1
    simp only [h, LinearMap.smul_apply, LinearMap.id_apply]
    exact MultilinearMap.map_smul_univ _ _ _
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
section
variable (χ : Cusp K (Fin 1)) (u : Fin 2 → ℂ)
theorem sig_π {μ : (Fv K v)ˣ →* ℂˣ} (hπ : ∀ (g : GLv (Fin 1) v) y, (χ.loc v).π g y = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) • y)
    (i : Fin (borel 2).r) (l : GLv ((borel 2).B i) v) :
    (sig χ u v i).π l = (((‖l.val.det‖ : ℝ) : ℂ) ^ u i * (μ (Matrix.GeneralLinearGroup.det l) : ℂ)) • LinearMap.id := by
  set l' : GLv (Fin 1) v := Units.map (Matrix.reindexAlgEquiv (Fv K v) (Fv K v) (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i))).toMulEquiv.toMonoidHom l with hl
  have e : l'.val.det = l.val.det := Matrix.det_reindexAlgEquiv (Fv K v) (Fv K v) _ _
  have e' : Matrix.GeneralLinearGroup.det l' = Matrix.GeneralLinearGroup.det l := Units.ext e
  refine LinearMap.ext fun y => ?_
  have h2 : (χ.loc v).π l' y = (μ (Matrix.GeneralLinearGroup.det l) : ℂ) • y := by rw [← e']; exact hπ l' y
  have h3 : (sig χ u v i).π l y = ((‖l.val.det‖ : ℝ) : ℂ) ^ u i • (χ.loc v).π l' y := by rw [← e]; rfl
  exact h3.trans ((congrArg (fun w => ((‖l.val.det‖ : ℝ) : ℂ) ^ u i • w) h2).trans (smul_smul _ _ _))
def TensorLineEquiv (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) : (⨂[ℂ] i, (sig χ u v i).Y) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr fun i => e₁).trans (PiTensorProduct.constantBaseRingEquiv _ ℂ).toLinearEquiv
end
section
variable {χ : Cusp K (Fin 1)} {u : Fin 2 → ℂ} {μ : (Fv K v)ˣ →* ℂˣ} (hπ : ∀ (g : GLv (Fin 1) v) y, (χ.loc v).π g y = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) • y)
  (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (e₂ : (tF 2 v).Y ≃ₗ[ℂ] ℂ)
def characterOfDet₂ (μ : (Fv K v)ˣ →* ℂˣ) (g : GLv (Fin 2) v) : ℂˣ := μ (Matrix.GeneralLinearGroup.det g)
theorem mD_map_mul (a b : GLv (Fin 2) v) : characterOfDet₂ μ (a * b) = characterOfDet₂ μ a * characterOfDet₂ μ b := by simp [characterOfDet₂]
theorem isOpen_setOf_mD_eq_one (hμ : IsOpen {h : (Fv K v)ˣ | μ h = 1}) : IsOpen {h : GLv (Fin 2) v | characterOfDet₂ μ h = 1} := by
  have c : Continuous (Matrix.GeneralLinearGroup.det : GLv (Fin 2) v →* (Fv K v)ˣ) := AutomorphicRepresentationsGL.det_cont
  exact hμ.preimage c
def Th (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (e₂ : (tF 2 v).Y ≃ₗ[ℂ] ℂ) (μ : (Fv K v)ˣ →* ℂˣ) :
    (GLv (Fin 2) v → ⨂[ℂ] i, (sig χ u v i).Y) →ₗ[ℂ] (GLv (Fin 2) v → (tF 2 v).Y) where
  toFun f g := e₂.symm (((characterOfDet₂ μ g)⁻¹ : ℂˣ) * TensorLineEquiv χ u e₁ (f g))
  map_add' f f' := by funext g; simp [mul_add]
  map_smul' c f := by
    funext g; simp [mul_left_comm]
    exact map_smul e₂.symm c _
def TwistByDet (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (e₂ : (tF 2 v).Y ≃ₗ[ℂ] ℂ) (μ : (Fv K v)ˣ →* ℂˣ) (ξ : GLv (Fin 2) v → (tF 2 v).Y)
    (g : GLv (Fin 2) v) : ⨂[ℂ] i, (sig χ u v i).Y := (TensorLineEquiv χ u e₁).symm ((characterOfDet₂ μ g : ℂˣ) * e₂ (ξ g))
theorem untwistByDet_twistByDet (ξ) : Th (χ := χ) (u := u) e₁ e₂ μ (TwistByDet e₁ e₂ μ ξ) = ξ := by
  funext g; simp [Th, TwistByDet]
theorem untwistByDet_rightTranslate (g : GLv (Fin 2) v) (f) : Th (χ := χ) (u := u) e₁ e₂ μ (rt g f) = ((characterOfDet₂ μ g : ℂˣ) : ℂ) • rt g (Th e₁ e₂ μ f) := by
  funext x
  simp only [Th, LinearMap.coe_mk, AddHom.coe_mk, rt, Pi.smul_apply, ← map_smul, mD_map_mul, smul_eq_mul]
  congr 1
  simp [mul_assoc, mul_comm]
theorem chr (u : Fin 2 → ℂ) {μ : (Fv K v)ˣ →* ℂˣ} {l} {p : GLv (Fin 2) v} (h : (borel 2).HasLeviComponent l p) :
    LocalHarmonicAnalysis.Sph.iwasawaSphericalFunction (fun a => (qv v : ℂ) ^ (-u a)) p * (characterOfDet₂ μ p : ℂˣ) =
      (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel 2).r → ℂ) i + (borel 2).rho i)) *
        ∏ i, (((‖(l i).val.det‖ : ℝ) : ℂ) ^ u i * (μ (Matrix.GeneralLinearGroup.det (l i)) : ℂ)) := by
  have e : (characterOfDet₂ μ p : ℂˣ) = ∏ i, (μ (Matrix.GeneralLinearGroup.det (l i)) : ℂ) := by
    have d := h.det
    have : Matrix.GeneralLinearGroup.det p = ∏ i, Matrix.GeneralLinearGroup.det (l i) := by
      apply Units.ext; rw [Units.coe_prod]; exact d
    rw [characterOfDet₂, this, map_prod μ]; exact Units.coe_prod _ _
  have key : ∀ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (u i + (borel 2).rho i) =
      ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel 2).r → ℂ) i + (borel 2).rho i) * ((‖(l i).val.det‖ : ℝ) : ℂ) ^ u i := fun i => by
    have n0 : ((‖(l i).val.det‖ : ℝ) : ℂ) ≠ 0 := by
      simpa using (l i).det_ne_zero
    rw [Complex.cpow_add _ _ n0, Pi.zero_apply, zero_add]; ring
  rw [← RankinSelbergTheory.borel_char h, e, Finset.prod_mul_distrib (s := Finset.univ) (f := fun i => ((‖(l i).val.det‖ : ℝ) : ℂ) ^ u i)]
  simp only [key]
  rw [Finset.prod_mul_distrib]
  ring
include hπ in
theorem Th_mem (hμ : IsOpen {h : (Fv K v)ˣ | μ h = 1}) {f} (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (borel 2) (sig χ u v) 0) :
    Th (χ := χ) (u := u) e₁ e₂ μ f ∈ (tF 2 v).InducedFamilySpace u := by
  obtain ⟨fs, fe⟩ := AutomorphicComparison.mem_parabolicInducedSpace.1 hf
  have ty := tF_y_one_eq_cpow_neg (v := v) 2 u
  refine (LocalHarmonicAnalysis.Sph.mem_Pi' (𝔣 := tF 2 v) (χ := fun _ => 1) (z := u) (unr_tF 2) (trivialFamily_isSatake_one 2)).2 ⟨?_, fun p hp g => ?_⟩
  · obtain ⟨J, hJ, hj⟩ := SymplecticTransfer.smooth_iff_exists_open_subgroup.1 fs
    let J' : Subgroup (GLv (Fin 2) v) := (MonoidHom.mk' (characterOfDet₂ μ) mD_map_mul).ker
    have oJ' : IsOpen (J' : Set (GLv (Fin 2) v)) := isOpen_setOf_mD_eq_one hμ
    refine SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨J ⊓ J', hJ.inter oJ', fun j h => funext fun x => ?_⟩
    have h1 : f (x * j) = f x := congrFun (hj j h.1) x
    have h2 : characterOfDet₂ μ j = 1 := h.2
    simp [rt, Th, h1, mD_map_mul, h2]
  · obtain ⟨l, hl⟩ := (borel 2).exists_hasLeviComponent (p := p) fun a b c => hp a b c
    have A := fe l p g hl
    have c0 := chr u (μ := μ) hl
    have B : TensorLineEquiv χ u e₁ (f (p * g)) = ((∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel 2).r → ℂ) i + (borel 2).rho i)) *
        ∏ i, (((‖(l i).val.det‖ : ℝ) : ℂ) ^ u i * (μ (Matrix.GeneralLinearGroup.det (l i)) : ℂ))) * TensorLineEquiv χ u e₁ (f g) := by
      rw [A, map_smul, map_scal _ _ fun i => sig_π χ u hπ i (l i), map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    have n0 : ((characterOfDet₂ μ p : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    show e₂.symm _ = _ • e₂.symm _
    rw [ty, ← map_smul, B, ← c0, mD_map_mul, smul_eq_mul]
    congr 1
    push_cast
    field_simp
include hπ in
theorem twistByDet_mem (hμ : IsOpen {h : (Fv K v)ˣ | μ h = 1}) {ξ} (hξ : ξ ∈ (tF 2 v).InducedFamilySpace u) :
    TwistByDet (χ := χ) (u := u) e₁ e₂ μ ξ ∈ AutomorphicComparison.ParabolicInducedSpace (borel 2) (sig χ u v) 0 := by
  have ty := tF_y_one_eq_cpow_neg (v := v) 2 u
  obtain ⟨a, b⟩ := (LocalHarmonicAnalysis.Sph.mem_Pi' (𝔣 := tF 2 v) (χ := fun _ => 1) (z := u) (unr_tF 2) (trivialFamily_isSatake_one 2)).1 hξ
  refine AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨?_, fun l p g hl => ?_⟩
  · obtain ⟨J, hJ, hj⟩ := SymplecticTransfer.smooth_iff_exists_open_subgroup.1 a
    let J' : Subgroup (GLv (Fin 2) v) := (MonoidHom.mk' (characterOfDet₂ μ) mD_map_mul).ker
    have oJ' : IsOpen (J' : Set (GLv (Fin 2) v)) := isOpen_setOf_mD_eq_one hμ
    refine SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨J ⊓ J', hJ.inter oJ', fun j h => funext fun x => ?_⟩
    have h1 : ξ (x * j) = ξ x := congrFun (hj j h.1) x
    have h2 : characterOfDet₂ μ j = 1 := h.2
    simp [rt, TwistByDet, h1, mD_map_mul, h2]
  · have c0 := chr u (μ := μ) hl
    apply (TensorLineEquiv χ u e₁).injective
    have e3 := b p (fun a b c => hl.1 a b c) g
    rw [ty] at e3
    rw [map_smul, map_scal _ _ fun i => sig_π χ u hπ i (l i), map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    simp only [TwistByDet, LinearEquiv.apply_symm_apply]
    rw [e3, map_smul, smul_eq_mul, mD_map_mul]
    show _ = (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel 2).r → ℂ) i + (borel 2).rho i)) * _ * _
    rw [← c0]
    push_cast; ring
end
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow rt FSmooth)
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem fac_ne {u₁ u₂ : ℂ} (hu : -1 < (u₁ - u₂).re) :
    1 - (qv v : ℂ) ^ (-u₁) / (qv v : ℂ) ^ (-u₂) / (qv v : ℂ) ≠ 0 := by
  intro e
  have e1 : (qv v : ℂ) ^ (-u₁) / (qv v : ℂ) ^ (-u₂) / (qv v : ℂ) = 1 := (sub_eq_zero.1 e).symm
  have q1 := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  have n : ‖(qv v : ℂ) ^ (-u₁) / (qv v : ℂ) ^ (-u₂) / (qv v : ℂ)‖ = ‖(1 : ℂ)‖ := by rw [e1]
  rw [norm_div, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_real,
    Real.norm_of_nonneg q0.le, norm_one, ← Real.rpow_sub q0, div_eq_iff q0.ne', one_mul] at n
  have := (Real.rpow_lt_rpow_left_iff q1).2 (show (-u₁).re - (-u₂).re < 1 by
    simp only [Complex.neg_re, Complex.sub_re] at hu ⊢; linarith)
  rw [Real.rpow_one] at this
  linarith
theorem exists_isCasselmanShalika_twist_mem_whittakerModel (χ : Cusp K (Fin 1)) (u₁ u₂ : ℂ) {μ : (Fv K v)ˣ →* ℂˣ}
    (hπ : ∀ (g : GLv (Fin 1) v) y, (χ.loc v).π g y = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) • y)
    (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (hμ : IsOpen {h : (Fv K v)ˣ | μ h = 1}) {ψ : AddChar (Fv K v) Circle}
    (hc : Continuous ψ) (hψ : SymplecticTransfer.Unram v ψ) (hu : -1 < (u₁ - u₂).re) :
    ∃ W, SymplecticTransfer.IsCasselmanShalika ψ (fun a => (qv v : ℂ) ^ (-(![u₁, u₂] a))) W ∧ (fun g => (characterOfDet₂ μ g : ℂ) * W g) ∈ Wh (Ich χ u₁ u₂ v) ψ := by
  have hne : ψ ≠ 1 := by rintro rfl; obtain ⟨x, -, h⟩ := hψ.2; exact h rfl
  obtain ⟨Λ, hΛ⟩ := WhittakerFunctionals.inJac_ps hc hne (tF 2 v) Function.injective_id
  obtain ⟨e₂⟩ := LocalHarmonicAnalysis.Sph.exists_equiv (𝔣 := tF 2 v) Function.injective_id
  obtain ⟨c, m, c0, hz⟩ := LocalHarmonicAnalysis.Sph.casselman_shalika_spherical_section hc hψ (unr_tF 2) (trivialFamily_isSatake_one 2) hΛ e₂
  set u : Fin 2 → ℂ := ![u₁, u₂] with hu'
  obtain ⟨W, ξ, mξ, hW, hWa⟩ := hz u
  have ty := tF_y_one_eq_cpow_neg (v := v) 2 u
  rw [ty] at hW
  refine ⟨W, hW, ?_⟩
  set C : ℂ := c * (∏ i, (qv v : ℂ) ^ (m i * u i)) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - (tF 2 v).y (fun _ => 1) u i / (tF 2 v).y (fun _ => 1) u j / (qv v : ℂ)) with hC
  have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  have C0 : C ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)) ?_
    · simp [Complex.cpow_eq_zero_iff, q0]
    · have : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [Fin.prod_univ_two, this, h1, Finset.prod_singleton, Finset.prod_empty, mul_one, ty]
      exact fac_ne hu
  have my := twistByDet_mem (χ := χ) (u := u) hπ e₁ e₂ hμ mξ
  let Λ' : (Ich χ u₁ u₂ v).Y →ₗ[ℂ] ℂ := C⁻¹ • ((Λ u) ∘ₗ (Th (χ := χ) (u := u) e₁ e₂ μ) ∘ₗ Submodule.subtype (AutomorphicComparison.ParabolicInducedSpace (borel 2) (sig χ u v) 0))
  refine ⟨Λ', fun ui hui y => ?_, ⟨_, my⟩, funext fun g => ?_⟩
  · have m1 : characterOfDet₂ μ ui = 1 := by
      have : Matrix.GeneralLinearGroup.det ui = 1 := Units.ext hui.det
      rw [characterOfDet₂, this, map_one]
    show C⁻¹ * Λ u (Th (χ := χ) (u := u) e₁ e₂ μ (rt ui y.1)) = _ * (C⁻¹ * Λ u (Th (χ := χ) (u := u) e₁ e₂ μ y.1))
    rw [untwistByDet_rightTranslate, m1, Units.val_one, one_smul, (hΛ.1 u).1 ui hui _ (Th_mem hπ e₁ e₂ hμ y.2)]
    ring
  · show _ = C⁻¹ * Λ u (Th (χ := χ) (u := u) e₁ e₂ μ (rt g (TwistByDet e₁ e₂ μ ξ)))
    rw [untwistByDet_rightTranslate, untwistByDet_twistByDet, map_smul, hWa g, smul_eq_mul]
    field_simp
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem E1_K {Ψ : AdelicRowVector K (Fin 2) → ℂ} {k : G K 2} (hk : ad k = 1) (hΨ : ∀ x, Ψ (act x k) = Ψ x) (ω s) (g : G K 2) :
    E1 Ψ ω s (g * k) = E1 Ψ ω s g := by
  have e : (fun x => Ψ (act x k)) = Ψ := funext hΨ
  have p : (pj (g * k)).1 = (pj g).1 * k := by rw [normOneProj_mul, Subgroup.coe_mul, pj_eq_self_of_ad_eq_one hk]
  simp only [E1, logNormDet_mul, tG_eq_zero_of_ad_eq_one hk, add_zero, p, ← mul_assoc, Ep_mul_eq_comp_act, e]
theorem eisenstein_mul_right_of_invariant {Φ : AdelicRowVector K (Fin 2) → ℂ} {k : G K 2} (hk : ad k = 1) (hΦ : ∀ x, Φ (act x k) = Φ x) (ω s) (g : G K 2) :
    EisensteinContinuation₄ Φ ω s (g * k) = EisensteinContinuation₄ Φ ω s g := by
  have hk' : ad (iT k) = 1 := by rw [absDet_adelicInvTranspose, hk, inv_one]
  have hF : ∀ y, FT Φ (act y (iT k)) = FT Φ y := fun y => by
    have := fourier_comp_act Φ k y
    rw [show (fun x => Φ (act x k)) = Φ from funext hΦ, hk] at this
    simpa using this.symm
  simp only [EisensteinContinuation₄, E1_K hk hΦ, adelicInvTranspose_mul, E1_K hk' hF, logNormDet_mul, tG_eq_zero_of_ad_eq_one hk, add_zero]
theorem additiveCharacter_property₂ : IsNondegenerateAdeleCharacter (χb K false) := ⟨by
    have c := psK (F := K)
    have : (χb K false : AdeleRingProduct K → ℂ) = fun x => χK K (-x) := funext fun x => by simp [χb]
    rw [this]; exact c.cont.comp continuous_neg,
  fun x => by simp [χb, psK.nrm],
  fun q => by simp only [χb, Bool.false_eq_true, if_false, AddChar.inv_apply]; rw [← map_neg]; exact psK.rat _,
  fun x h => psK.nd x fun y => by
    have := h (-y)
    simpa [χb] using this⟩
theorem WK_nA_mul {φ : G K 2 → ℂ} (hφ : Au φ) (b : AdeleRingProduct K) (g : G K 2) :
    PartialWhittakerCoefficient (χb K false) 1 φ (nA b * g) = χb K false b * PartialWhittakerCoefficient (χb K false) 1 φ g := by
  have hA : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Aut (res1 (SymplecticTransfer.rt g φ)) := ⟨hφ.cont.comp ((continuous_subtype_val).mul continuous_const), fun γ h => by
    show φ (rationalToAdelicGL₄ K _ γ * h.1 * g) = φ (h.1 * g)
    rw [mul_assoc]; exact hφ.inv _ _⟩
  have W := LocalHarmonicAnalysis.StrongMultiplicityOne₂.W_V additiveCharacter_property₂ hA (nV b).2 1
  rw [mul_one, superdiagonal_unipotentElement] at W
  have e1 : PartialWhittakerCoefficient (χb K false) 1 φ g = LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicPartialWhittaker (χb K false) 1 (res1 (SymplecticTransfer.rt g φ)) 1 := WK_eq_Wk_res1_rt _ _ _ _
  have e2 : PartialWhittakerCoefficient (χb K false) 1 φ (nA b * g) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicPartialWhittaker (χb K false) 1 (res1 (SymplecticTransfer.rt g φ)) (nV b).1 := by
    simp only [PartialWhittakerCoefficient, LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicPartialWhittaker]
    refine integral_congr_ae (.of_forall fun u => ?_)
    show φ (u.1.1 * (nA b * g)) * _ = φ (u.1.1 * nA b * g) * _
    rw [mul_assoc]
  rw [e1, e2, W]
theorem sc_comm (z : IdeleGroup₃ K) (x : AdeleRingProduct K) : nA x * scA z = scA z * nA x := by
  apply RankinSelbergTheory.vG_injective
  rw [map_mul, map_mul, vG_nA_eq_upperUnipotent, vG_scA_eq_diagonal]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
theorem WK_scA_mul_of_Au {φ : G K 2 → ℂ} (hφ : Au φ) (z : IdeleGroup₃ K) (c : ℂ) (h : ∀ g, φ (scA z * g) = c * φ g) (g : G K 2) :
    PartialWhittakerCoefficient (χb K false) 1 φ (scA z * g) = c * PartialWhittakerCoefficient (χb K false) 1 φ g := by
  rw [whittakerCoeff_eq_setIntegral_DA hφ, whittakerCoeff_eq_setIntegral_DA hφ, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show φ (nA x * (scA z * g)) * _ = _
  rw [← mul_assoc, sc_comm, mul_assoc, h, mul_assoc]
theorem partialWhittakerCoefficient_mul_right_of_invariant {φ : G K 2 → ℂ} {k : G K 2} (h : ∀ g, φ (g * k) = φ g) (g : G K 2) :
    PartialWhittakerCoefficient (χb K false) 1 φ (g * k) = PartialWhittakerCoefficient (χb K false) 1 φ g := by
  simp only [PartialWhittakerCoefficient, ← mul_assoc, h]
theorem WK_mul_of_nA_invariant {φ : G K 2 → ℂ} (hφ : Au φ) {m : G K 2 → ℂ} (hm : Au (fun g => m g * φ g)) (h : ∀ x g, m (nA x * g) = m g) (g : G K 2) :
    PartialWhittakerCoefficient (χb K false) 1 (fun g => m g * φ g) g = m g * PartialWhittakerCoefficient (χb K false) 1 φ g := by
  rw [whittakerCoeff_eq_setIntegral_DA hm, whittakerCoeff_eq_setIntegral_DA hφ, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [h, mul_assoc]
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow rt FSmooth UniT supA)
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
def differentDiagonal (v : Pl K) : GLv (Fin 2) v := SymplecticTransfer.tμ 2 v ![(dv v : ℤ), 0]
def cj (v : Pl K) (g : GLv (Fin 2) v) : GLv (Fin 2) v := differentDiagonal v * g * (differentDiagonal v)⁻¹
theorem superdiagonalSum_fin_two {A : Type} [CommRing A] (m : Matrix (Fin 2) (Fin 2) A) : supA m = m 0 1 := by
  simp only [supA, Fin.sum_univ_two]
  have a : ¬ ((0 : Fin 2) ⋖ 0) := fun h => lt_irrefl _ h.lt
  have b : (0 : Fin 2) ⋖ 1 := by
    refine ⟨by decide, fun c h1 h2 => ?_⟩
    fin_cases c <;> simp_all
  have c : ¬ ((1 : Fin 2) ⋖ 0) := fun h => absurd h.lt (by decide)
  have d : ¬ ((1 : Fin 2) ⋖ 1) := fun h => lt_irrefl _ h.lt
  simp [b, c]
theorem localConjugation_mul (a b : GLv (Fin 2) v) : cj v (a * b) = cj v a * cj v b := by simp [cj, mul_assoc]
theorem localConjugation_unitriangular {u : GLv (Fin 2) v} (h : UniT u) : UniT (cj v u) := h.conj_diagonalGL _
theorem cj_entry_zero_one (u : GLv (Fin 2) v) : (cj v u).val 0 1 = (unif v ^ (dv v : ℤ)).val * u.val 0 1 := by
  have e : (differentDiagonal v).val = diagonal fun i => (![unif v ^ (dv v : ℤ), 1] i : (Fv K v)ˣ).val := by
    show diagonal _ = _
    congr 1; funext i; fin_cases i <;> simp
  have e' : ((differentDiagonal v)⁻¹).val = diagonal fun i => ((![unif v ^ (dv v : ℤ), 1] i : (Fv K v)ˣ)⁻¹).val := by
    show diagonal _ = _
    congr 1; funext i; fin_cases i <;> simp
  rw [cj, Units.val_mul, Units.val_mul, e, e', mul_diagonal, diagonal_mul]
  simp
theorem mD_cj_eq (μ : (Fv K v)ˣ →* ℂˣ) (g : GLv (Fin 2) v) : characterOfDet₂ μ (cj v g) = characterOfDet₂ μ g := by
  simp only [characterOfDet₂, cj, map_mul, map_inv]
  rw [mul_comm (μ _), mul_inv_cancel_right]
theorem normalisedLocalCharacter_inv_different_mul (x : Fv K v) : (ps0 v)⁻¹ ((unif v ^ (dv v : ℤ)).val * x) = (psi v)⁻¹ x := by
  rw [AddChar.inv_apply, AddChar.inv_apply, normalisedLocalCharacter_apply, mul_neg, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  simp
theorem conj_mem_whittakerModel {ρ : Rp (GLv (Fin 2) v)} {ψ ψ' : AddChar (Fv K v) Circle} (a : GLv (Fin 2) v)
    (h : ∀ u, UniT u → UniT (a * u * a⁻¹) ∧ ψ' (supA (a * u * a⁻¹).val) = ψ (supA u.val)) {W} (hW : W ∈ Wh ρ ψ') :
    (fun g => W (a * g * a⁻¹)) ∈ Wh ρ ψ := by
  obtain ⟨Λ, hΛ, y, rfl⟩ := hW
  refine ⟨Λ ∘ₗ ρ.π a, fun u hu x => ?_, ρ.π a⁻¹ y, funext fun g => ?_⟩
  · simp only [LinearMap.comp_apply]
    have e : ρ.π a (ρ.π u x) = ρ.π (a * u * a⁻¹) (ρ.π a x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; simp
    rw [e, hΛ _ (h u hu).1, (h u hu).2]
  · simp only [LinearMap.comp_apply]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc]
def TwistedWhittaker (μ : (Fv K v)ˣ →* ℂˣ) (W : GLv (Fin 2) v → ℂ) (g : GLv (Fin 2) v) : ℂ := (characterOfDet₂ μ g : ℂ) * W (cj v g)
theorem Wp_mem {ρ : Rp (GLv (Fin 2) v)} {μ : (Fv K v)ˣ →* ℂˣ} {W} (h : (fun g => (characterOfDet₂ μ g : ℂ) * W g) ∈ Wh ρ (ps0 v)⁻¹) :
    TwistedWhittaker μ W ∈ Wh ρ (psi v)⁻¹ := by
  have := conj_mem_whittakerModel (ψ := (psi v)⁻¹) (differentDiagonal v) (fun u hu => ⟨localConjugation_unitriangular hu, by
    rw [superdiagonalSum_fin_two, superdiagonalSum_fin_two]
    exact (congrArg _ (cj_entry_zero_one u)).trans (normalisedLocalCharacter_inv_different_mul _)⟩) h
  convert this using 2 with g
  show _ = (characterOfDet₂ μ (cj v g) : ℂ) * _
  rw [mD_cj_eq]; rfl
theorem Wp_one {μ : (Fv K v)ˣ →* ℂˣ} {W} {ψ} {Y : Fin 2 → ℂ} (h : SymplecticTransfer.IsCasselmanShalika ψ Y W) : TwistedWhittaker μ W 1 = 1 := by
  have : cj v 1 = 1 := by simp [cj]
  rw [TwistedWhittaker, this, RankinSelbergTheory.cs_one h]
  simp [characterOfDet₂]
theorem Wp_cont {μ : (Fv K v)ˣ →* ℂˣ} (hμ : Continuous μ) {W} {ψ} {Y : Fin 2 → ℂ} (h : SymplecticTransfer.IsCasselmanShalika ψ Y W) : Continuous (TwistedWhittaker μ W) := by
  have c : Continuous fun g : GLv (Fin 2) v => ((characterOfDet₂ μ g : ℂˣ) : ℂ) :=
    Units.continuous_val.comp (hμ.comp AutomorphicRepresentationsGL.det_cont)
  exact c.mul ((RankinSelbergTheory.cs_cont h).comp ((continuous_const.mul continuous_id).mul continuous_const))
theorem Wp_N {μ : (Fv K v)ˣ →* ℂˣ} {W} {Y : Fin 2 → ℂ} (h : SymplecticTransfer.IsCasselmanShalika (ps0 v)⁻¹ Y W) {u} (hu : UniT u) (g) :
    TwistedWhittaker μ W (u * g) = ((psi v)⁻¹ (supA u.val) : ℂ) * TwistedWhittaker μ W g := by
  have m1 : characterOfDet₂ μ u = 1 := by
    have : Matrix.GeneralLinearGroup.det u = 1 := Units.ext hu.det
    rw [characterOfDet₂, this, map_one]
  rw [TwistedWhittaker, TwistedWhittaker, mD_map_mul, m1, one_mul, localConjugation_mul, RankinSelbergTheory.cs_N h (localConjugation_unitriangular hu), superdiagonalSum_fin_two, cj_entry_zero_one, normalisedLocalCharacter_inv_different_mul, superdiagonalSum_fin_two]
  ring
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow IntegralGLSubgroup mem_integralGLSubgroup)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K]
theorem unit_nrm {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin 2) 𝕜} (h : k ∈ UnitaryMaximalCompact 𝕜 (Fin 2)) (x : Fin 2 → 𝕜) :
    ‖(x ᵥ* k.val) 0‖ ^ 2 + ‖(x ᵥ* k.val) 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  have h1 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 h)
  have e : (x ᵥ* k.val) ⬝ᵥ star (x ᵥ* k.val) = x ⬝ᵥ star x := by
    rw [star_vecMul, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, RCLike.mul_conj] at e
  exact_mod_cast e
theorem det_nrm {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin 2) 𝕜} (h : k ∈ UnitaryMaximalCompact 𝕜 (Fin 2)) : ‖k.val.det‖ = 1 := by
  have := congrArg Matrix.det (mem_unitaryMaximalCompact.1 h)
  rw [det_mul, det_conjTranspose, det_one, RCLike.star_def, RCLike.conj_mul] at this
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
theorem act_R (x : AdelicRowVector K (Fin 2)) (g : G K 2) (w) (i) : (act x g i).1.1 w = ((fun j => (x j).1.1 w) ᵥ* (g.1.1 w).val) i := by
  simp only [act, vecMul, dotProduct, Fin.sum_univ_two]; rfl
theorem act_C (x : AdelicRowVector K (Fin 2)) (g : G K 2) (w) (i) : (act x g i).1.2 w = ((fun j => (x j).1.2 w) ᵥ* (g.1.2 w).val) i := by
  simp only [act, vecMul, dotProduct, Fin.sum_univ_two]; rfl
theorem act_F (x : AdelicRowVector K (Fin 2)) (g : G K 2) (i) : (act x g i).2 = ((fun j => (x j).2) ᵥ* g.2.val) i := by
  simp only [act, vecMul, dotProduct, Fin.sum_univ_two]; rfl
theorem qF_add_qF_act_maximalCompact {k : ArchimedeanGL₃ K 2} (h1 : ∀ w, k.1 w ∈ UnitaryMaximalCompact ℝ (Fin 2)) (h2 : ∀ w, k.2 w ∈ UnitaryMaximalCompact ℂ (Fin 2)) (x : AdelicRowVector K (Fin 2)) (f : GF K 2) :
    qF (act x (k, f) 0).1 + qF (act x (k, f) 1).1 = qF (x 0).1 + qF (x 1).1 := by
  have r : ∀ w, ((act x (k, f) 0).1.1 w) ^ 2 + ((act x (k, f) 1).1.1 w) ^ 2 = ((x 0).1.1 w) ^ 2 + ((x 1).1.1 w) ^ 2 := fun w => by
    have := unit_nrm (h1 w) fun i => (x i).1.1 w
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [act_R, act_R]; exact this
  have c : ∀ w, ‖(act x (k, f) 0).1.2 w‖ ^ 2 + ‖(act x (k, f) 1).1.2 w‖ ^ 2 = ‖(x 0).1.2 w‖ ^ 2 + ‖(x 1).1.2 w‖ ^ 2 := fun w => by
    have := unit_nrm (h2 w) fun i => (x i).1.2 w
    rw [act_C, act_C]; exact this
  simp only [qF]
  have a1 := Finset.sum_congr rfl fun w (_ : w ∈ Finset.univ) => r w
  have a2 := Finset.sum_congr rfl fun w (_ : w ∈ Finset.univ) => c w
  simp only [Finset.sum_add_distrib] at a1 a2
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith
theorem archimedeanGaussian_mul_eq_exp (a b : ArchimedeanCompletionProduct K) : gR a * gR b = Real.exp (-(Real.pi * (qF a + qF b))) := by
  rw [gR, gR, ← Real.exp_add]; congr 1; ring
def AA : GF K 2 := diagUnitOne₂ (δ : (FiniteAdeles₄ K)ˣ)
def S2 (x : Fin 2 → FiniteAdeles₄ K) : Prop := ∀ i, x i ∈ IntegralFiniteAdeles₃ K
theorem S2_vec {κ : GF K 2} (h : κ ∈ Kf K (Fin 2)) {x} (hx : S2 x) : S2 (x ᵥ* κ.val) := fun i v => by
  have hk := (mem_integralGLSubgroup.1 (mem_Kf.1 h v)).1
  have e : ∀ j, ‖ev v (κ.val j i)‖ ≤ 1 := fun j => hk j i
  simp only [vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul]
  exact SymplecticTransfer.norm_add_le_of_le_local ((norm_mul_le _ _).trans (mul_le_one₀ (hx 0 v) (norm_nonneg _) (e 0)))
    ((norm_mul_le _ _).trans (mul_le_one₀ (hx 1 v) (norm_nonneg _) (e 1)))
theorem oD_mul_oD_one_eq_ite (x : Fin 2 → FiniteAdeles₄ K) : scaledIntegralIndicator δ (x 0) * scaledIntegralIndicator 1 (x 1) = if S2 (x ᵥ* (AA (K := K))⁻¹.val) then 1 else 0 := by
  have e0 : (x ᵥ* (AA (K := K))⁻¹.val) 0 = (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * x 0 := by
    simp [AA, diagUnitOne₂, vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  have e1 : (x ᵥ* (AA (K := K))⁻¹.val) 1 = x 1 := by
    simp [AA, diagUnitOne₂, vecMul, dotProduct, Fin.sum_univ_two]
  have : S2 (x ᵥ* (AA (K := K))⁻¹.val) ↔ (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * x 0 ∈ IntegralFiniteAdeles₃ K ∧ x 1 ∈ IntegralFiniteAdeles₃ K := by
    rw [S2, Fin.forall_fin_two, e0, e1]
  simp only [this, scaledIntegralIndicator]
  by_cases a : (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * x 0 ∈ IntegralFiniteAdeles₃ K <;> by_cases b : x 1 ∈ IntegralFiniteAdeles₃ K <;> simp [a, b]
def kt (κ : GF K 2) : GF K 2 := AA⁻¹ * κ * AA
theorem oD_mul_oD_one_vecMul_kt {κ : GF K 2} (h : κ ∈ Kf K (Fin 2)) (x : Fin 2 → FiniteAdeles₄ K) :
    scaledIntegralIndicator δ ((x ᵥ* (kt κ).val) 0) * scaledIntegralIndicator 1 ((x ᵥ* (kt κ).val) 1) = scaledIntegralIndicator δ (x 0) * scaledIntegralIndicator 1 (x 1) := by
  rw [oD_mul_oD_one_eq_ite, oD_mul_oD_one_eq_ite]
  have e : (x ᵥ* (kt κ).val) ᵥ* (AA (K := K))⁻¹.val = (x ᵥ* (AA (K := K))⁻¹.val) ᵥ* κ.val := by
    rw [vecMul_vecMul, vecMul_vecMul, kt, ← Units.val_mul, ← Units.val_mul]
    simp [mul_assoc]
  have : S2 ((x ᵥ* (kt κ).val) ᵥ* (AA (K := K))⁻¹.val) ↔ S2 (x ᵥ* (AA (K := K))⁻¹.val) := by
    rw [e]
    refine ⟨fun a => ?_, S2_vec h⟩
    have := S2_vec (inv_mem h) a
    rwa [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] at this
  simp only [this]
theorem Φ_K {k : ArchimedeanGL₃ K 2} (h1 : ∀ w, k.1 w ∈ UnitaryMaximalCompact ℝ (Fin 2)) (h2 : ∀ w, k.2 w ∈ UnitaryMaximalCompact ℂ (Fin 2)) {κ : GF K 2} (h : κ ∈ Kf K (Fin 2))
    (x : AdelicRowVector K (Fin 2)) : PΦ (φD δ) (φD 1) (act x (k, kt κ)) = PΦ (φD δ) (φD 1) x := by
  have q := qF_add_qF_act_maximalCompact h1 h2 x (kt κ)
  have f := oD_mul_oD_one_vecMul_kt h fun i => (x i).2
  have a0 : (act x (k, kt κ) 0).2 = ((fun i => (x i).2) ᵥ* (kt κ).val) 0 := act_F _ _ _
  have a1 : (act x (k, kt κ) 1).2 = ((fun i => (x i).2) ᵥ* (kt κ).val) 1 := act_F _ _ _
  simp only [PΦ, φD]
  rw [a0, a1]
  have g := congrArg (fun r : ℝ => (r : ℂ)) ((archimedeanGaussian_mul_eq_exp (act x (k, kt κ) 0).1 (act x (k, kt κ) 1).1).trans
    (by rw [q, ← archimedeanGaussian_mul_eq_exp]))
  simp only [Complex.ofReal_mul] at g
  calc _ = ((gR (act x (k, kt κ) 0).1 : ℂ) * gR (act x (k, kt κ) 1).1) * (scaledIntegralIndicator δ (((fun i => (x i).2) ᵥ* (kt κ).val) 0) * scaledIntegralIndicator 1 (((fun i => (x i).2) ᵥ* (kt κ).val) 1)) := by ring
    _ = _ := by rw [g, f]; ring
theorem ad_K {k : ArchimedeanGL₃ K 2} (h1 : ∀ w, k.1 w ∈ UnitaryMaximalCompact ℝ (Fin 2)) (h2 : ∀ w, k.2 w ∈ UnitaryMaximalCompact ℂ (Fin 2)) {κ : GF K 2} (h : κ ∈ Kf K (Fin 2)) :
    ad ((k, kt κ) : G K 2) = 1 := by
  have d : (kt κ).val.det = κ.val.det := by
    have e : ((AA (K := K))⁻¹).val.det * (AA (K := K)).val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    simp only [kt, Units.val_mul, det_mul]
    linear_combination κ.val.det * e
  have f : ∀ v, ‖ev v (Matrix.GeneralLinearGroup.det (kt κ)).val‖ = 1 := fun v => by
    have : ev v (Matrix.GeneralLinearGroup.det (kt κ)).val = (cp v κ).val.det := by
      show ev v (kt κ).val.det = _
      rw [d]; exact RingHom.map_det _ _
    rw [this]; exact SymplecticTransfer.norm_det_integralGLSubgroup (mem_Kf.1 h v)
  rw [ad, abI]
  have e1 : ∏ w, |(((adelicDet ((k, kt κ) : G K 2)).1.1 w : ℝˣ) : ℝ)| = 1 := Finset.prod_eq_one fun w _ => by
    have := det_nrm (h1 w)
    show |(k.1 w).val.det| = 1
    simpa using this
  have e2 : ∏ w, ‖(((adelicDet ((k, kt κ) : G K 2)).1.2 w : ℂˣ) : ℂ)‖ ^ 2 = 1 := Finset.prod_eq_one fun w _ => by
    have := det_nrm (h2 w)
    show ‖(k.2 w).val.det‖ ^ 2 = 1
    rw [this, one_pow]
  rw [e1, e2, one_mul, one_mul]
  exact finprod_eq_one_of_forall_eq_one f
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.EisensteinWhittakerGL2
open AdelicSymplecticBasics (Fv Pl)
open SymplecticTransfer (qv unif residueCard_pos₃ norm_unif_zpow)
variable {K : Type} [Field K] [NumberField K]
def τ (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) (i : Fin 2) : (FiniteAdeles₄ K)ˣ := gU b.support fun v => unif v ^ (b v i)
theorem ev_τ (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) (i : Fin 2) (v : Pl K) : ev v (τ b i).val = (unif v ^ (b v i)).val := by
  rw [τ, eval_ideleOfFinset]
  by_cases h : v ∈ b.support
  · rw [if_pos h]
  · rw [if_neg h, Finsupp.notMem_support_iff.1 h]; simp
theorem kv_tau_eq (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) (i : Fin 2) (v : Pl K) : kv v (τ b i) = b v i :=
  ideleValuation_eq_of_norm_eq (by rw [ev_τ, norm_unif_zpow])
theorem ev_δ (v : Pl K) : ev v (δ : (FiniteAdeles₄ K)ˣ).val = (unif v ^ (dv v : ℤ)).val := by
  rw [δ, eval_ideleOfFinset]
  by_cases h : v ∈ DifferentPlaces
  · rw [if_pos h]
  · rw [if_neg h, not_not.1 (mt mem_differentPlaces_iff.2 h)]; simp
theorem torusElement_eq_scalar_mul_diagonal (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) :
    RankinSelbergTheory.Eu.tA b = Matrix.GeneralLinearGroup.scalar (Fin 2) (τ b 1) * diagUnitOne₂ (τ b 0 * (τ b 1)⁻¹) := gl_ext fun v => by
  rw [RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
  have e1 : (unif v).val ^ b v 1 * ((unif v).val ^ b v 1)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero _))
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, GeneralLinearGroup.scalar, diagUnitOne₂, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.map, ev_τ, mul_left_comm, e1]
theorem cp_AA_eq (v : Pl K) : cp v (AA (K := K)) = differentDiagonal v := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [differentDiagonal, SymplecticTransfer.tμ, SymplecticTransfer.dg, AA, diagUnitOne₂, GeneralLinearGroup.map, ev_δ]
theorem AA_mul_tA_comm (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) : AA * RankinSelbergTheory.Eu.tA b = RankinSelbergTheory.Eu.tA b * AA := gl_ext fun v => by
  rw [map_mul, map_mul, cp_AA_eq, RankinSelbergTheory.Eu.cp_tA_eq_torus_element, differentDiagonal, ← SymplecticTransfer.tμ_add, ← SymplecticTransfer.tμ_add, add_comm]
theorem ev_det (g : GF K 2) (v : Pl K) :
    evU v (Matrix.GeneralLinearGroup.det g) = Matrix.GeneralLinearGroup.det (cp v g) :=
  Units.ext ((ev v).map_det g.val)
end RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
end
end
section
open NumberField Matrix Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇)
variable {K : Type} [Field K] [NumberField K]
theorem cpow_prod' {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 < f i) (z : ℂ) :
    ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z = ∏ i ∈ S, (f i : ℂ) ^ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a (by simp)).le (Finset.prod_nonneg fun i hi => (hf i (by simp [hi])).le),
      ih fun i hi => hf i (by simp [hi])]
theorem prod_half {ι : Type} [Fintype ι] (f : ι → ℂ) : ∏ w, (1 / 2 * f w) = (1 / 2) ^ Fintype.card ι * ∏ w, f w := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
section arch
variable {u₁ u₂ s c : ℂ} (hs : s = (1 + u₁ - u₂) / 2) (hc : c = (u₁ + u₂) / 2)
include hs hc
theorem scaledBesselK_power_identity_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b : ℝ) : ℂ) ^ c * (((a / b : ℝ) : ℂ) ^ s * (1 / 2 * ((a / b : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (a / b / 2))) =
      1 / 2 * (((a / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((a * b : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (a / b / 2)) := by
  have p : ((a / b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos ha hb).ne'
  have e1 : s - 1 / 2 = (u₁ - u₂) / 2 := by rw [hs]; ring
  have e2 : ((a / b : ℝ) : ℂ) ^ s * ((a / b : ℝ) : ℂ) ^ (-(s - 1 / 2)) = ((a / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ p]; congr 1; ring
  rw [e1] at *
  rw [← hc]
  linear_combination (1 / 2 * ((a * b : ℝ) : ℂ) ^ c * ScaledBesselK ((u₁ - u₂) / 2) (a / b / 2)) * e2
theorem scaledBesselK_power_identity_complex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((a * b) ^ 2 : ℝ) : ℂ) ^ c * ((((a / b) ^ 2 : ℝ) : ℂ) ^ s * (1 / 2 * ((a / b : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) (a / b))) =
      1 / 2 * (((a / b : ℝ) : ℂ) * ((a * b : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (a / b)) := by
  have p : ((a / b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos ha hb).ne'
  have p' : 0 < a / b := div_pos ha hb
  have pp : 0 < a * b := mul_pos ha hb
  have e1 : 2 * s - 1 = u₁ - u₂ := by rw [hs]; ring
  have sq1 : ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := fun {r} hr z => by
    have e : r ^ 2 = Real.exp (2 * Real.log r) := by rw [two_mul, Real.exp_add, Real.exp_log hr, sq]
    have e' : (r : ℂ) = ((Real.exp (Real.log r) : ℝ) : ℂ) := by rw [Real.exp_log hr]
    rw [e, exp_cpow]
    conv_rhs => rw [e']
    rw [exp_cpow]; push_cast; ring_nf
  rw [sq1 pp, sq1 p', e1]
  have e2 : ((a / b : ℝ) : ℂ) ^ (2 * s) * ((a / b : ℝ) : ℂ) ^ (-(u₁ - u₂)) = ((a / b : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ p, show 2 * s + -(u₁ - u₂) = 1 by rw [← e1]; ring, Complex.cpow_one]
  have e3 : 2 * c = u₁ + u₂ := by rw [hc]; ring
  rw [e3]
  linear_combination (1 / 2 * ((a * b : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (a / b)) * e2
theorem arch_all (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ) (hx : ∀ v i, 0 < x v i) (hy : ∀ v i, 0 < y v i) :
    ((((∏ w, x w 0 * x w 1) * ∏ w, (y w 0 * y w 1) ^ 2 : ℝ)) : ℂ) ^ c * ((((∏ w, x w 0 / x w 1) * ∏ w, (y w 0 / y w 1) ^ 2 : ℝ)) : ℂ) ^ s *
      ((∏ w, (1 / 2 * ((x w 0 / x w 1 : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (x w 0 / x w 1 / 2))) *
        ∏ w, (1 / 2 * ((y w 0 / y w 1 : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) (y w 0 / y w 1))) =
    (1 / 2) ^ Fintype.card (RP K) * (1 / 2) ^ Fintype.card (CP K) *
      ((∏ w, (((x w 0 / x w 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x w 0 * x w 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (x w 0 / x w 1 / 2))) *
        ∏ w, (((y w 0 / y w 1 : ℝ) : ℂ) * ((y w 0 * y w 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y w 0 / y w 1))) := by
  have p1 : ∀ w : RP K, 0 < x w 0 * x w 1 := fun w => mul_pos (hx w 0) (hx w 1)
  have p2 : ∀ w : RP K, 0 < x w 0 / x w 1 := fun w => div_pos (hx w 0) (hx w 1)
  have p3 : ∀ w : CP K, 0 < (y w 0 * y w 1) ^ 2 := fun w => pow_pos (mul_pos (hy w 0) (hy w 1)) 2
  have p4 : ∀ w : CP K, 0 < (y w 0 / y w 1) ^ 2 := fun w => pow_pos (div_pos (hy w 0) (hy w 1)) 2
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Finset.prod_nonneg fun w _ => (p1 w).le)
    (Finset.prod_nonneg fun w _ => (p3 w).le), Complex.mul_cpow_ofReal_nonneg (Finset.prod_nonneg fun w _ => (p2 w).le)
    (Finset.prod_nonneg fun w _ => (p4 w).le), cpow_prod' _ _ (fun w _ => p1 w), cpow_prod' _ _ (fun w _ => p2 w),
    cpow_prod' _ _ (fun w _ => p3 w), cpow_prod' _ _ (fun w _ => p4 w)]
  calc _ = (∏ w : RP K, (((x w 0 * x w 1 : ℝ) : ℂ) ^ c * (((x w 0 / x w 1 : ℝ) : ℂ) ^ s * (1 / 2 * ((x w 0 / x w 1 : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (x w 0 / x w 1 / 2))))) *
        ∏ w : CP K, ((((y w 0 * y w 1) ^ 2 : ℝ) : ℂ) ^ c * ((((y w 0 / y w 1) ^ 2 : ℝ) : ℂ) ^ s * (1 / 2 * ((y w 0 / y w 1 : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) (y w 0 / y w 1)))) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ = (∏ w : RP K, (1 / 2 * (((x w 0 / x w 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x w 0 * x w 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (x w 0 / x w 1 / 2)))) *
        ∏ w : CP K, (1 / 2 * (((y w 0 / y w 1 : ℝ) : ℂ) * ((y w 0 * y w 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y w 0 / y w 1))) := by
        rw [Finset.prod_congr rfl fun w _ => scaledBesselK_power_identity_real hs hc (hx w 0) (hx w 1), Finset.prod_congr rfl fun w _ => scaledBesselK_power_identity_complex hs hc (hy w 0) (hy w 1)]
    _ = _ := by
        rw [prod_half, prod_half]
        ring
end arch
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.EisensteinWhittakerGL2
open AdelicSymplecticBasics (Fv Pl)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄)
variable {K : Type} [Field K] [NumberField K]
def ShintaniLocalFactor (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) (u₁ u₂ : ℂ) (v : Pl K) : ℂ :=
  if Antitone (b v) then (SymplecticTransfer.δnh v (b v) : ℂ) * SymplecticTransfer.schur (b v) (fun a => (qv v : ℂ) ^ (-(![u₁, u₂] a))) else 0
theorem fin_id (b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2) (u₁ u₂ s c : ℂ) (hs : s = (1 + u₁ - u₂) / 2) (hc : c = (u₁ + u₂) / 2) :
    (Function.mulSupport (ShintaniLocalFactor b u₁ u₂)).Finite ∧
    ((abF (τ b 0) * abF (τ b 1) : ℝ) : ℂ) ^ c * ((abF (τ b 0 * (τ b 1)⁻¹) : ℝ) : ℂ) ^ s *
      (∏ v ∈ NonUnitPlaces (τ b 0 * (τ b 1)⁻¹), ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v (τ b 0 * (τ b 1)⁻¹)) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k) =
    (∏ v ∈ (DifferentPlaces : Finset (Pl K)), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ)) * ∏ᶠ v, ShintaniLocalFactor b u₁ u₂ v := by
  set y := τ b 0 * (τ b 1)⁻¹ with hy
  have ky : ∀ v, kv v y = b v 0 - b v 1 := fun v => by rw [hy, ideleValuation_mul, ideleValuation_inv, kv_tau_eq, kv_tau_eq]; ring
  set T : Finset (Pl K) := NonUnitPlaces y ∪ b.support with hTd
  have hT : ∀ v, v ∉ T → v ∉ NonUnitPlaces y := fun v hv m => hv (Finset.mem_union_left _ m)
  have hb : ∀ v, v ∉ T → b v = 0 := fun v hv => Finsupp.notMem_support_iff.1 fun m => hv (Finset.mem_union_right _ m)
  have l1 : ∀ v, v ∉ T → ShintaniLocalFactor b u₁ u₂ v = 1 := fun v hv => by
    have a0 : Antitone (0 : Fin 2 → ℤ) := fun _ _ _ => le_rfl
    rw [ShintaniLocalFactor, hb v hv, if_pos a0, SymplecticTransfer.LC.schur_zero]
    simp [SymplecticTransfer.δnh]
  have sup : Function.mulSupport (ShintaniLocalFactor b u₁ u₂) ⊆ T := fun v hv => by
    by_contra m
    exact hv (l1 v m)
  refine ⟨T.finite_toSet.subset sup, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ sup]
  have a0 : ∀ i, abF (τ b i) = ∏ v ∈ T, qv v ^ (-(b v i)) := fun i => by
    rw [finiteIdeleNorm_eq_prod_finset (T := T) fun v hv => by rw [kv_tau_eq, hb v hv]; rfl]
    exact Finset.prod_congr rfl fun v _ => by rw [kv_tau_eq]
  have a01 : abF (τ b 0) * abF (τ b 1) = ∏ v ∈ T, qv v ^ (-(b v 0 + b v 1)) := by
    rw [a0, a0, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring
  have a2 : abF y = ∏ v ∈ T, qv v ^ (-(b v 0 - b v 1)) := by
    rw [finiteIdeleNorm_eq_prod_finset (T := T) fun v hv => (exponents_eq_zero_of_notMem_nonUnitPlaces (hT v hv)).2]
    exact Finset.prod_congr rfl fun v _ => by rw [ky]
  have e3 : (∏ v ∈ NonUnitPlaces y, ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v y) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k) =
      ∏ v ∈ T, ∑ k ∈ Finset.Icc ((dv v : ℤ) - (b v 0 - b v 1)) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k := by
    rw [Finset.prod_subset (Finset.subset_union_left : NonUnitPlaces y ⊆ T) fun v _ hv => by
      obtain ⟨a, a'⟩ := exponents_eq_zero_of_notMem_nonUnitPlaces hv
      simp [a, a']]
    exact Finset.prod_congr rfl fun v _ => by rw [ky]
  have e4 : (∏ v ∈ (DifferentPlaces : Finset (Pl K)), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ)) = ∏ v ∈ T, ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ) :=
    Finset.prod_subset (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)) fun v _ hv => by
      rw [not_not.1 (mt mem_differentPlaces_iff.2 hv)]; simp
  rw [a01, a2, cpow_prod _ _ (fun v => zpow_pos (residueCard_pos₃ v) _), cpow_prod _ _ (fun v => zpow_pos (residueCard_pos₃ v) _), e3, e4,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => loc_id v (b v) (dv v) u₁ u₂ s c hs hc
end RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow IntegralGLSubgroup mem_integralGLSubgroup UniT supA)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar IsArchimedeanUnitriangular genericUnipotentCharacter trI)
variable {K : Type} [Field K] [NumberField K]
theorem eq_unipotentMatrix_of_unitriangular {A : Type} [CommRing A] {m : GL (Fin 2) A} (h : UniT m) : m = nM (m.val 0 1) := by
  apply Units.ext; refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h 0 0 le_rfl
  · rfl
  · exact h 1 0 (by simp)
  · exact h 1 1 le_rfl
def bN (u : ArchimedeanGL₃ K 2) (f : GF K 2) : AdeleRingProduct K := ((fun w => (u.1 w).val 0 1, fun w => (u.2 w).val 0 1), f.val 0 1)
theorem N_eq {u : ArchimedeanGL₃ K 2} (hu : IsArchimedeanUnitriangular u) {f : GF K 2} (hf : UniT f) : ((u, f) : G K 2) = nA (bN u f) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · exact (eq_unipotentMatrix_of_unitriangular (hu.1 w)).trans (map_unipotentMatrix (eR w) (bN u f)).symm
  · exact (eq_unipotentMatrix_of_unitriangular (hu.2 w)).trans (map_unipotentMatrix (eC w) (bN u f)).symm
  · exact (eq_unipotentMatrix_of_unitriangular hf).trans (map_unipotentMatrix (RingHom.snd _ _) (bN u f)).symm
theorem χb_N (u : ArchimedeanGL₃ K 2) (f : GF K 2) : χb K false (bN u f) = RankinSelbergTheory.cb false u * (finiteAdeleAddChar (-(f.val 0 1)) : ℂ) := by
  have e : trI (-(bN u f)).1 = -(∑ w, supA (u.1 w).val + ∑ w, 2 * (supA (u.2 w).val).re) := by
    simp only [trI, bN, superdiagonalSum_fin_two, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Complex.neg_re, Finset.sum_neg_distrib, mul_neg]
    ring
  show χK K (-(bN u f)) = _
  show ((Circle.exp (2 * Real.pi * trI (-(bN u f)).1) * finiteAdeleAddChar (-(bN u f)).2 : Circle) : ℂ) = _
  rw [e, Circle.coe_mul, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl
structure AdelicIwasawaDecomposition₄ (g : G K 2) where
  u : ArchimedeanGL₃ K 2
  t : ArchimedeanGL₃ K 2
  k : ArchimedeanGL₃ K 2
  x : RP K → Fin 2 → ℝ
  y : CP K → Fin 2 → ℝ
  X : GF K 2
  b : RankinSelbergTheory.Eu.IwasawaCellIndex K 2
  κ : GF K 2
  hu : IsArchimedeanUnitriangular u
  hx : ∀ v i, 0 < x v i
  hy : ∀ v i, 0 < y v i
  ht1 : ∀ v, (t.1 v).val = diagonal (x v)
  ht2 : ∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)
  hk1 : ∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)
  hk2 : ∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)
  e1 : g.1 = u * t * k
  hX : UniT X
  hκ : κ ∈ Kf K (Fin 2)
  e2 : AA * g.2 * AA⁻¹ = X * RankinSelbergTheory.Eu.tA b * κ
theorem nonempty_adelicIwasawaDecomposition (g : G K 2) : Nonempty (AdelicIwasawaDecomposition₄ g) := by
  obtain ⟨u, t, k, x, y, a1, a2, a3, a4, a5, a6, a7, a8⟩ := RankinSelbergTheory.GlobalIntegralRelations.iwasawa_archimedean_glTwo g.1
  obtain ⟨b, X, hX, κ, hκ, e⟩ := RankinSelbergTheory.Eu.cov (AA * g.2 * AA⁻¹)
  exact ⟨⟨u, t, k, x, y, X, b, κ, a1, a2, a3, a4, a5, a6, a7, a8, hX, hκ, e⟩⟩
section
variable {g : G K 2} (D : AdelicIwasawaDecomposition₄ g)
def AdelicIwasawaDecomposition₄.yv : IdeleGroup₃ K := ((fun w => Units.mk0 (D.x w 0 / D.x w 1) (div_pos (D.hx w 0) (D.hx w 1)).ne',
  fun w => Units.mk0 ((D.y w 0 / D.y w 1 : ℝ) : ℂ) (by exact_mod_cast (div_pos (D.hy w 0) (D.hy w 1)).ne')), τ D.b 0 * (τ D.b 1)⁻¹)
def AdelicIwasawaDecomposition₄.zv : IdeleGroup₃ K := ((fun w => Units.mk0 (D.x w 1) (D.hx w 1).ne', fun w => Units.mk0 ((D.y w 1 : ℝ) : ℂ) (by exact_mod_cast (D.hy w 1).ne')), τ D.b 1)
def AdelicIwasawaDecomposition₄.FiniteUnipotentPart : GF K 2 := AA⁻¹ * D.X * AA
theorem AdelicIwasawaDecomposition₄.Xa_eq : D.FiniteUnipotentPart = nM ((δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * D.X.val 0 1) := by
  have e := eq_unipotentMatrix_of_unitriangular D.hX
  rw [AdelicIwasawaDecomposition₄.FiniteUnipotentPart]
  nth_rw 1 [e]
  apply Units.ext; refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [AA, diagUnitOne₂, nM, Matrix.mul_apply, Fin.sum_univ_two]
theorem AdelicIwasawaDecomposition₄.Xa_uni : UniT D.FiniteUnipotentPart := by rw [D.Xa_eq]; exact uniT_nM _
theorem dg_snd₂ (y : IdeleGroup₃ K) : (dg y).2 = diagUnitOne₂ y.2 := by
  apply Units.ext; refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl
theorem AdelicIwasawaDecomposition₄.T_eq : ((D.t, RankinSelbergTheory.Eu.tA D.b) : G K 2) = scA D.zv * dg D.yv := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · apply Units.ext
    have hx1 := (D.hx w 1).ne'
    show (D.t.1 w).val = (Matrix.GeneralLinearGroup.scalar (Fin 2) (D.zv.1.1 w) * (dg D.yv).1.1 w).val
    rw [D.ht1]
    refine Matrix.ext fun i j => ?_
    have e : (dg D.yv).1.1 w = Matrix.GeneralLinearGroup.map (eR w) (diagUnitOne₂ (vU D.yv)) := rfl
    rw [e]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar, diagUnitOne₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map]
    · show D.x w 0 = D.x w 1 * (D.x w 0 / D.x w 1)
      field_simp
    · rfl
  · apply Units.ext
    have hx1 : ((D.y w 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (D.hy w 1).ne'
    show (D.t.2 w).val = (Matrix.GeneralLinearGroup.scalar (Fin 2) (D.zv.1.2 w) * (dg D.yv).1.2 w).val
    rw [D.ht2]
    refine Matrix.ext fun i j => ?_
    have e : (dg D.yv).1.2 w = Matrix.GeneralLinearGroup.map (eC w) (diagUnitOne₂ (vU D.yv)) := rfl
    rw [e]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar, diagUnitOne₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map]
    · show ((D.y w 0 : ℝ) : ℂ) = (D.y w 1 : ℂ) * ((D.y w 0 / D.y w 1 : ℝ) : ℂ)
      push_cast; field_simp
    · rfl
  · show RankinSelbergTheory.Eu.tA D.b = Matrix.GeneralLinearGroup.scalar (Fin 2) (τ D.b 1) * (dg D.yv).2
    rw [dg_snd₂]; exact torusElement_eq_scalar_mul_diagonal D.b
theorem AdelicIwasawaDecomposition₄.g_eq : g = nA (bN D.u D.FiniteUnipotentPart) * (scA D.zv * dg D.yv) * (D.k, kt D.κ) := by
  rw [← D.T_eq, ← N_eq D.hu D.Xa_uni]
  refine Prod.ext ?_ ?_
  · exact D.e1
  · show g.2 = D.FiniteUnipotentPart * RankinSelbergTheory.Eu.tA D.b * kt D.κ
    have e := D.e2
    have c := AA_mul_tA_comm D.b
    have c' : AA⁻¹ * RankinSelbergTheory.Eu.tA D.b = RankinSelbergTheory.Eu.tA D.b * AA⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, c, mul_assoc, mul_inv_cancel, mul_one]
    calc g.2 = AA⁻¹ * (AA * g.2 * AA⁻¹) * AA := by group
      _ = AA⁻¹ * D.X * RankinSelbergTheory.Eu.tA D.b * D.κ * AA := by rw [e]; simp only [mul_assoc]
      _ = AA⁻¹ * D.X * (AA * AA⁻¹) * RankinSelbergTheory.Eu.tA D.b * D.κ * AA := by simp
      _ = _ := by simp only [AdelicIwasawaDecomposition₄.FiniteUnipotentPart, kt, mul_assoc]; rw [← mul_assoc AA⁻¹ (RankinSelbergTheory.Eu.tA D.b), c']; simp only [mul_assoc]
end
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow IntegralGLSubgroup mem_integralGLSubgroup UniT supA)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar IsArchimedeanUnitriangular genericUnipotentCharacter trI)
variable {K : Type} [Field K] [NumberField K] {g : G K 2} (D : AdelicIwasawaDecomposition₄ g)
theorem AdelicIwasawaDecomposition₄.nr (w : RP K) : ‖(D.yv.1.1 w : ℝ)‖ = D.x w 0 / D.x w 1 := by
  show ‖D.x w 0 / D.x w 1‖ = _
  rw [Real.norm_of_nonneg (div_pos (D.hx w 0) (D.hx w 1)).le]
theorem AdelicIwasawaDecomposition₄.nc (w : CP K) : ‖(D.yv.1.2 w : ℂ)‖ = D.y w 0 / D.y w 1 := by
  show ‖((D.y w 0 / D.y w 1 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (D.hy w 0) (D.hy w 1)).le]
theorem AdelicIwasawaDecomposition₄.ideleNorm_iwasawa_torus_ratio : abI D.yv = ((∏ w, D.x w 0 / D.x w 1) * ∏ w, (D.y w 0 / D.y w 1) ^ 2) * abF (τ D.b 0 * (τ D.b 1)⁻¹) := by
  rw [abI]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    exact D.nr w
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [D.nc]
theorem AdelicIwasawaDecomposition₄.ideleNorm_iwasawa_centre : abI D.zv = ((∏ w, D.x w 1) * ∏ w, (D.y w 1) ^ 2) * abF (τ D.b 1) := by
  rw [abI]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    exact abs_of_pos (D.hx w 1)
  · refine Finset.prod_congr rfl fun w _ => ?_
    show ‖((D.y w 1 : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (D.hy w 1).le]
theorem AdelicIwasawaDecomposition₄.ad_T : abI D.zv ^ 2 * abI D.yv = ((∏ w, D.x w 0 * D.x w 1) * ∏ w, (D.y w 0 * D.y w 1) ^ 2) * (abF (τ D.b 0) * abF (τ D.b 1)) := by
  have f1 : abF (τ D.b 1) * abF (τ D.b 1)⁻¹ = 1 := by rw [← finiteIdelicNorm_mul, mul_inv_cancel, finiteIdelicNorm_one]
  have e1 : (∏ w, D.x w 1) ^ 2 * ∏ w, D.x w 0 / D.x w 1 = ∏ w, D.x w 0 * D.x w 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have := (D.hx w 1).ne'
    field_simp
  have e2 : (∏ w, D.y w 1 ^ 2) ^ 2 * ∏ w, (D.y w 0 / D.y w 1) ^ 2 = ∏ w, (D.y w 0 * D.y w 1) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have := (D.hy w 1).ne'
    field_simp
  rw [D.ideleNorm_iwasawa_torus_ratio, D.ideleNorm_iwasawa_centre, finiteIdelicNorm_mul, ← e1, ← e2]
  linear_combination ((∏ w, D.x w 1) ^ 2 * (∏ w, D.y w 1 ^ 2) ^ 2 * (∏ w, D.x w 0 / D.x w 1) * (∏ w, (D.y w 0 / D.y w 1) ^ 2) * abF (τ D.b 0) * abF (τ D.b 1)) * f1
theorem AdelicIwasawaDecomposition₄.ad_g : ad g = abI D.zv ^ 2 * abI D.yv := by
  have hk : ad ((D.k, kt D.κ) : G K 2) = 1 := ad_K D.hk1 D.hk2 D.hκ
  have := congrArg ad D.g_eq
  rw [ad_mul, ad_mul, ad_mul, absDet_adelicUnipotent, hk, absDet_scalarIdele, absDet_ideleDiagonal₂] at this
  simpa using this
theorem AdelicIwasawaDecomposition₄.sgn (e : ℕ) (w : RP K) : ((SignType.sign (g.1.1 w).val.det : ℝ) : ℂ) ^ e = (((D.k.1 w).val.det : ℝ) : ℂ) ^ e := by
  have e1 : g.1.1 w = D.u.1 w * D.t.1 w * D.k.1 w := congrFun (congrArg Prod.fst D.e1) w
  have d1 : (D.u.1 w).val.det = 1 := (D.hu.1 w).det
  have d2 : (D.t.1 w).val.det = D.x w 0 * D.x w 1 := by rw [D.ht1, det_diagonal, Fin.prod_univ_two]
  have p : 0 < D.x w 0 * D.x w 1 := mul_pos (D.hx w 0) (D.hx w 1)
  have a := abs_det_eq_one_of_mem_orthogonal (D.hk1 w)
  rw [e1, Units.val_mul, Units.val_mul, det_mul, det_mul, d1, d2, one_mul, sign_mul, sign_pos p, one_mul]
  congr 2
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a with h | h <;> rw [h] <;> simp
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow IntegralGLSubgroup mem_integralGLSubgroup UniT supA)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar IsArchimedeanUnitriangular genericUnipotentCharacter trI)
variable {K : Type} [Field K] [NumberField K]
section
variable {g : G K 2} (D : AdelicIwasawaDecomposition₄ g)
theorem AdelicIwasawaDecomposition₄.twistedWhittaker_local_value {μ : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ} {u₁ u₂ : ℂ} {W0 : ∀ v : Pl K, AutomorphicComparison.GLv (Fin 2) v → ℂ}
    (hCS : ∀ v, SymplecticTransfer.IsCasselmanShalika (ps0 v)⁻¹ (fun a => (qv v : ℂ) ^ (-(![u₁, u₂] a))) (W0 v)) (v : Pl K) :
    TwistedWhittaker (μ v) (W0 v) (cp v g.2) = (μ v (evU v (Matrix.GeneralLinearGroup.det g.2)) : ℂ) *
      ((psi v (ev v (-(D.FiniteUnipotentPart.val 0 1))) : ℂ) * ShintaniLocalFactor D.b u₁ u₂ v) := by
  have c1 : cj v (cp v g.2) = cp v D.X * SymplecticTransfer.tμ 2 v (D.b v) * cp v D.κ := by
    have := congrArg (cp v) D.e2
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, cp_AA_eq, RankinSelbergTheory.Eu.cp_tA_eq_torus_element] at this
    exact this
  have c2 := hCS v (cp v D.X) (D.b v) (cp v D.κ) (mem_Kf.1 D.hκ v) (RankinSelbergTheory.Eu.unitriangular_iff_forall_component.1 D.hX v)
  have c3 : (ps0 v)⁻¹ (supA (cp v D.X).val) = psi v (ev v (-(D.FiniteUnipotentPart.val 0 1))) := by
    have x1 : D.FiniteUnipotentPart.val 0 1 = (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * D.X.val 0 1 := by rw [D.Xa_eq]; rfl
    have x2 : supA (cp v D.X).val = (unif v ^ (dv v : ℤ)).val * ev v (D.FiniteUnipotentPart.val 0 1) := by
      have e0 : ev v (δ : (FiniteAdeles₄ K)ˣ).val * ev v (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val = 1 := by rw [← map_mul]; simp
      rw [superdiagonalSum_fin_two, x1, map_mul, ← mul_assoc, ← ev_δ, e0, one_mul]; rfl
    rw [x2, normalisedLocalCharacter_inv_different_mul, AddChar.inv_apply, map_neg (ev v)]
  rw [TwistedWhittaker, c1, c2, c3, characterOfDet₂, ← ev_det]
  rfl
end
section
variable (h : Hecke K) {e : ℕ} {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (hw : IsArchWhittakerOfType e u₁ u₂ w) (hSg : SgnInf h.cusp fun _ => e)
  {W0 : ∀ v : Pl K, AutomorphicComparison.GLv (Fin 2) v → ℂ}
  (hCS : ∀ v, SymplecticTransfer.IsCasselmanShalika (ps0 v)⁻¹ (fun a => (qv v : ℂ) ^ (-(![u₁, u₂] a))) (W0 v))
  {s c : ℂ} (hs : s = (1 + u₁ - u₂) / 2) (hc : c = (u₁ + u₂) / 2) {C : ℂ}
  (hW : ∀ y : IdeleGroup₃ K, PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s) (dg y) = C * ContinuedWhittakerFunction y s)
include hw hSg hCS hs hc hW
theorem main_eq (g : G K 2) : (h.χ (adelicDet g) : ℂ) * (ad g : ℂ) ^ c * PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s) g =
    C * ((1 / 2) ^ Fintype.card (RP K) * (1 / 2) ^ Fintype.card (CP K)) * (∏ v ∈ (DifferentPlaces : Finset (Pl K)), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ)) *
      pW w (fun v => TwistedWhittaker (h.loc v) (W0 v)) g := by
  obtain ⟨D⟩ := nonempty_adelicIwasawaDecomposition g
  have hS := schwartzBruhat_pureProduct_ideleTest (K := K) δ 1
  have hE := RankinSelbergTheory.D.au_Ec hS (Hecke.one K) s
  set E := EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s with hEd
  have hκ : ∀ x, E (x * (D.k, kt D.κ)) = E x := fun x =>
    eisenstein_mul_right_of_invariant (ad_K D.hk1 D.hk2 D.hκ) (Φ_K D.hk1 D.hk2 D.hκ) _ _ x
  have W1 : PartialWhittakerCoefficient (χb K false) 1 E g = χb K false (bN D.u D.FiniteUnipotentPart) * (C * ContinuedWhittakerFunction D.yv s) := by
    have e1 : PartialWhittakerCoefficient (χb K false) 1 E g = PartialWhittakerCoefficient (χb K false) 1 E (nA (bN D.u D.FiniteUnipotentPart) * (scA D.zv * dg D.yv) * (D.k, kt D.κ)) :=
      congrArg _ D.g_eq
    rw [e1, partialWhittakerCoefficient_mul_right_of_invariant hκ, WK_nA_mul hE, WK_scA_mul_of_Au hE D.zv 1 (fun x => by
      rw [hEd, RankinSelbergTheory.D.Ec_scA_mul]; simp [Hecke.one]), one_mul, hW]
  have Hd : (h.χ (adelicDet g) : ℂ) = (∏ v, (((D.k.1 v).val.det : ℝ) : ℂ) ^ e) * ∏ᶠ v, (h.loc v (evU v (Matrix.GeneralLinearGroup.det g.2)) : ℂ) := by
    have e0 : adelicDet g = ((adelicDet g).1, 1) * (1, (adelicDet g).2) := by simp
    rw [e0, map_mul, Units.val_mul, archChar K h e hSg, (finChar K h _).2]
    congr 1
    exact Finset.prod_congr rfl fun v _ => D.sgn e v
  set Xx := -(D.FiniteUnipotentPart.val 0 1) with hXx
  have f1 := (finChar K h (Matrix.GeneralLinearGroup.det g.2)).1
  have f2 : (Function.mulSupport fun v : Pl K => (psi v (ev v Xx) : ℂ)).Finite :=
    (finiteAdeleAddChar_eq_finprod Xx).1.subset fun v hv e' => hv (show ((psi v (ev v Xx) : Circle) : ℂ) = 1 by
      have e2 : psi v (ev v Xx) = 1 := e'
      rw [e2, Circle.coe_one])
  have f3 := (fin_id D.b u₁ u₂ s c hs hc).1
  have cs : (finiteAdeleAddChar Xx : ℂ) = ∏ᶠ v, (psi v (ev v Xx) : ℂ) := by
    rw [(finiteAdeleAddChar_eq_finprod Xx).2]; exact MonoidHom.map_finprod Circle.coeHom (finiteAdeleAddChar_eq_finprod Xx).1
  have P1 : ∏ᶠ v, TwistedWhittaker (h.loc v) (W0 v) (cp v g.2) = (∏ᶠ v, (h.loc v (evU v (Matrix.GeneralLinearGroup.det g.2)) : ℂ)) *
      ((finiteAdeleAddChar Xx : ℂ) * ∏ᶠ v, ShintaniLocalFactor D.b u₁ u₂ v) := by
    simp only [D.twistedWhittaker_local_value (μ := fun v => h.loc v) hCS]
    rw [finprod_mul_distrib f1 ((f2.union f3).subset (Function.mulSupport_mul _ _)), finprod_mul_distrib f2 f3, cs]
  have Wg : w g.1 = RankinSelbergTheory.cb false D.u * (∏ v, ((((D.k.1 v).val.det : ℝ) : ℂ) ^ e * ((D.x v 0 / D.x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((D.x v 0 * D.x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (D.x v 0 / D.x v 1 / 2))) *
      ∏ v, (((D.y v 0 / D.y v 1 : ℝ) : ℂ) * ((D.y v 0 * D.y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (D.y v 0 / D.y v 1)) := by
    rw [D.e1]; exact hw.2 D.u D.t D.k D.x D.y D.hu D.hx D.hy D.ht1 D.ht2 D.hk1 D.hk2
  have Wp1 : ∏ v, ((((D.k.1 v).val.det : ℝ) : ℂ) ^ e * ((D.x v 0 / D.x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((D.x v 0 * D.x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (D.x v 0 / D.x v 1 / 2)) =
      (∏ v, (((D.k.1 v).val.det : ℝ) : ℂ) ^ e) * ∏ v, (((D.x v 0 / D.x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((D.x v 0 * D.x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (D.x v 0 / D.x v 1 / 2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by ring
  have p1 : 0 ≤ (∏ w, D.x w 0 * D.x w 1) * ∏ w, (D.y w 0 * D.y w 1) ^ 2 :=
    mul_nonneg (Finset.prod_nonneg fun w _ => (mul_pos (D.hx w 0) (D.hx w 1)).le) (Finset.prod_nonneg fun w _ => sq_nonneg _)
  have p2 : 0 ≤ (∏ w, D.x w 0 / D.x w 1) * ∏ w, (D.y w 0 / D.y w 1) ^ 2 :=
    mul_nonneg (Finset.prod_nonneg fun w _ => (div_pos (D.hx w 0) (D.hx w 1)).le) (Finset.prod_nonneg fun w _ => sq_nonneg _)
  have p3 : 0 ≤ abF (τ D.b 0) * abF (τ D.b 1) := (mul_pos (finiteIdeleNorm_pos₂ _) (finiteIdeleNorm_pos₂ _)).le
  have ad1 : (ad g : ℂ) ^ c = ((((∏ w, D.x w 0 * D.x w 1) * ∏ w, (D.y w 0 * D.y w 1) ^ 2 : ℝ)) : ℂ) ^ c *
      ((abF (τ D.b 0) * abF (τ D.b 1) : ℝ) : ℂ) ^ c := by
    rw [D.ad_g, D.ad_T, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg p1 p3]
  have ab1 : (abI D.yv : ℂ) ^ s = ((((∏ w, D.x w 0 / D.x w 1) * ∏ w, (D.y w 0 / D.y w 1) ^ 2 : ℝ)) : ℂ) ^ s *
      ((abF (τ D.b 0 * (τ D.b 1)⁻¹) : ℝ) : ℂ) ^ s := by
    rw [D.ideleNorm_iwasawa_torus_ratio, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg p2 (finiteIdeleNorm_pos₂ _).le]
  have A := arch_all (K := K) hs hc D.x D.y D.hx D.hy
  have F := (fin_id D.b u₁ u₂ s c hs hc).2
  have R1 : ContinuedWhittakerFunction D.yv s = (abI D.yv : ℂ) ^ s * ((∏ w, (1 / 2 * ((D.x w 0 / D.x w 1 : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (D.x w 0 / D.x w 1 / 2))) *
        ∏ w, (1 / 2 * ((D.y w 0 / D.y w 1 : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) (D.y w 0 / D.y w 1))) *
      ∏ v ∈ NonUnitPlaces (τ D.b 0 * (τ D.b 1)⁻¹), ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v (τ D.b 0 * (τ D.b 1)⁻¹)) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k := by
    rw [ContinuedWhittakerFunction]
    simp only [D.nr, D.nc]
    rfl
  rw [W1, Hd, ad1, χb_N, R1, ab1, pW, P1, Wg, Wp1]
  set Hi := ∏ v, (((D.k.1 v).val.det : ℝ) : ℂ) ^ e
  set Hf := ∏ᶠ v, (h.loc v (evU v (Matrix.GeneralLinearGroup.det g.2)) : ℂ)
  set a1 := ((((∏ w, D.x w 0 * D.x w 1) * ∏ w, (D.y w 0 * D.y w 1) ^ 2 : ℝ)) : ℂ) ^ c
  set a2 := ((((∏ w, D.x w 0 / D.x w 1) * ∏ w, (D.y w 0 / D.y w 1) ^ 2 : ℝ)) : ℂ) ^ s
  set f1' := ((abF (τ D.b 0) * abF (τ D.b 1) : ℝ) : ℂ) ^ c
  set f2' := ((abF (τ D.b 0 * (τ D.b 1)⁻¹) : ℝ) : ℂ) ^ s
  set PR := ∏ w, (1 / 2 * ((D.x w 0 / D.x w 1 : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (D.x w 0 / D.x w 1 / 2))
  set PC := ∏ w, (1 / 2 * ((D.y w 0 / D.y w 1 : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) (D.y w 0 / D.y w 1))
  set Rf := ∏ v ∈ NonUnitPlaces (τ D.b 0 * (τ D.b 1)⁻¹), ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v (τ D.b 0 * (τ D.b 1)⁻¹)) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k
  set A1 := ∏ w, (((D.x w 0 / D.x w 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((D.x w 0 * D.x w 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) * ScaledBesselK ((u₁ - u₂) / 2) (D.x w 0 / D.x w 1 / 2))
  set A2 := ∏ w, (((D.y w 0 / D.y w 1 : ℝ) : ℂ) * ((D.y w 0 * D.y w 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (D.y w 0 / D.y w 1))
  set Dd := ∏ v ∈ (DifferentPlaces : Finset (Pl K)), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ)
  set Lm := ∏ᶠ v, ShintaniLocalFactor D.b u₁ u₂ v
  set q1 : ℂ := (1 / 2) ^ Fintype.card (RP K)
  set q2 : ℂ := (1 / 2) ^ Fintype.card (CP K)
  set cbu := RankinSelbergTheory.cb false D.u
  set Ps : ℂ := (finiteAdeleAddChar Xx : ℂ)
  linear_combination (Hi * Hf * cbu * Ps * C * (f1' * f2' * Rf)) * A + (Hi * Hf * cbu * Ps * C * (q1 * q2 * (A1 * A2))) * F
end
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory.UnramifiedPrincipalSeriesFamily RankinSelbergTheory.GlobalIntegralRelations
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow IntegralGLSubgroup mem_integralGLSubgroup UniT supA)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar IsArchimedeanUnitriangular genericUnipotentCharacter trI)
variable {K : Type} [Field K] [NumberField K]
theorem adelicDet_adelicUnipotent (x : AdeleRingProduct K) : adelicDet (nA x) = 1 := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_nA_eq_nM, map_one]; simp [nM, det_fin_two])
theorem m_N (h : Hecke K) (c : ℂ) (x : AdeleRingProduct K) (g : G K 2) :
    (h.χ (adelicDet (nA x * g)) : ℂ) * (ad (nA x * g) : ℂ) ^ c = (h.χ (adelicDet g) : ℂ) * (ad g : ℂ) ^ c := by
  rw [AutomorphicRepresentationsGL.adelicDet_mul, adelicDet_adelicUnipotent, one_mul, ad_mul, absDet_adelicUnipotent, one_mul]
theorem m_cont (h : Hecke K) (c : ℂ) : Continuous fun g : G K 2 => (h.χ (adelicDet g) : ℂ) * (ad g : ℂ) ^ c :=
  (Units.continuous_val.comp (h.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet)).mul
    ((Complex.continuous_ofReal.comp ad_cont).cpow continuous_const fun g => Complex.ofReal_mem_slitPlane.2 (ad_pos g))
theorem m_rat (h : Hecke K) (c : ℂ) (γ) (g : G K 2) :
    (h.χ (adelicDet (rationalToAdelicGL₄ K _ γ * g)) : ℂ) * (ad (rationalToAdelicGL₄ K _ γ * g) : ℂ) ^ c = (h.χ (adelicDet g) : ℂ) * (ad g : ℂ) ^ c := by
  rw [AutomorphicRepresentationsGL.adelicDet_mul, adelicDet_rational, map_mul, h.triv, one_mul, ad_mul, ad_rat, one_mul]
theorem norm_absDet_cpow_le_pow (c : ℂ) (g : G K 2) {M : ℝ} (h1 : 1 ≤ M) (h2 : ad g ≤ M) (h3 : (ad g)⁻¹ ≤ M) :
    ‖(ad g : ℂ) ^ c‖ ≤ M ^ ⌈|c.re|⌉₊ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), ← Real.rpow_natCast M]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _))
  rcases le_total 0 c.re with hc | hc
  · rw [abs_of_nonneg hc]
    exact Real.rpow_le_rpow (ad_pos g).le h2 hc
  · rw [abs_of_nonpos hc, show ad g ^ c.re = (ad g)⁻¹ ^ (-c.re) by
      rw [Real.inv_rpow (ad_pos g).le, Real.rpow_neg (ad_pos g).le, inv_inv]]
    exact Real.rpow_le_rpow (inv_pos.2 (ad_pos g)).le h3 (by linarith)
theorem eisenstein_property_holds : EisensteinWithArchWhittaker := by
  intro K _ _ χ e u₁ u₂ w hU hSg hu hw
  obtain ⟨h, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have hn : ∀ x, ‖(h.χ x : ℂ)‖ = 1 := (Hecke.unitary_iff h).1 hU
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have hu1' : -1 < u₁.re - u₂.re := by simpa using hu1
  have hu2' : u₁.re - u₂.re < 1 := by simpa using hu2
  set s : ℂ := (1 + u₁ - u₂) / 2 with hs
  set c : ℂ := (u₁ + u₂) / 2 with hc
  have sre : s.re = (1 + (u₁ - u₂).re) / 2 := by simp [hs]; ring
  have s0 : s ≠ 0 := fun e0 => by rw [e0] at sre; simp at sre; linarith
  have s1 : s ≠ 1 := fun e0 => by rw [e0] at sre; simp at sre; linarith
  have cψ : ∀ v : Pl K, Continuous ((ps0 v)⁻¹ : AddChar (Fv K v) Circle) := fun v => by
    have : ((ps0 v)⁻¹ : AddChar (Fv K v) Circle) = fun x => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v ((unif v ^ (-(dv v : ℤ))).val * -x) := funext fun x => by
      rw [AddChar.inv_apply, normalisedLocalCharacter_apply]
    rw [this]
    exact (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (continuous_const.mul continuous_neg)
  have hL : ∀ v : Pl K, ∃ W, SymplecticTransfer.IsCasselmanShalika (ps0 v)⁻¹ (fun a => (qv v : ℂ) ^ (-(![u₁, u₂] a))) W ∧
      (fun g => (characterOfDet₂ (h.loc v) g : ℂ) * W g) ∈ Wh (Ich h.cusp u₁ u₂ v) (ps0 v)⁻¹ := fun v =>
    exists_isCasselmanShalika_twist_mem_whittakerModel h.cusp u₁ u₂ (loc_pi h v).1 (loc_pi h v).2.some (loc_open h v) (cψ v) (RankinSelbergTheory.unram_inv (normalisedLocalCharacter_unramified v)) (by linarith)
  choose W0 hCS hWh using hL
  obtain ⟨C, C0, hWe⟩ := W_eq (K := K)
  have hW := fun y : IdeleGroup₃ K => hWe y s s0 s1
  have hS := schwartzBruhat_pureProduct_ideleTest (K := K) δ 1
  have hE := RankinSelbergTheory.D.au_Ec hS (Hecke.one K) s
  set E := EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s with hEd
  set Dd : ℂ := ∏ v ∈ (DifferentPlaces : Finset (Pl K)), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ (dv v : ℤ) with hDd
  have D0 : Dd ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (by
    have : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
    simp [Complex.cpow_eq_zero_iff, this])
  set Cc : ℂ := C * ((1 / 2) ^ Fintype.card (RP K) * (1 / 2) ^ Fintype.card (CP K)) * Dd with hCc
  have Cc0 : Cc ≠ 0 := mul_ne_zero (mul_ne_zero C0 (by simp)) D0
  have hM := m_cont (K := K) h c
  have me := main_eq h hw hSg hCS rfl rfl hW
  let m' : G K 2 → ℂ := fun g => Cc⁻¹ * ((h.χ (adelicDet g) : ℂ) * (ad g : ℂ) ^ c)
  have hA : Au fun g => m' g * E g := ⟨(continuous_const.mul hM).mul hE.cont, fun γ g => by
    simp only [m']; rw [m_rat, hE.inv]⟩
  refine ⟨fun g => m' g * E g, fun v => TwistedWhittaker (h.loc v) (W0 v), hA, ?_, ?_, ?_, fun v => ⟨Wp_mem (hWh v), Wp_one (hCS v),
    Wp_cont (h.loc_cont v) (hCS v), fun u hu g => Wp_N (hCS v) hu g⟩, ?_⟩
  · obtain ⟨r, B, hB⟩ := RankinSelbergTheory.D.exists_MG_Ec hS (ω := Hecke.one K) (by simp [heckeExponent_one_eq_zero]) s
    refine ⟨r + ⌈|c.re|⌉₊, ‖Cc⁻¹‖ * B, fun g => ?_⟩
    have b := hB g
    set M := max (max 1 (max (dd g)⁻¹ (dd' g)⁻¹)) (max (ad g) (ad g)⁻¹) with hMd
    have h1 : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
    have h2 : ad g ≤ M := le_max_of_le_right (le_max_left _ _)
    have h3 : (ad g)⁻¹ ≤ M := le_max_of_le_right (le_max_right _ _)
    have a := norm_absDet_cpow_le_pow c g h1 h2 h3
    simp only [m', norm_mul, hn, one_mul]
    have p : (0 : ℝ) ≤ M ^ ⌈|c.re|⌉₊ := pow_nonneg (zero_le_one.trans h1) _
    calc _ ≤ ‖Cc⁻¹‖ * M ^ ⌈|c.re|⌉₊ * (B * M ^ r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a (norm_nonneg _)) b (norm_nonneg _) (mul_nonneg (norm_nonneg _) p)
      _ = _ := by rw [pow_add]; ring
  · refine ⟨(nd K (Fin 2) : ℂ) * c, fun τ g => ?_⟩
    have a1 : (h.χ (aI τ) : ℂ) = 1 := by
      have := archChar K h e hSg (aI τ).1
      have e1 : ((aI τ).1, 1) = (aI τ : IdeleGroup₃ K) := rfl
      rw [e1] at this
      rw [this]
      refine Finset.prod_eq_one fun v _ => ?_
      have : SignType.sign (Real.exp τ) = 1 := sign_pos (Real.exp_pos τ)
      show (((SignType.sign (Real.exp τ) : SignType) : ℝ) : ℂ) ^ e = 1
      rw [this]; simp
    have a2 : (h.χ (adelicDet (scA (aI τ) * g)) : ℂ) = (h.χ (adelicDet g) : ℂ) := by
      rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_adelicScalar, map_mul, map_pow]
      simp [a1]
    have a3 : ((ad (scA (aI τ) * g) : ℝ) : ℂ) ^ c = Complex.exp ((nd K (Fin 2) : ℂ) * c * τ) * (ad g : ℂ) ^ c := by
      rw [ad_mul, ad_a, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (ad_pos g).le, exp_cpow]
      congr 2; push_cast; ring
    have a4 : E (scA (aI τ) * g) = E g := by
      rw [hEd, RankinSelbergTheory.D.Ec_scA_mul]; simp [Hecke.one]
    simp only [m']
    rw [a2, a3, a4]; ring
  · funext g
    rw [WK_mul_of_nA_invariant hE hA (fun x g => by simp only [m']; rw [m_N])]
    have := me g
    simp only [m']
    rw [mul_assoc, this, ← hCc, ← mul_assoc, inv_mul_cancel₀ Cc0, one_mul]
  · intro β hβ
    filter_upwards [hβ, eventually_dv_eq_zero] with v hb hd
    obtain ⟨c1, c2⟩ := sphChar K h v (β v) hb
    have e0 : differentDiagonal v = 1 := by
      rw [differentDiagonal, hd]
      have : ![((0 : ℕ) : ℤ), 0] = 0 := by ext i; fin_cases i <;> simp
      rw [this]; exact SymplecticTransfer.tμ_zero
    have e1 : TwistedWhittaker (h.loc v) (W0 v) = fun g => (h.loc v (Matrix.GeneralLinearGroup.det g) : ℂ) * W0 v g := funext fun g => by
      rw [TwistedWhittaker, cj, e0]; simp [characterOfDet₂]
    have e2 : ps0 v = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v := DFunLike.ext _ _ fun x => by
      rw [normalisedLocalCharacter_apply, hd]; simp
    have e3 : bt2 v (β v 0) u₁ u₂ = fun a => (h.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-(![u₁, u₂] a)) := by
      funext a; fin_cases a <;> simp [bt2, c2]
    have := cs_char (hCS v) c1
    rw [e1, e3, ← e2]
    exact this
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
