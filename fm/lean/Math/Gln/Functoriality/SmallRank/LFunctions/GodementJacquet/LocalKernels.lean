import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.SupportStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem Wu_eq_ite_char_det_mul_norm_det_cpow (ω : (Fv F v)ˣ →* ℂˣ) (hω : ∀ u : (Fv F v)ˣ, ‖(u : Fv F v)‖ = 1 → ω u = 1) (s : ℂ) (x : GLv (Fin n) v) :
    UnramifiedKernel₂ v n ((ω (unif v) : ℂ) * (qv v : ℂ) ^ (-s)) x =
      if IsIntegralMatrix₃ v x.val then (ω (GeneralLinearGroup.det x) : ℂ) * (‖x.val.det‖ : ℂ) ^ s else 0 := by
  rw [UnramifiedKernel₂]; split_ifs with h
  · obtain ⟨k, u, hu, e⟩ := exists_unif_zpow (GeneralLinearGroup.det x)
    have q := residueCard_pos₃ v
    have nd : ‖x.val.det‖ = qv v ^ (-k) := by
      rw [show x.val.det = ((GeneralLinearGroup.det x : (Fv F v)ˣ) : Fv F v) from rfl, e, Units.val_mul, norm_mul, hu, mul_one,
        norm_unif_zpow]
    have k0 : 0 ≤ k := by
      have : ‖x.val.det‖ ≤ 1 := h.det
      rw [nd] at this
      by_contra c
      exact absurd this (not_le.2 (one_lt_zpow₀ (one_lt_residueCard₇ v) (by omega)))
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have od_d : od x = d := by
      have := Classical.epsilon_spec (p := fun d : ℕ => ‖x.val.det‖ = (qv v)⁻¹ ^ d) ⟨d, by rw [nd, _root_.zpow_neg, zpow_natCast, inv_pow]⟩
      exact pow_right_injective₀ (inv_pos.2 q) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)).ne
        (this.symm.trans (by show _ = (qv v)⁻¹ ^ d; rw [nd, _root_.zpow_neg, zpow_natCast, inv_pow]))
    rw [od_d, e, map_mul, hω u hu, mul_one, map_zpow, zpow_natCast, nd, Units.val_pow_eq_pow_val, mul_pow]
    congr 1
    have q0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 q.ne'
    have q1 : ((qv v ^ (-(d : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zpow_pos q _).ne'
    rw [Complex.cpow_def_of_ne_zero q0, Complex.cpow_def_of_ne_zero q1, ← Complex.exp_nat_mul, ← Complex.ofReal_log (zpow_pos q _).le,
      Real.log_zpow, ← Complex.ofReal_log q.le]
    congr 1; push_cast; ring
  · rfl
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem atF_eq_jI (v : Pl K) (x : (Fv K v)ˣ) : WeilDeligneTheory.R.atF v x = localIdeleEmbedding₂ v x :=
  WeilDeligneTheory.R.eq_of_isLocalIdeleAtFinitePlace (WeilDeligneTheory.R.localIdele_spec v x) ⟨rfl, ev_update_self v 1 x.val, fun w h => ev_update_ne h 1 x.val⟩
theorem evI_detA_eq_det_cA (v : Pl K) (g : G K n) : ((WeilDeligneTheory.evI v (adelicDet g) : Fv K v)) = (cA v g).val.det := by
  rw [WeilDeligneTheory.coe_ideleComponent₃]; exact RingHom.map_det (ev v) g.2.val
theorem norm_evI_detA_eq_one_of_mem_integralGL {v : Pl K} {g : G K n} (h : cA v g ∈ IntegralGLSubgroup v (Fin n)) : ‖(WeilDeligneTheory.evI v (adelicDet g) : Fv K v)‖ = 1 := by
  rw [evI_detA_eq_det_cA]; exact (mem_integralGL_iff_norm_det.1 h).2
theorem hecke_fac (ω : Hecke K) (T : Finset (Pl K)) (hω : ∀ v ∉ T, ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1)
    {g : G K n} (hg : InT T g) : ω.χ (adelicDet g) = ω.χ ((adelicDet g).1, 1) * ∏ v ∈ T, ω.loc v (WeilDeligneTheory.evI v (adelicDet g)) := by
  let μ : IdeleGroup₃ K →* ℂˣ := ω.χ * (ω.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.fst _ _)))⁻¹
  have mc : Continuous μ := ω.cont.mul (ω.cont.comp (show Continuous fun a : IdeleGroup₃ K => ((a.1, 1) : IdeleGroup₃ K) by fun_prop)).inv
  have h1 : μ ((adelicDet g).1, 1) = 1 := by simp [μ]
  have ja (v) (x : (Fv K v)ˣ) : μ (localIdeleEmbedding₂ v x) = ω.loc v x := by
    simp only [μ, Hecke.loc_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.coe_fst]
    rw [show ((localIdeleEmbedding₂ v x).1, (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)) = 1 from rfl, map_one, inv_one, mul_one]
  have := WeilDeligneTheory.R.prod_formula mc T h1 fun v hv => by
    rw [atF_eq_jI, ja]; exact hω v hv _ (norm_evI_detA_eq_one_of_mem_integralGL (hg v hv))
  simp only [atF_eq_jI, ja] at this
  have e : ω.χ (adelicDet g) = μ (adelicDet g) * ω.χ ((adelicDet g).1, 1) := by simp [μ]
  rw [e, this, mul_comm]
theorem abF_detA_eq_prod_norm_det (T : Finset (Pl K)) {g : G K n} (hg : InT T g) :
    abF (adelicDet g).2 = ∏ v ∈ T, ‖(cA v g).val.det‖ := by
  rw [abF, finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v hv => by_contra fun h => hv ?_]
  · exact Finset.prod_congr rfl fun v _ => by rw [← evI_detA_eq_det_cA]; rfl
  · show ‖ev v ((adelicDet g).2.val)‖ = 1
    rw [← norm_evI_detA_eq_one_of_mem_integralGL (hg v h)]; rfl
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Φv (ω : Hecke K) (m : Pl K → ℕ) (v : Pl K) : LocalMatrix₄ K v n → ℂ := DetCharCongruenceIndicator v (ω.loc v) (m v)
def Φg (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) :
    AdelicRowVector K (Fin n × Fin n) → ℂ := pureTensor₃ (aP P Q) (fP S (Φv ω m))
def adI (g : ArchimedeanGL₃ K n) : ℝ := (∏ w, |((GeneralLinearGroup.det (g.1 w) : ℝˣ) : ℝ)|) * ∏ w, ‖((GeneralLinearGroup.det (g.2 w) : ℂˣ) : ℂ)‖ ^ 2
theorem ad_eq (g : G K n) : ad g = adI g.1 * abF (adelicDet g).2 := ideleNorm_eq_prod _
def aK (ω : Hecke K) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ) (g : ArchimedeanGL₃ K n) : ℂ :=
  aP P Q (inf (RankinSelbergTheory.GodementJacquetGlobal.mat ((g, 1) : G K n))) * ω.χ ((adelicDet ((g, 1) : G K n)).1, 1) * (adI g : ℂ) ^ s
def FinitePrimalKernel (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (s : ℂ) (v : Pl K) (x : GLv (Fin n) v) : ℂ :=
  if v ∈ S then (if IsCongruentOneMatrix v (m v) (fun a b => x.val a b) then 1 else 0)
  else UnramifiedKernel₂ v n ((ω.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s)) x
theorem inf_mat (g : G K n) : inf (RankinSelbergTheory.GodementJacquetGlobal.mat g) = inf (RankinSelbergTheory.GodementJacquetGlobal.mat ((g.1, 1) : G K n)) := rfl
theorem fin_mat (g : G K n) (v : Pl K) (a b) : ev v (fin (RankinSelbergTheory.GodementJacquetGlobal.mat g) (a, b)) = (cA v g).val a b := rfl
theorem norm_det_eq_one_of_isCongruentOneMatrix {v : Pl K} {m : ℕ} (hm : 1 ≤ m) {x : GLv (Fin n) v} (h : IsCongruentOneMatrix v m (fun a b => x.val a b)) :
    ‖x.val.det‖ = 1 := by
  have : x ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := (mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun a b => by simpa [Matrix.sub_apply] using h a b
  exact (mem_integralGL_iff_norm_det.1 (principalCongruenceSubgroupGL_le₄ m this)).2
theorem detCharCongruenceIndicator_ker {v : Pl K} (ω : (Fv K v)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) (s : ℂ) (x : GLv (Fin n) v) :
    DetCharCongruenceIndicator v ω m (fun a b => x.val a b) * (ω (GeneralLinearGroup.det x) : ℂ) * (‖x.val.det‖ : ℂ) ^ s =
      if IsCongruentOneMatrix v m (fun a b => x.val a b) then 1 else 0 := by
  unfold DetCharCongruenceIndicator; split_ifs with h
  · have d : dU (fun a b => x.val a b) = GeneralLinearGroup.det x := by
      rw [dU, dif_pos (by convert x.det_ne_zero using 2; rfl)]; exact Units.ext rfl
    rw [d, norm_det_eq_one_of_isCongruentOneMatrix hm h]; simp
  · simp
theorem primalKernel_eq_aK_mul_prod_finitePrimalKernel (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (hm : ∀ v ∈ S, 1 ≤ m v)
    (hω : ∀ v ∉ S, ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1) (P Q) (s : ℂ) (T : Finset (Pl K)) (hT : S ⊆ T)
    (g : G K n) (hg : InT T g) :
    Φg ω S m P Q (RankinSelbergTheory.GodementJacquetGlobal.mat g) * ω.χ (adelicDet g) * (ad g : ℂ) ^ s = aK ω P Q s g.1 * ∏ v ∈ T, FinitePrimalKernel ω S m s v (cA v g) := by
  set u : Pl K → ℂ := fun v => (ω.loc v (GeneralLinearGroup.det (cA v g)) : ℂ) * (‖(cA v g).val.det‖ : ℂ) ^ s with hu
  have e1 : (ω.χ (adelicDet g) : ℂ) = ω.χ ((adelicDet g).1, 1) * ∏ v ∈ T, (ω.loc v (GeneralLinearGroup.det (cA v g)) : ℂ) := by
    rw [hecke_fac ω T (fun v hv => hω v (fun h => hv (hT h))) hg]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    have ee : WeilDeligneTheory.evI v (adelicDet g) = GeneralLinearGroup.det (cA v g) := Units.ext (by rw [evI_detA_eq_det_cA (K := K) (n := n) v g]; rfl)
    rw [ee]
  have cp (A : Finset (Pl K)) (a : Pl K → ℝ) (h : ∀ v, 0 ≤ a v) : ((∏ v ∈ A, a v : ℝ) : ℂ) ^ s = ∏ v ∈ A, (a v : ℂ) ^ s := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert w A hw ih =>
      rw [Finset.prod_insert hw, Finset.prod_insert hw, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (h w) (Finset.prod_nonneg fun v _ => h v), ih]
  have e2 : (ad g : ℂ) ^ s = (adI g.1 : ℂ) ^ s * ∏ v ∈ T, (‖(cA v g).val.det‖ : ℂ) ^ s := by
    rw [ad_eq, abF_detA_eq_prod_norm_det T hg, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by unfold adI; positivity)
      (Finset.prod_nonneg fun v _ => norm_nonneg _), cp T _ fun v => norm_nonneg _]
  have e3 : fP S (Φv ω m) (fin (RankinSelbergTheory.GodementJacquetGlobal.mat g)) = (∏ v ∈ S, Φv ω m v (fun a b => (cA v g).val a b)) *
      ∏ v ∈ T \ S, (if IsIntegralMatrix₃ v (cA v g).val then 1 else 0) := by
    rw [fP]
    congr 1
    have : (∀ v ∉ S, ∀ a b, ‖ev v (fin (RankinSelbergTheory.GodementJacquetGlobal.mat g) (a, b))‖ ≤ 1) ↔ ∀ v ∈ T \ S, IsIntegralMatrix₃ v (cA v g).val := by
      simp only [fin_mat, Finset.mem_sdiff]
      exact ⟨fun h v hv => h v hv.2, fun h v hv => if hvT : v ∈ T then h v ⟨hvT, hv⟩ else (mem_integralGL_iff_norm_det.1 (hg v hvT)).1⟩
    rw [this]
    split_ifs with h
    · exact (Finset.prod_eq_one fun v hv => if_pos (h v hv)).symm
    · push Not at h
      obtain ⟨v, hv, h⟩ := h
      exact (Finset.prod_eq_zero hv (if_neg h)).symm
  have e4 : ∏ v ∈ T, FinitePrimalKernel ω S m s v (cA v g) = (∏ v ∈ S, Φv ω m v (fun a b => (cA v g).val a b) * u v) *
      ∏ v ∈ T \ S, (if IsIntegralMatrix₃ v (cA v g).val then 1 else 0) * u v := by
    rw [← Finset.prod_sdiff hT, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [FinitePrimalKernel, if_pos hv, ← detCharCongruenceIndicator_ker _ (hm v hv) s, hu]; simp only [Φv]; ring
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [FinitePrimalKernel, if_neg (Finset.mem_sdiff.1 hv).2, Wu_eq_ite_char_det_mul_norm_det_cpow _ (hω v (Finset.mem_sdiff.1 hv).2), hu]
      split_ifs <;> simp
  rw [e4, Φg, pureTensor₃, e3, e1, e2, ← Finset.prod_sdiff hT, ← Finset.prod_sdiff hT (f := fun v => (‖(cA v g).val.det‖ : ℂ) ^ s),
    aK, inf_mat, show (adelicDet ((g.1, 1) : G K n)).1 = (adelicDet g).1 from rfl]
  simp only [Finset.prod_mul_distrib, hu]
  ring
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem Wu_mul_of_mem_integralGL (v : Pl K) (X : ℂ) {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (x) : UnramifiedKernel₂ v n X (x * k) = UnramifiedKernel₂ v n X x := by
  have i : IsIntegralMatrix₃ v (x * k).val ↔ IsIntegralMatrix₃ v x.val := ⟨fun h => by simpa using h.mul (mem_integralGL_iff_norm_det.1 (inv_mem hk)).1,
    fun h => h.mul (mem_integralGL_iff_norm_det.1 hk).1⟩
  have d : ‖(x * k).val.det‖ = ‖x.val.det‖ := by rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, mul_one]
  have o : od (x * k) = od x := by unfold od; simp only [d]
  simp only [UnramifiedKernel₂, i, o]
theorem continuous_Wu (v : Pl K) (X : ℂ) : Continuous (UnramifiedKernel₂ v n X) :=
  (smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun x => Wu_mul_of_mem_integralGL v X hk x⟩ : FSmooth (UnramifiedKernel₂ v n X)).isLocallyConstant.continuous
theorem continuous_ite_isCongruentOneMatrix (v : Pl K) {m : ℕ} (hm : 1 ≤ m) :
    Continuous fun x : GLv (Fin n) v => if IsCongruentOneMatrix v m (fun a b => x.val a b) then (1 : ℂ) else 0 := by
  have e (x : GLv (Fin n) v) : IsCongruentOneMatrix v m (fun a b => x.val a b) ↔ x ∈ PrincipalCongruenceSubgroupGL v (Fin n) m :=
    ((mem_principalCongruenceSubgroupGL_pos (by omega)).trans (forall₂_congr fun a b => by simp [Matrix.sub_apply])).symm
  simp only [e]
  refine (smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, fun k hk => funext fun x => ?_⟩ :
    FSmooth fun x : GLv (Fin n) v => if x ∈ PrincipalCongruenceSubgroupGL v (Fin n) m then (1 : ℂ) else 0).isLocallyConstant.continuous
  simp only [rt]
  congr 1
  exact propext ⟨fun h => by simpa using mul_mem h (inv_mem hk), fun h => mul_mem h hk⟩
theorem Wp_cont (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (hm : ∀ v ∈ S, 1 ≤ m v) (s : ℂ) (v : Pl K) :
    Continuous (FinitePrimalKernel (n := n) ω S m s v) := by
  unfold FinitePrimalKernel
  by_cases h : v ∈ S
  · simp only [h, if_true]; exact continuous_ite_isCongruentOneMatrix v (hm v h)
  · simp only [h, if_false]; exact continuous_Wu v _
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def UnramifiedLocalLFactor (α : Fin n → ℂ) (β : ℂ) (v : Pl K) (s : ℂ) : ℂ :=
  ∏ a, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * (β * (qv v : ℂ) ^ (-s))))⁻¹
theorem primal_euler (HB : IntegralCosetSumBound) (hn : 0 < n) {π : Cusp K (Fin n)} {φ} (hφm : φ ∈ π.1) (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ g, ‖φ g‖ ≤ C) (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (hm : ∀ v ∈ S, 1 ≤ m v)
    (hω : ∀ v ∉ S, ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1) (hω1 : ∀ v ∉ S, ‖(ω.loc v (unif v) : ℂ)‖ = 1)
    (hK : ∀ v ∉ S, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) (α : Pl K → Fin n → ℂ) (hα : ∀ v ∉ S, HeckeM (π.loc v) (α v))
    {Cα : ℝ} (hCα : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ Cα) {μ : Measure (G K n)} [μ.IsHaarMeasure] :
    ∃ σ₁ : ℝ, ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ), σ₁ < s.re → Measurable (aK ω P Q s) →
      Measurable (fun g => Φg ω S m P Q (RankinSelbergTheory.GodementJacquetGlobal.mat g) * ω.χ (adelicDet g) * (ad g : ℂ) ^ s) →
      Integrable (ker (aK ω P Q s) (FinitePrimalKernel ω S m s) S) μ →
      Integrable (fun g => Φg ω S m P Q (RankinSelbergTheory.GodementJacquetGlobal.mat g) * ω.χ (adelicDet g) * (ad g : ℂ) ^ s) μ ∧
      Tendsto (fun T => (∏ v ∈ T \ S, UnramifiedLocalLFactor (α v) (ω.loc v (unif v)) v s) * ∫ g, ker (aK ω P Q s) (FinitePrimalKernel ω S m s) S g * φ g ∂μ)
        atTop (𝓝 (∫ g, Φg ω S m P Q (RankinSelbergTheory.GodementJacquetGlobal.mat g) * ω.χ (adelicDet g) * (ad g : ℂ) ^ s * φ g ∂μ)) := by
  obtain ⟨σ₀, hσ₀⟩ := HB K n
  have q1 (v : Pl K) : 1 < qv v := one_lt_residueCard₇ v
  refine ⟨max σ₀ (max (n : ℝ) (Cα + ((n : ℝ) - 1) / 2 + 1)), fun P Q s hs ma mk i => ?_⟩
  have hs1 : σ₀ ≤ s.re := (le_max_left _ _).trans hs.le
  have hs2 : (n : ℝ) < s.re := (le_max_left _ _).trans_lt ((le_max_right σ₀ _).trans_lt hs)
  have hs3 : Cα + ((n : ℝ) - 1) / 2 + 1 < s.re := (le_max_right _ _).trans_lt ((le_max_right σ₀ _).trans_lt hs)
  obtain ⟨u, hu, hB⟩ := hσ₀ s.re hs1
  have nX (v) (hv : v ∉ S) : ‖(ω.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s)‖ = qv v ^ (-s.re) := by
    rw [norm_mul, hω1 v hv, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (residueCard_pos₃ v))]; simp
  have ex (v) (hv : v ∉ S) : Exp v (FinitePrimalKernel ω S m s v) (∑' i : HermiteFormIndex n v, ‖((ω.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s)) ^ dgr i‖) φ
      (UnramifiedLocalLFactor (α v) (ω.loc v (unif v)) v s) := by
    rw [show FinitePrimalKernel ω S m s v = UnramifiedKernel₂ v n _ from funext fun x => by rw [FinitePrimalKernel, if_neg hv]]
    refine exp_unr π (hα v hv) hφm (hK v hv) hC _ (fun a => ?_) (fun a => ?_)
    · rw [nX v hv, ← Real.rpow_natCast, ← Real.rpow_add (residueCard_pos₃ v)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (by
        have : ((n - 1 - (a : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        linarith)
    · rw [norm_mul, nX v hv, ← mul_assoc]
      calc qv v ^ (((n : ℝ) - 1) / 2) * ‖α v a‖ * qv v ^ (-s.re) ≤ qv v ^ (((n : ℝ) - 1) / 2) * qv v ^ Cα * qv v ^ (-s.re) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCα v hv a) (by have := residueCard_pos₃ v; positivity))
              (by have := residueCard_pos₃ v; positivity)
        _ = qv v ^ (((n : ℝ) - 1) / 2 + Cα - s.re) := by
            rw [← Real.rpow_add (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]; ring_nf
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (by linarith)
  exact euler (a := aK ω P Q s) (W := FinitePrimalKernel ω S m s) ma (Wp_cont ω S m hm s) (T₀ := S)
    (B := fun v => if v ∈ S then 0 else ∑' i : HermiteFormIndex n v, ‖((ω.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s)) ^ dgr i‖)
    (fun v => by split_ifs; exacts [le_rfl, tsum_nonneg fun _ => norm_nonneg _]) hu
    (Filter.mem_of_superset (S.finite_toSet.compl_mem_cofinite) fun v (h : v ∉ S) => by
      simp only [Set.mem_setOf_eq, h, if_false]; exact (hB v _ (nX v h)).2)
    (fun v hv => by simpa [hv] using ex v hv) hφ hC i mk
    (fun T hT g hg => primalKernel_eq_aK_mul_prod_finitePrimalKernel ω S m hm hω P Q s T hT g hg)
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance sigmaFinite_volume_matrix (𝕜 : Type) [RCLike 𝕜] [MeasureSpace 𝕜] [SigmaFinite (volume : Measure 𝕜)] :
    SigmaFinite (volume : Measure (Mt 𝕜 n)) := by
  have : SigmaFinite (volume : Measure (Fin n → 𝕜)) := by rw [MeasureTheory.volume_pi]; infer_instance
  rw [MeasureTheory.volume_pi]; infer_instance
theorem ae_det : ∀ᵐ x ∂(μI (K := K) (n := n)), (∀ w, (of (x.1 w)).det ≠ 0) ∧ ∀ w, (of (x.2 w)).det ≠ 0 := by
  refine (ae_all_iff.2 fun w => ?_).and (ae_all_iff.2 fun w => ?_)
  · have N : (volume : Measure (Mt ℝ n)) {M | (of M).det = 0} = 0 := by
      have := LocalHarmonicAnalysis.Lr.A.null_sub (volume : Measure (Mt ℝ n)) (f := id) Function.injective_id
      exact this
    have : μI {x : ArchimedeanMatrixSpace K n | (of (x.1 w)).det = 0} = 0 := by
      rw [show {x : ArchimedeanMatrixSpace K n | (of (x.1 w)).det = 0} = (Function.eval w ⁻¹' {M | (of M).det = 0}) ×ˢ Set.univ by ext; simp,
        μI, Measure.prod_prod, Measure.pi_eval_preimage_null (fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) N, zero_mul]
    exact measure_eq_zero_iff_ae_notMem.1 this
  · have N : (volume : Measure (Mt ℂ n)) {M | (of M).det = 0} = 0 := by
      have := LocalHarmonicAnalysis.Lr.A.null_sub (volume : Measure (Mt ℂ n)) (f := id) Function.injective_id
      exact this
    have : μI {x : ArchimedeanMatrixSpace K n | (of (x.2 w)).det = 0} = 0 := by
      rw [show {x : ArchimedeanMatrixSpace K n | (of (x.2 w)).det = 0} = Set.univ ×ˢ (Function.eval w ⁻¹' {M | (of M).det = 0}) by ext; simp,
        μI, Measure.prod_prod, Measure.pi_eval_preimage_null (fun _ : CP K => (volume : Measure (Mt ℂ n))) N, mul_zero]
    exact measure_eq_zero_iff_ae_notMem.1 this
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
def inJ {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Finset (Pl K)) (m : Pl K → ℕ) (y : GF K n) : Prop :=
  (∀ v ∈ S, IsCongruentOneMatrix v (m v) (fun a b => (Loc.cp v y).val a b)) ∧ ∀ v ∉ S, Loc.cp v y ∈ IntegralGLSubgroup v (Fin n)
def PrimalKernelsMeasurable : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ)
  (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ), Measurable (aK ω P Q s) ∧
  Measurable (fun g : G K n => Φg ω S m P Q (RankinSelbergTheory.GodementJacquetGlobal.mat g) * ω.χ (adelicDet g) * (ad g : ℂ) ^ s)
def PrimalBase : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (GF K n)] [BorelSpace (GF K n)]
  (μ : Measure (G K n)) (μf : Measure (GF K n)) (c : ℝ), μ.IsHaarMeasure → μf.IsHaarMeasure → 0 < c →
  (∀ F : G K n → ℂ, (Integrable F μ ↔ Integrable (fun p => F (eX p) * dX p) (μI.prod μf)) ∧
    ∫ g, F g ∂μ = c * ∫ p, F (eX p) * dX p ∂(μI.prod μf)) →
  ∀ (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s : ℂ)
    (φ : G K n → ℂ) (C : ℝ), (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → (∀ v ∈ S, 1 ≤ m v) → Continuous φ → (∀ g, ‖φ g‖ ≤ C) →
    (∀ y, inJ S m y → ∀ g, φ (g * (1, y)) = φ g) → Integrable (ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2)) μI →
    Integrable (ker (aK ω P Q s) (FinitePrimalKernel ω S m s) S) μ ∧
    ∫ g, ker (aK ω P Q s) (FinitePrimalKernel ω S m s) S g * φ g ∂μ = c * (μf {y | inJ S m y}).toReal *
      ∫ x, ArchimedeanPrimalKernel P Q (s - ((n : ℂ) - 1) / 2) x * (φ (eI x 1) * ω.χ (adelicDet (eI x 1))) ∂μI
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exp_unrS (π : Cusp K (Fin n)) {v : Pl K} {α : Fin n → ℂ} (hα : HeckeM (π.loc v) α) {φ} (hφ : φ ∈ π.1)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (X : ℂ)
    (h1 : ∀ a : Fin n, qv v ^ (n - 1 - (a : ℕ)) * ‖X‖ < 1)
    (h2 : ∀ a : Fin n, qv v ^ (((n : ℝ) - 1) / 2) * ‖(α a.rev)⁻¹ * X‖ < 1) :
    Exp v (UnramifiedKernel₂ v n X) (∑' i : HermiteFormIndex n v, ‖X ^ dgr i‖) (fun g => φ (adelicOuterInvolution g))
      (∏ a : Fin n, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α a.rev)⁻¹ * X))⁻¹) := by
  have hs : Summable fun i : HermiteFormIndex n v => ‖X ^ dgr i‖ := by
    have := (hasSum_HI (v := v) (fun _ => (‖X‖ : ℂ)) fun a => by simpa using h1 a).1
    simpa [dgr, Finset.prod_pow_eq_pow_sum] using this
  refine ⟨HermiteFormIndex n v, inferInstance, fun i => X ^ dgr i, hr, hasSum_Wu X, hs, le_rfl, fun k hk x => ?_, fun x => ?_⟩
  · show φ (adelicOuterInvolution (x * finitePlaceEmbeddingGL v k)) = φ (adelicOuterInvolution x)
    rw [Loc.adelicStar_mul, Loc.adelicStar_finiteEmbedding]
    simpa [rt] using congrFun (hK _ (starGL_mem_integralGLSubgroup.2 hk)) (adelicOuterInvolution x)
  · have := eig_gen π hα hφ hK hC (g := fun i => starGL (hr i)) (fun d => PermutesCosets.star (permutesCosets_hermiteIndicesOfDegree d)) X
      (sv := fun i => LocalHarmonicAnalysis.Sph.iwasawaSphericalFunction (fun a => (α a.rev)⁻¹) (hr i)) (fun d => Finset.sum_congr rfl fun i _ => sphericalFunction_starGL α _) hs
      (sph_sum (v := v) _ X h2).2 (adelicOuterInvolution x)
    simpa only [Loc.adelicStar_mul, Loc.adelicStar_finiteEmbedding] using this
def archHat (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (g : ArchimedeanGL₃ K n) : ℂ :=
  (∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (g.1 w).val a b)) *
    ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (g.2 w).val a b)
def dualArchimedeanKernel (ω : Hecke K) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (t : ℂ) (g : ArchimedeanGL₃ K n) : ℂ :=
  archHat P Q g * (((ω.χ ((adelicDet ((g, 1) : G K n)).1, 1))⁻¹ : ℂˣ) : ℂ) * (adI g : ℂ) ^ t
def FiniteDualKernel (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (t : ℂ) (v : Pl K) (x : GLv (Fin n) v) : ℂ :=
  if v ∈ S then localMatrixFourierTransform v (Φv ω m v) (fun a b => x.val a.rev b.rev) * (((ω.loc v (GeneralLinearGroup.det x))⁻¹ : ℂˣ) : ℂ) *
    (‖x.val.det‖ : ℂ) ^ t
  else UnramifiedKernel₂ v n ((((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) * (qv v : ℂ) ^ (-t)) x
def reversedMatrixEntries (g : G K n) : AdelicRowVector K (Fin n × Fin n) := fun p => RankinSelbergTheory.GodementJacquetGlobal.mat g (p.1.rev, p.2.rev)
theorem dualKernel_eq_archimedean_mul_prod_finiteDualKernel (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ)
    (hω : ∀ v ∉ S, ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1) (P Q) {cΦ : ℂ} {F : AdelicRowVector K (Fin n × Fin n) → ℂ}
    (hF : ∀ y, F y = cΦ * ((∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (y (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (y (a.rev, b.rev)).1.2 w)) *
      fP S (fun v => localMatrixFourierTransform v (Φv ω m v)) (fin y))
    (t : ℂ) (T : Finset (Pl K)) (hT : S ⊆ T) (g : G K n) (hg : InT T g) :
    F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t = cΦ * (dualArchimedeanKernel ω P Q t g.1 * ∏ v ∈ T, FiniteDualKernel ω S m t v (cA v g)) := by
  set u : Pl K → ℂ := fun v => (((ω.loc v (GeneralLinearGroup.det (cA v g)))⁻¹ : ℂˣ) : ℂ) * (‖(cA v g).val.det‖ : ℂ) ^ t
    with hu
  have e1 : (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) = (((ω.χ ((adelicDet g).1, 1))⁻¹ : ℂˣ) : ℂ) *
      ∏ v ∈ T, (((ω.loc v (GeneralLinearGroup.det (cA v g)))⁻¹ : ℂˣ) : ℂ) := by
    rw [hecke_fac ω T (fun v hv => hω v (fun h => hv (hT h))) hg, mul_inv, Units.val_mul, ← Finset.prod_inv_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    have ee : WeilDeligneTheory.evI v (adelicDet g) = GeneralLinearGroup.det (cA v g) := Units.ext (by rw [evI_detA_eq_det_cA (K := K) (n := n) v g]; rfl)
    rw [ee]
  have cp (A : Finset (Pl K)) (a : Pl K → ℝ) (h : ∀ v, 0 ≤ a v) : ((∏ v ∈ A, a v : ℝ) : ℂ) ^ t = ∏ v ∈ A, (a v : ℂ) ^ t := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert w A hw ih =>
      rw [Finset.prod_insert hw, Finset.prod_insert hw, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (h w) (Finset.prod_nonneg fun v _ => h v), ih]
  have e2 : (ad g : ℂ) ^ t = (adI g.1 : ℂ) ^ t * ∏ v ∈ T, (‖(cA v g).val.det‖ : ℂ) ^ t := by
    rw [ad_eq, abF_detA_eq_prod_norm_det T hg, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by unfold adI; positivity)
      (Finset.prod_nonneg fun v _ => norm_nonneg _), cp T _ fun v => norm_nonneg _]
  have e3 : fP S (fun v => localMatrixFourierTransform v (Φv ω m v)) (fin (reversedMatrixEntries g)) =
      (∏ v ∈ S, localMatrixFourierTransform v (Φv ω m v) (fun a b => (cA v g).val a.rev b.rev)) * ∏ v ∈ T \ S, (if IsIntegralMatrix₃ v (cA v g).val then 1 else 0) := by
    rw [fP]
    congr 1
    have : (∀ v ∉ S, ∀ a b, ‖ev v (fin (reversedMatrixEntries g) (a, b))‖ ≤ 1) ↔ ∀ v ∈ T \ S, IsIntegralMatrix₃ v (cA v g).val := by
      have r (v : Pl K) : (∀ a b, ‖ev v (fin (reversedMatrixEntries g) (a, b))‖ ≤ 1) ↔ IsIntegralMatrix₃ v (cA v g).val :=
        ⟨fun h a b => by
          have := h a.rev b.rev
          rw [show fin (reversedMatrixEntries g) (a.rev, b.rev) = fin (RankinSelbergTheory.GodementJacquetGlobal.mat g) (a, b) by simp [reversedMatrixEntries, fin, Fin.rev_rev], fin_mat] at this
          exact this, fun h a b => by
          rw [show fin (reversedMatrixEntries g) (a, b) = fin (RankinSelbergTheory.GodementJacquetGlobal.mat g) (a.rev, b.rev) from rfl, fin_mat]; exact h _ _⟩
      simp only [r, Finset.mem_sdiff]
      exact ⟨fun h v hv => h v hv.2, fun h v hv => if hvT : v ∈ T then h v ⟨hvT, hv⟩ else (mem_integralGL_iff_norm_det.1 (hg v hvT)).1⟩
    rw [this]
    split_ifs with h
    · exact (Finset.prod_eq_one fun v hv => if_pos (h v hv)).symm
    · push Not at h
      obtain ⟨v, hv, h⟩ := h
      exact (Finset.prod_eq_zero hv (if_neg h)).symm
  have e4 : ∏ v ∈ T, FiniteDualKernel ω S m t v (cA v g) = (∏ v ∈ S, localMatrixFourierTransform v (Φv ω m v) (fun a b => (cA v g).val a.rev b.rev) * u v) *
      ∏ v ∈ T \ S, (if IsIntegralMatrix₃ v (cA v g).val then 1 else 0) * u v := by
    rw [← Finset.prod_sdiff hT, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [FiniteDualKernel, if_pos hv, hu]; ring
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_sdiff.1 hv).2
      rw [FiniteDualKernel, if_neg hv', show (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) = (((ω.loc v)⁻¹ (unif v) : ℂˣ) : ℂ) from rfl,
        Wu_eq_ite_char_det_mul_norm_det_cpow _ (fun x hx => by simp [hω v hv' x hx]) t, hu]
      split_ifs <;> simp
  have e5 : archHat P Q g.1 = (∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (reversedMatrixEntries g (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (reversedMatrixEntries g (a.rev, b.rev)).1.2 w) := by
    simp [archHat, reversedMatrixEntries, RankinSelbergTheory.GodementJacquetGlobal.mat, Fin.rev_rev]; rfl
  rw [e4, hF, e3, e1, e2, ← Finset.prod_sdiff hT, ← Finset.prod_sdiff hT (f := fun v => (‖(cA v g).val.det‖ : ℂ) ^ t),
    dualArchimedeanKernel, e5, show (adelicDet ((g.1, 1) : G K n)).1 = (adelicDet g).1 from rfl]
  simp only [Finset.prod_mul_distrib, hu]
  ring
theorem Wd_cont (HS : HatSupp) (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (hm : ∀ v ∈ S, 1 ≤ m v) (t : ℂ) (v : Pl K) :
    Continuous (FiniteDualKernel (n := n) ω S m t v) := by
  unfold FiniteDualKernel
  by_cases h : v ∈ S
  · simp only [h, if_true]
    have hc := (HS K v n (ω.loc v) (m v) (hm v h) (Hecke.loc_cont ω v)).1
    have dc : Continuous fun x : GLv (Fin n) v => GeneralLinearGroup.det x := by fun_prop
    refine ((hc.comp (by fun_prop)).mul ((Units.continuous_val.comp (((Hecke.loc_cont ω v).comp dc).inv)))).mul ?_
    have : Continuous fun x : GLv (Fin n) v => ((‖x.val.det‖ : ℝ) : ℂ) := by fun_prop
    refine this.cpow continuous_const fun x => Or.inl ?_
    simpa using (GeneralLinearGroup.det_ne_zero x)
  · simp only [h, if_false]; exact continuous_Wu v _
theorem dual_euler (HB : IntegralCosetSumBound) (HS : HatSupp) (hn : 0 < n) {π : Cusp K (Fin n)} {φ} (hφm : φ ∈ π.1) (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (hm : ∀ v ∈ S, 1 ≤ m v)
    (hω : ∀ v ∉ S, ∀ u : (Fv K v)ˣ, ‖(u : Fv K v)‖ = 1 → ω.loc v u = 1) (hω1 : ∀ v ∉ S, ‖(ω.loc v (unif v) : ℂ)‖ = 1)
    (hK : ∀ v ∉ S, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) (α : Pl K → Fin n → ℂ) (hα : ∀ v ∉ S, HeckeM (π.loc v) (α v))
    {Cα : ℝ} (hCα : ∀ v ∉ S, ∀ i, ‖(α v i)⁻¹‖ ≤ qv v ^ Cα) {μ : Measure (G K n)} [μ.IsHaarMeasure] :
    ∃ σ₁ : ℝ, ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (cΦ : ℂ) (F : AdelicRowVector K (Fin n × Fin n) → ℂ),
    (∀ y, F y = cΦ * ((∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τR (P w)) (fun a b => (y (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian LocalHarmonicAnalysis.Lr.Z.τC (Q w)) (fun a b => (y (a.rev, b.rev)).1.2 w)) *
      fP S (fun v => localMatrixFourierTransform v (Φv ω m v)) (fin y)) → ∀ t : ℂ, σ₁ < t.re → Measurable (fun g => cΦ * dualArchimedeanKernel ω P Q t g) →
      Measurable (fun g => F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t) →
      Integrable (ker (fun g => cΦ * dualArchimedeanKernel ω P Q t g) (FiniteDualKernel ω S m t) S) μ →
      Integrable (fun g => F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t) μ ∧
      Tendsto (fun T => (∏ v ∈ T \ S, UnramifiedLocalLFactor (fun a => (α v a.rev)⁻¹) (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) v t) *
        ∫ g, ker (fun g => cΦ * dualArchimedeanKernel ω P Q t g) (FiniteDualKernel ω S m t) S g * φ (adelicOuterInvolution g) ∂μ) atTop
        (𝓝 (∫ g, F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t * φ (adelicOuterInvolution g) ∂μ)) := by
  obtain ⟨σ₀, hσ₀⟩ := HB K n
  have q1 (v : Pl K) : 1 < qv v := one_lt_residueCard₇ v
  refine ⟨max σ₀ (max (n : ℝ) (Cα + ((n : ℝ) - 1) / 2 + 1)), fun P Q cΦ F hF s hs ma mk i => ?_⟩
  have hs1 : σ₀ ≤ s.re := (le_max_left _ _).trans hs.le
  have hs2 : (n : ℝ) < s.re := (le_max_left _ _).trans_lt ((le_max_right σ₀ _).trans_lt hs)
  have hs3 : Cα + ((n : ℝ) - 1) / 2 + 1 < s.re := (le_max_right _ _).trans_lt ((le_max_right σ₀ _).trans_lt hs)
  obtain ⟨u, hu, hB⟩ := hσ₀ s.re hs1
  have nX (v) (hv : v ∉ S) : ‖(((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) * (qv v : ℂ) ^ (-s)‖ = qv v ^ (-s.re) := by
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hω1 v hv, inv_one, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (residueCard_pos₃ v))]; simp
  have ex (v) (hv : v ∉ S) : Exp v (FiniteDualKernel ω S m s v) (∑' i : HermiteFormIndex n v, ‖((((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) * (qv v : ℂ) ^ (-s)) ^ dgr i‖)
      (fun g => φ (adelicOuterInvolution g)) (UnramifiedLocalLFactor (fun a => (α v a.rev)⁻¹) (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) v s) := by
    rw [show FiniteDualKernel ω S m s v = UnramifiedKernel₂ v n _ from funext fun x => by rw [FiniteDualKernel, if_neg hv]]
    refine exp_unrS π (hα v hv) hφm (hK v hv) hC _ (fun a => ?_) (fun a => ?_)
    · rw [nX v hv, ← Real.rpow_natCast, ← Real.rpow_add (residueCard_pos₃ v)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (by
        have : ((n - 1 - (a : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        linarith)
    · rw [norm_mul, nX v hv, ← mul_assoc]
      calc qv v ^ (((n : ℝ) - 1) / 2) * ‖(α v a.rev)⁻¹‖ * qv v ^ (-s.re) ≤
            qv v ^ (((n : ℝ) - 1) / 2) * qv v ^ Cα * qv v ^ (-s.re) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCα v hv _) (by have := residueCard_pos₃ v; positivity))
              (by have := residueCard_pos₃ v; positivity)
        _ = qv v ^ (((n : ℝ) - 1) / 2 + Cα - s.re) := by
            rw [← Real.rpow_add (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]; ring_nf
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (by linarith)
  exact euler (a := fun g => cΦ * dualArchimedeanKernel ω P Q s g) (W := FiniteDualKernel ω S m s) ma (Wd_cont HS ω S m hm s) (T₀ := S)
    (B := fun v => if v ∈ S then 0 else ∑' i : HermiteFormIndex n v, ‖((((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ) * (qv v : ℂ) ^ (-s)) ^ dgr i‖)
    (fun v => by split_ifs; exacts [le_rfl, tsum_nonneg fun _ => norm_nonneg _]) hu
    (Filter.mem_of_superset (S.finite_toSet.compl_mem_cofinite) fun v (h : v ∉ S) => by
      simp only [Set.mem_setOf_eq, h, if_false]; exact (hB v _ (nX v h)).2)
    (φ := fun g => φ (adelicOuterInvolution g)) (fun v hv => by simpa [hv] using ex v hv) (hφ.comp AutomorphicRepresentationsGL.continuous_adelicOuterInvolution) (fun g => hC _) i mk
    (fun T hT g hg => (dualKernel_eq_archimedean_mul_prod_finiteDualKernel ω S m hω P Q hF s T hT g hg).trans (mul_assoc _ _ _).symm)
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
def wd {K : Type} [Field K] [NumberField K] {n : ℕ} (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (y : GF K n) : ℂ :=
  (∏ v ∈ S, localMatrixFourierTransform v (Φv ω m v) (fun a b => (Loc.cp v y).val a.rev b.rev) *
      (((ω.loc v (GeneralLinearGroup.det (Loc.cp v y)))⁻¹ : ℂˣ) : ℂ)) *
    (if ∀ v ∉ S, Loc.cp v y ∈ IntegralGLSubgroup v (Fin n) then 1 else 0) * (((ω.χ (1, GeneralLinearGroup.det (starGL y)))⁻¹ : ℂˣ) : ℂ)
def DualBase : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (GF K n)] [BorelSpace (GF K n)]
  (μ : Measure (G K n)) (μf : Measure (GF K n)) (c : ℝ), μ.IsHaarMeasure → μf.IsHaarMeasure → 0 < c →
  (∀ F : G K n → ℂ, (Integrable F μ ↔ Integrable (fun p => F (eX p) * dX p) (μI.prod μf)) ∧
    ∫ g, F g ∂μ = c * ∫ p, F (eX p) * dX p ∂(μI.prod μf)) →
  ∀ (ω : Hecke K) (S : Finset (Pl K)) (m : Pl K → ℕ) (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (s₀ : ℂ)
    (cΦ : ℂ) (φ : G K n → ℂ) (C : ℝ), 0 < n → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → (∀ v ∈ S, 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧
      localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v) → Continuous φ → (∀ g, ‖φ g‖ ≤ C) → Integrable (ZPd P Q s₀) μI →
    Integrable (ker (fun g => cΦ * dualArchimedeanKernel ω P Q (((n : ℂ) + 1) / 2 - s₀) g) (FiniteDualKernel ω S m (((n : ℂ) + 1) / 2 - s₀)) S) μ ∧
    ∫ g, ker (fun g => cΦ * dualArchimedeanKernel ω P Q (((n : ℂ) + 1) / 2 - s₀) g) (FiniteDualKernel ω S m (((n : ℂ) + 1) / 2 - s₀)) S g * φ (adelicOuterInvolution g) ∂μ =
      cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * (((n : ℂ) + 1) / 2 - s₀))) *
      ∫ y, wd ω S m y * ∫ x, ZPd P Q s₀ x * (φ (eId x (starGL y)) * ω.χ (adelicDet (eId x (starGL y)))) ∂μI ∂μf
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sep_one (hme : Measurable fun x : ArchimedeanMatrixSpace K n => eI x (1 : GF K n)) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 ≤ s.re) {ψ : G K n → ℂ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ g, ‖ψ g‖ ≤ C)
    (h : ∀ P Q, ∫ x, ArchimedeanPrimalKernel P Q s x * ψ (eI x 1) ∂μI = 0) : ψ 1 = 0 := by
  set v : ℂ := s - ((n : ℂ) + 1) / 2
  have hv : 0 ≤ v.re := by simp [v]; linarith
  let wt : ArchimedeanMatrixSpace K n → ℂ := fun x => (∏ w, RankinSelbergTheory.E1.om ℝ v (of (x.1 w)).det) * ∏ w, RankinSelbergTheory.E1.om ℂ v (of (x.2 w)).det
  have eZ (P Q) (x : ArchimedeanMatrixSpace K n) : ArchimedeanPrimalKernel P Q s x = ArchimedeanPolynomialEval P Q x * (GI' x * wt x) := by
    simp only [ArchimedeanPrimalKernel, ArchimedeanPolynomialEval, GI', wt, RankinSelbergTheory.E1.zk, RankinSelbergTheory.E1.PolynomialGaussian, Finset.prod_mul_distrib]; ring
  have hm : Measurable fun x : ArchimedeanMatrixSpace K n => wt x * ψ (eI x 1) := by
    refine (Measurable.mul ?_ ?_).mul (hψ.measurable.comp ?_)
    · exact Finset.measurable_prod _ fun w _ => (RankinSelbergTheory.E1.measurable_om v).comp (Continuous.matrix_det (by fun_prop)).measurable
    · exact Finset.measurable_prod _ fun w _ => (RankinSelbergTheory.E1.measurable_om v).comp (Continuous.matrix_det (by fun_prop)).measurable
    · exact hme
  have hsg : LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn QI fun x : ArchimedeanMatrixSpace K n => wt x * ψ (eI x 1) := by
    refine ((LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.prod QI_nonneg Finset.univ fun w => (RankinSelbergTheory.E1.SG_om_det (𝕜 := ℝ) hv).comp (fun x : ArchimedeanMatrixSpace K n => x.1 w)
      fun x => qq_fst_le_QI x w).mul (LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.prod QI_nonneg Finset.univ fun w => (RankinSelbergTheory.E1.SG_om_det (𝕜 := ℂ) hv).comp
        (fun x : ArchimedeanMatrixSpace K n => x.2 w) fun x => qq_snd_le_QI x w)).mul (LocalHarmonicAnalysis.Lr.Z.IsSubexponentialIn.const QI_nonneg (C : ℂ) |>.mono fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hC _).trans (le_abs_self C)
  let I₀ (𝕜 : Type) [RCLike 𝕜] : Mt 𝕜 n := Matrix.of.symm (1 : Matrix (Fin n) (Fin n) 𝕜)
  let x₀ : ArchimedeanMatrixSpace K n := (fun _ => I₀ ℝ, fun _ => I₀ ℂ)
  have u1 (𝕜 : Type) [RCLike 𝕜] : un (I₀ 𝕜) = 1 := LocalHarmonicAnalysis.Lr.Z.un_of_symm_val (1 : LocalHarmonicAnalysis.Lr.G 𝕜 n)
  have e₀ : eI x₀ (1 : GF K n) = 1 := Prod.ext (Prod.ext (funext fun w => u1 ℝ) (funext fun w => u1 ℂ)) rfl
  have d1 (𝕜 : Type) [RCLike 𝕜] : (of (I₀ 𝕜)).det = 1 := by simp [I₀]
  have w₀ : wt x₀ = 1 := by simp only [wt, x₀, d1, map_one, Finset.prod_const_one, mul_one]
  have cu (𝕜 : Type) [RCLike 𝕜] : ContinuousAt (un : Mt 𝕜 n → LocalHarmonicAnalysis.Lr.G 𝕜 n) (I₀ 𝕜) :=
    LocalHarmonicAnalysis.Lr.Z.continuousOn_un.continuousAt ((isOpen_ne_fun (Continuous.matrix_det (by fun_prop)) continuous_const).mem_nhds
      (by simp [d1]))
  have cdet (𝕜 : Type) [RCLike 𝕜] : ContinuousAt (fun x : Mt 𝕜 n => RankinSelbergTheory.E1.om 𝕜 v (of x).det) (I₀ 𝕜) := by
    simp only [RankinSelbergTheory.E1.om_apply₂]
    refine ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl ?_)
    simp [d1]
  have cdR : ContinuousAt (fun x : Mt ℝ n => RankinSelbergTheory.E1.om ℝ v (of x).det) (I₀ ℝ) := cdet ℝ
  have cdC : ContinuousAt (fun x : Mt ℂ n => RankinSelbergTheory.E1.om ℂ v (of x).det) (I₀ ℂ) := cdet ℂ
  have cuR : ContinuousAt (un : Mt ℝ n → LocalHarmonicAnalysis.Lr.G ℝ n) (I₀ ℝ) := cu ℝ
  have cuC : ContinuousAt (un : Mt ℂ n → LocalHarmonicAnalysis.Lr.G ℂ n) (I₀ ℂ) := cu ℂ
  have c1 : ContinuousAt wt x₀ := by
    refine (tendsto_finset_prod _ fun w _ => ?_).mul (tendsto_finset_prod _ fun w _ => ?_)
    · exact cdR.comp (f := fun x : ArchimedeanMatrixSpace K n => x.1 w) (x := x₀) (by fun_prop)
    · exact cdC.comp (f := fun x : ArchimedeanMatrixSpace K n => x.2 w) (x := x₀) (by fun_prop)
  have c2 : ContinuousAt (fun x : ArchimedeanMatrixSpace K n => eI x (1 : GF K n)) x₀ := by
    refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ ?_) continuousAt_const
    · exact continuousAt_pi.2 fun w => cuR.comp (f := fun x : ArchimedeanMatrixSpace K n => x.1 w) (x := x₀) (by fun_prop)
    · exact continuousAt_pi.2 fun w => cuC.comp (f := fun x : ArchimedeanMatrixSpace K n => x.2 w) (x := x₀) (by fun_prop)
  have cont : ContinuousAt (fun x : ArchimedeanMatrixSpace K n => wt x * ψ (eI x 1)) x₀ := c1.mul (hψ.continuousAt.comp c2)
  have := sep hm hsg (fun P Q => by simpa only [eZ, mul_assoc] using h P Q) cont
  simpa [w₀, e₀] using this
theorem residueCard_rpow_mul_cpow_neg_add (v : Pl K) (r : ℝ) (s : ℂ) : (((qv v ^ r : ℝ) : ℝ) : ℂ) * (qv v : ℂ) ^ (-(s + r)) = (qv v : ℂ) ^ (-s) := by
  have q := residueCard_pos₃ v
  rw [Complex.ofReal_cpow q.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 q.ne')]; ring_nf
theorem Lv_eq_inv_eval_eulP (α : Fin n → ℂ) (β : ℂ) (v : Pl K) (s : ℂ) :
    UnramifiedLocalLFactor α β v (s + ((n : ℂ) - 1) / 2) = ((RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => β)).eval ((qv v : ℂ) ^ (-s)))⁻¹ := by
  rw [RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, UnramifiedLocalLFactor, RankinSelbergTheory.eul, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_one]
  congr 2
  have := residueCard_rpow_mul_cpow_neg_add v (((n : ℝ) - 1) / 2) s
  push_cast at this ⊢
  rw [show ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * (β * (qv v : ℂ) ^ (-(s + ((n : ℂ) - 1) / 2)))) =
    α a * β * (((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (qv v : ℂ) ^ (-(s + ((n : ℂ) - 1) / 2))) by ring]
  rw [this]
theorem Lv_inv_rev_eq_inv_eval_eulP_inv (α : Fin n → ℂ) (β : ℂ) (v : Pl K) (s : ℂ) :
    UnramifiedLocalLFactor (fun a => (α a.rev)⁻¹) β⁻¹ v (((n : ℂ) + 1) / 2 - s) =
      ((RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => β⁻¹)).eval ((qv v : ℂ) ^ (-(1 - s))))⁻¹ := by
  rw [RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, UnramifiedLocalLFactor, RankinSelbergTheory.eul, ← Finset.prod_inv_distrib, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_one]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Pi.inv_apply]
  congr 2
  have := residueCard_rpow_mul_cpow_neg_add v (((n : ℝ) - 1) / 2) (1 - s)
  rw [show ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α a)⁻¹ * (β⁻¹ * (qv v : ℂ) ^ (-(((n : ℂ) + 1) / 2 - s)))) =
    (α a)⁻¹ * β⁻¹ * (((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (qv v : ℂ) ^ (-((1 - s) + (((n : ℝ) - 1) / 2 : ℝ)))) by
      push_cast; ring_nf]
  rw [this]
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal
def WeylConjugationSubstitution : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)), μ.IsHaarMeasure →
  ∀ (F : AdelicRowVector K (Fin n × Fin n) → ℂ) (ψ : G K n → ℂ) (ω : Hecke K), Continuous F → Continuous ψ →
  (∀ γ g, ψ (rationalToAdelicGL₄ K _ γ * g) = ψ g) →
  (∀ t : ℂ, ∫ g, F (RankinSelbergTheory.GodementJacquetGlobal.mat g) * (ψ (iT g) * ω.χ (adelicDet (iT g))) * (ad g : ℂ) ^ t ∂μ =
    ∫ g, F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t * ψ (adelicOuterInvolution g) ∂μ) ∧
  ∀ (σ C : ℝ), (∀ g, ‖ψ g‖ ≤ C) → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) →
    Integrable (fun g => F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ (σ : ℂ)) μ →
    Integrable (fun g => F (RankinSelbergTheory.GodementJacquetGlobal.mat g) * (ψ (iT g) * ω.χ (adelicDet (iT g))) * ((ad g ^ σ : ℝ) : ℂ)) μ
def Holo : Prop := ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
  (A : ℂ → X → ℂ), (∀ x, Differentiable ℂ fun s => A s x) → (∀ s, AEStronglyMeasurable (A s) μ) →
  (∀ s₀ : ℂ, ∃ B : X → ℝ, Integrable B μ ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖A s x‖ ≤ B x) →
  ∀ (w : Y → ℂ) (ψ : X → Y → ℂ) (C : ℝ), Integrable w ν → Measurable (Function.uncurry ψ) → (∀ x y, ‖ψ x y‖ ≤ C) →
    Differentiable ℂ (fun s => ∫ y, w y * ∫ x, A s x * ψ x y ∂μ ∂ν)
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5 RankinSelbergTheory.L2
open LocalHarmonicAnalysis.FlathNumberField (jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem iT_Jg : iT (LongWeylElement₂ K n) = LongWeylElement₂ K n := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [jG_iT_eq_invT, jG_Jg_eq_Jn]; exact Units.ext (show ((Jn n _)⁻¹).valᵀ = _ by rw [Jn_inv_eq_self, Jn_transpose_eq_self]))
theorem iT_Jg_mul_mul_Jg (g : G K n) : iT (LongWeylElement₂ K n * g * LongWeylElement₂ K n) = adelicOuterInvolution g := by rw [adelicInvTranspose_mul, adelicInvTranspose_mul, iT_Jg, star_eq_longWeylElement_conj_inverseTranspose]
theorem mat_Jg_mul_mul_Jg (g : G K n) : mat (LongWeylElement₂ K n * g * LongWeylElement₂ K n) = reversedMatrixEntries g := funext fun p => by
  show (jG (LongWeylElement₂ K n * g * LongWeylElement₂ K n)).val p.1 p.2 = (jG g).val p.1.rev p.2.rev
  rw [map_mul, map_mul, jG_Jg_eq_Jn]
  have r : ∀ a b : Fin n, (b = a.rev) = (a = b.rev) := fun a b => propext ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp only [Units.val_mul, mul_apply, Jn_val, r _ p.2, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem ad_Jg_mul_mul_Jg (g : G K n) : ad (LongWeylElement₂ K n * g * LongWeylElement₂ K n) = ad g := by rw [ad_mul, ad_mul, LongWeylElement₂, ad_rat, one_mul, mul_one]
theorem jsub_holds : WeylConjugationSubstitution := by
  intro K _ _ n μ hμ F ψ ω cF cψ _
  have := haar_right μ
  have e : ∀ (t : ℂ) (g : G K n), F (mat (LongWeylElement₂ K n * g * LongWeylElement₂ K n)) * (ψ (iT (LongWeylElement₂ K n * g * LongWeylElement₂ K n)) *
      ω.χ (adelicDet (iT (LongWeylElement₂ K n * g * LongWeylElement₂ K n)))) * (ad (LongWeylElement₂ K n * g * LongWeylElement₂ K n) : ℂ) ^ t =
      F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t * ψ (adelicOuterInvolution g) := fun t g => by
    rw [iT_Jg_mul_mul_Jg, mat_Jg_mul_mul_Jg, ad_Jg_mul_mul_Jg, adelicDet_adelicOuterInvolution, map_inv]; ring
  let q : G K n ≃ᵐ G K n := (MeasurableEquiv.mulLeft (LongWeylElement₂ K n)).trans (MeasurableEquiv.mulRight (LongWeylElement₂ K n))
  have mp : MeasurePreserving q μ μ := (measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ _)
  refine ⟨fun t => ?_, fun σ C hC hω i => ?_⟩
  · rw [← mp.integral_comp']; exact integral_congr_ae (.of_forall (e t))
  · refine (mp.integrable_comp_emb q.measurableEmbedding).1 ((i.mul_bdd (cψ.comp AutomorphicRepresentationsGL.continuous_adelicOuterInvolution).aestronglyMeasurable
      (.of_forall fun g => hC _)).congr (.of_forall fun g => ?_))
    refine (e σ g).symm.trans ?_
    rw [← Complex.ofReal_cpow (ad_pos _).le]; rfl
theorem holo : Holo := by
  intro X Y _ _ μ ν _ _ A d m b w ψ C hw mψ hψ
  have m2 : ∀ s, AEStronglyMeasurable (fun p : X × Y => A s p.1 * w p.2 * ψ p.1 p.2) (μ.prod ν) := fun s =>
    ((m s).comp_fst.mul hw.1.comp_snd).mul mψ.aestronglyMeasurable
  have bd : ∀ s₀ : ℂ, ∃ B : X × Y → ℝ, Integrable B (μ.prod ν) ∧ ∀ᶠ s in 𝓝 s₀, ∀ p : X × Y,
      ‖A s p.1 * w p.2 * ψ p.1 p.2‖ ≤ B p := fun s₀ => by
    obtain ⟨B, i, h⟩ := b s₀
    refine ⟨fun p => B p.1 * ‖w p.2‖ * C, (i.mul_prod hw.norm).mul_const C, h.mono fun s hs p => ?_⟩
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hs _) (norm_nonneg _)) (hψ _ _) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hs _)) (norm_nonneg _))
  have := holo_int (μ := μ.prod ν) (G := fun s p => A s p.1 * w p.2 * ψ p.1 p.2) isOpen_univ
    (fun p => (((d p.1).mul_const _).mul_const _).differentiableOn) (fun s _ => m2 s) fun s₀ _ =>
      let ⟨B, i, h⟩ := bd s₀; ⟨B, i, _, h, .of_forall fun p s hs => hs p⟩
  convert differentiableOn_univ.1 this using 2 with s
  obtain ⟨B, i, h⟩ := bd s
  rw [integral_prod_symm _ (i.mono' (m2 s) (.of_forall h.self_of_nhds))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
def GodementJacquetDeepTwist : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (ω : Hecke k)
  (ee : AutomorphicRepresentationsGL.RP k → Fin n → ℕ) (uu : AutomorphicRepresentationsGL.RP k → Fin n → ℂ) (ll : CP k → Fin n → ℤ) (zz : CP k → Fin n → ℂ)
  (S : Finset (Pl k)) (m : Pl k → ℕ) (φ : G k n → ℂ) (C : ℝ) (α : Pl k → Fin n → ℂ) (Cα : ℝ)
  (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ) (a₀ b₀ : ℂ → ℂ),
  0 < n → S.Nonempty → π.Unitary → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → Ind (π.tw ω) ee uu ll zz →
  (∀ v ∈ S, 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧ localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v) →
  (∀ v ∉ S, ∀ u : (Fv k v)ˣ, ‖(u : Fv k v)‖ = 1 → ω.loc v u = 1) → (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
  φ ∈ π.1 → Continuous φ → (∀ g, ‖φ g‖ ≤ C) → φ 1 ≠ 0 → (∀ y, inJ S m y → ∀ g, φ (g * (1, y)) = φ g) →
  (∀ v ∉ S, HeckeM (π.loc v) (α v)) → (∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ Cα ∧ ‖(α v i)⁻¹‖ ≤ qv v ^ Cα) →
  RankinSelbergTheory.AreFiniteLocalFactors π ω.cusp P Pd ε →
  (∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (fun _ : Fin 1 => (ω.loc v (unif v) : ℂ)) ∧
    Pd v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v)⁻¹ (fun _ : Fin 1 => (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ)) ∧ ε v = 1) →
  (∀ v ∈ S, P v = 1 ∧ Pd v = 1 ∧ ∃ c : ℂ, ∀ s, ε v s = c * (qv v : ℂ) ^ (-(((n : ℤ) *
    (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * s))) →
  RankinSelbergTheory.Gam π ω.cusp a₀ b₀ →
  (∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ a, HasProd (fun v => ((P v).eval ((qv v : ℂ) ^ (-s)))⁻¹) a → a ≠ 0) →
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ s, a₀ s * ((∏ w, ∏ i, RankinSelbergTheory.iR (ee w i) (1 - s - uu w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (ll w i) (1 - s - zz w i)) =
    κ * b₀ s * ((∏ w, ∏ i, RankinSelbergTheory.iR (ee w i) (s + uu w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (ll w i) (s + zz w i))
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.GodementJacquetGlobal
open LocalHarmonicAnalysis.Lr.Z (PP)
def DualKernelMeasurable : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ω : Hecke K) (P : AutomorphicRepresentationsGL.RP K → PP Unit n)
  (Q : CP K → PP Bool n) (cΦ t : ℂ) (F : AdelicRowVector K (Fin n × Fin n) → ℂ), Continuous F →
  Measurable (fun g => cΦ * dualArchimedeanKernel ω P Q t g) ∧ Measurable (fun g : G K n => F (reversedMatrixEntries g) * (((ω.χ (adelicDet g))⁻¹ : ℂˣ) : ℂ) * (ad g : ℂ) ^ t)
end RankinSelbergTheory.E5
end
end
