import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsHighestWeight
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
section
open Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n : ℕ} {P : Submodule ℂ (Fn n)} (hP : IsGK P)
def RealLinearDerivedAction := reR (fun X : Matrix (Fin n) (Fin n) ℂ => DD hP X) (map_add _) fun r X => by
  rw [map_smul]
  ext1 v
  rfl
theorem DR_eq_DD (X) : RealLinearDerivedAction hP X = DD hP X := rfl
theorem lieR_DD : IsRealLieHom (A := End ℂ P) (RealLinearDerivedAction hP) := fun X Y => LinearMap.ext fun v => by
  simp only [DR_eq_DD, Module.End.mul_apply, LinearMap.sub_apply, DD_commutator hP X Y v]
  abel
theorem RR_apply_RR_inv (x : MaximalCompactGL ℂ n) (v) : RR hP x (RR hP x⁻¹ v) = v := by rw [← restrictedTranslate_mul, mul_inv_cancel, restrictedTranslate_one]
theorem RR_inv_apply_RR (x : MaximalCompactGL ℂ n) (v) : RR hP x⁻¹ (RR hP x v) = v := by rw [← restrictedTranslate_mul, inv_mul_cancel, restrictedTranslate_one]
theorem RR_mul_DR_mul_RR_inv (x : MaximalCompactGL ℂ n) (X) : RR hP x * RealLinearDerivedAction hP X * RR hP x⁻¹ = RealLinearDerivedAction hP (x.1.val * X * (x.1⁻¹).val) := LinearMap.ext fun v => by
  simp only [DR_eq_DD, Module.End.mul_apply, RR_DD_eq_DD_conj, RR_apply_RR_inv]
theorem gv {x : MaximalCompactGL ℂ n} : x.1.val * (x.1⁻¹).val = 1 ∧ (x.1⁻¹).val * x.1.val = 1 :=
  ⟨by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
theorem RR_mul_holE_gelfandInvariant (x : MaximalCompactGL ℂ n) (m) : RR hP x * ((holomorphicPartMatrix (A := End ℂ P) (RealLinearDerivedAction hP)) ^ m).trace = ((holomorphicPartMatrix (A := End ℂ P) (RealLinearDerivedAction hP)) ^ m).trace * RR hP x :=
  commute_trace_holE_pow_of_conj (R' := RR hP x⁻¹) gv.1 gv.2 (LinearMap.ext (RR_apply_RR_inv hP x)) (LinearMap.ext (RR_inv_apply_RR hP x)) (RR_mul_DR_mul_RR_inv hP x) m
theorem RR_mul_antiE_gelfandInvariant (x : MaximalCompactGL ℂ n) (m) : RR hP x * ((antiholomorphicPartMatrix (A := End ℂ P) (RealLinearDerivedAction hP)) ^ m).trace = ((antiholomorphicPartMatrix (A := End ℂ P) (RealLinearDerivedAction hP)) ^ m).trace * RR hP x :=
  Am_conj (R' := RR hP x⁻¹) gv.1 gv.2 (LinearMap.ext (RR_apply_RR_inv hP x)) (LinearMap.ext (RR_inv_apply_RR hP x)) (RR_mul_DR_mul_RR_inv hP x) m
variable {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem tri_off {a b : Fin n} (h : a < b) (c : ℂ) : (single a b c : Mx n).BlockTriangular id := fun i j l => by
  simp only [single_apply]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd h (not_lt.2 (le_of_lt l))
theorem blockTriangular_single_diag (a : Fin n) (c : ℂ) : (single a a c : Mx n).BlockTriangular id := fun i j l => by
  simp only [single_apply]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact lt_irrefl _ l
theorem bt_single_eq_zero_of_lt {p q : Fin n → ℂ} {a b : Fin n} (h : a < b) (c : ℂ) : bt p q (single a b c) = 0 := by
  simp only [bt]
  refine Finset.sum_eq_zero fun c' _ => ?_
  have : ¬(a = c' ∧ b = c') := fun e => h.ne (e.1.trans e.2.symm)
  simp [single_apply, this]
theorem bt_single_diag {p q : Fin n → ℂ} (a : Fin n) (c : ℂ) : bt p q (single a a c) = p a * c + q a * conj c := by
  simp only [bt, single_apply]
  rw [Finset.sum_eq_single a] <;> simp +contextual [eq_comm]
theorem smul_single (a b : Fin n) : (I • (single a b 1 : Mx n)) = single a b I := by simp
abbrev PP (k : Fin n → ℤ) (u : Fin n → ℂ) := PrincipalSeriesSubmodule₂ (ch k u)
theorem ev_off {a b : Fin n} (h : a < b) (v : PP k u) : ev (DD (gk _) (single a b 1) v) = 0 ∧
    ev (DD (gk _) (I • single a b 1) v) = 0 := by
  rw [smul_single]
  exact ⟨by rw [isHighestWeightFunctional_eval _ (tri_off h 1), bt_single_eq_zero_of_lt h, zero_mul], by rw [isHighestWeightFunctional_eval _ (tri_off h I), bt_single_eq_zero_of_lt h, zero_mul]⟩
theorem ev_DD_single_diag (a : Fin n) (v : PP k u) : ev (DD (gk _) (single a a 1) v) = (pp k u a + qq k u a) * ev v ∧
    ev (DD (gk _) (I • single a a 1) v) = (pp k u a * I - qq k u a * I) * ev v := by
  rw [smul_single]
  refine ⟨by rw [isHighestWeightFunctional_eval _ (blockTriangular_single_diag a 1), bt_single_diag]; simp only [map_one, mul_one], by rw [isHighestWeightFunctional_eval _ (blockTriangular_single_diag a I), bt_single_diag, conj_I]; ring⟩
def tv (v : PP k u) : End ℂ (PP k u) →ₗ[ℂ] ℂ where
  toFun x := ev (x v)
  map_add' x y := by simp
  map_smul' c x := by simp
theorem tv_apply₂ (v : PP k u) (x) : tv v x = ev (x v) := rfl
theorem ev_hol (m) (v : PP k u) : ev (((holomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u)))) ^ m).trace v) =
    UnitaryWhittaker.pp (fun a => u a + k a / 2) m * ev v := by
  have := highestWeight_trace_pow_eq_pp_smul (satisfiesGlRelations_holE (lieR_DD (gk (ch k u)))) (tv v) (pp k u) (fun a b x e => ?_) (fun a x => ?_) m 1
  · simpa [tv_apply₂, pp, add_sub_cancel_right] using this
  · obtain ⟨h1, h2⟩ := ev_off (k := k) (u := u) e (x v)
    rw [smul_single] at h2
    simp [tv_apply₂, holomorphicPartMatrix, DR_eq_DD, h1, h2]
  · obtain ⟨h1, h2⟩ := ev_DD_single_diag (k := k) (u := u) a (x v)
    simp only [tv_apply₂, holomorphicPartMatrix, DR_eq_DD, of_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, h1, h2, smul_eq_mul]
    linear_combination (-(pp k u a - qq k u a) / 2 * ev (x v)) * I_mul_I
theorem ev_anti (m) (v : PP k u) : ev (((antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u)))) ^ m).trace v) =
    UnitaryWhittaker.pp (fun a => u a - k a / 2) m * ev v := by
  have := highestWeight_trace_pow_eq_pp_smul (satisfiesGlRelations_antiE (lieR_DD (gk (ch k u)))) (tv v) (qq k u) (fun a b x e => ?_) (fun a x => ?_) m 1
  · simpa [tv_apply₂, qq, add_sub_cancel_right] using this
  · obtain ⟨h1, h2⟩ := ev_off (k := k) (u := u) e (x v)
    rw [smul_single] at h2
    simp [tv_apply₂, antiholomorphicPartMatrix, DR_eq_DD, h1, h2]
  · obtain ⟨h1, h2⟩ := ev_DD_single_diag (k := k) (u := u) a (x v)
    simp only [tv_apply₂, antiholomorphicPartMatrix, DR_eq_DD, of_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, h1, h2, smul_eq_mul]
    linear_combination ((pp k u a - qq k u a) / 2 * ev (x v)) * I_mul_I
theorem ev_RR_eq_apply (x : MaximalCompactGL ℂ n) (v : PP k u) : ev (RR (gk (ch k u)) x v) = v.1 x.1 := by
  simp [ev, RR_val_eq_rt, SymplecticTransfer.rt]
theorem gelfandInvariant_holE_principalSeries (m) (v : PP k u) : ((holomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u)))) ^ m).trace v = UnitaryWhittaker.pp (fun a => u a + k a / 2) m • v :=
  Subtype.ext (principalSeries_ext_maximalCompact (Subtype.coe_prop _) (Subtype.coe_prop (_ • v)) fun x => by
    have e := LinearMap.congr_fun (RR_mul_holE_gelfandInvariant (gk (ch k u)) x m) v
    simp only [Module.End.mul_apply] at e
    rw [← ev_RR_eq_apply, e, ev_hol, ev_RR_eq_apply]; rfl)
theorem gelfandInvariant_antiE_principalSeries (m) (v : PP k u) : ((antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u)))) ^ m).trace v = UnitaryWhittaker.pp (fun a => u a - k a / 2) m • v :=
  Subtype.ext (principalSeries_ext_maximalCompact (Subtype.coe_prop _) (Subtype.coe_prop (_ • v)) fun x => by
    have e := LinearMap.congr_fun (RR_mul_antiE_gelfandInvariant (gk (ch k u)) x m) v
    simp only [Module.End.mul_apply] at e
    rw [← ev_RR_eq_apply, e, ev_anti, ev_RR_eq_apply]; rfl)
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
section gen
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] {D : Matrix ι ι ℂ →ₗ[ℝ] A}
theorem holomorphicPart_eq_sum_holE (D : Matrix ι ι ℂ →ₗ[ℝ] A) (X : Matrix ι ι ℂ) : HolomorphicPart D X = ∑ a, ∑ b, X a b • holomorphicPartMatrix D a b := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, holE_eq_holomorphicPart]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Hm_complex_smul]; congr 1; simp [smul_single]
theorem Am_sum (D : Matrix ι ι ℂ →ₗ[ℝ] A) (X : Matrix ι ι ℂ) : AntiholomorphicPart D X = ∑ a, ∑ b, conj (X a b) • antiholomorphicPartMatrix D a b := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, antiE_eq_antiholomorphicPart]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Am_c]; congr 1; simp [smul_single]
theorem comm_ent {E : Matrix ι ι A} {x : A} (h : ∀ a b, x * E a b = E a b * x) (k : ℕ) :
    ∀ a b, x * (E ^ k) a b = (E ^ k) a b * x := by
  induction k with
  | zero =>
    intro a b
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  | succ k ih =>
    intro a b
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, ih, mul_assoc, h, mul_assoc]
theorem comm_tr {E : Matrix ι ι A} {x : A} (h : ∀ a b, x * E a b = E a b * x) (k : ℕ) :
    x * (E ^ k).trace = (E ^ k).trace * x := by
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul, comm_ent h k]
theorem comm_sum {x : A} {c : ι → ι → ℂ} {F : ι → ι → A} (h : ∀ a b, x * F a b = F a b * x) :
    x * ∑ a, ∑ b, c a b • F a b = (∑ a, ∑ b, c a b • F a b) * x := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem hol_comm (h : IsRealLieHom D) (m : ℕ) (X) : (holomorphicPartMatrix D ^ m).trace * D X = D X * (holomorphicPartMatrix D ^ m).trace := by
  have h1 := comm_sum (x := (holomorphicPartMatrix D ^ m).trace) (c := X) (F := holomorphicPartMatrix D) fun a b => ((satisfiesGlRelations_holE h).trace m a b).symm
  have h2 := comm_sum (x := (holomorphicPartMatrix D ^ m).trace) (c := fun a b => conj (X a b)) (F := antiholomorphicPartMatrix D)
    fun a b => (comm_tr (fun c d => (holomorphicPart_comm_antiholomorphicPart h _ _).symm) m).symm
  rw [D_eq D X, holomorphicPart_eq_sum_holE, Am_sum, mul_add, add_mul, h1, h2]
theorem anti_comm (h : IsRealLieHom D) (m : ℕ) (X) : (antiholomorphicPartMatrix D ^ m).trace * D X = D X * (antiholomorphicPartMatrix D ^ m).trace := by
  have h1 := comm_sum (x := (antiholomorphicPartMatrix D ^ m).trace) (c := X) (F := holomorphicPartMatrix D)
    fun a b => (comm_tr (fun c d => holomorphicPart_comm_antiholomorphicPart h _ _) m).symm
  have h2 := comm_sum (x := (antiholomorphicPartMatrix D ^ m).trace) (c := fun a b => conj (X a b)) (F := antiholomorphicPartMatrix D)
    fun a b => ((satisfiesGlRelations_antiE h).trace m a b).symm
  rw [D_eq D X, holomorphicPart_eq_sum_holE, Am_sum, mul_add, add_mul, h1, h2]
end gen
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ))
def RealLieAction := reR (fun X : Matrix (Fin n) (Fin n) ℂ => (DL σ X : End ℂ (KFiniteVectorSpace σ))) (map_add _) fun r X => by
  rw [map_smul]
  ext1 v
  rfl
theorem realLieAction_ap (X) : RealLieAction σ X = DL σ X := rfl
theorem realLieAction_lie : IsRealLieHom (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) := fun X Y => LinearMap.ext fun v => by
  simp only [realLieAction_ap, Module.End.mul_apply, LinearMap.sub_apply, lieAction_comm_bracket σ Y X v]
  abel
theorem kL_conj_realLieAction {k} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (hk' : k⁻¹ ∈ UnitaryMaximalCompact ℂ (Fin n)) (X) :
    LocalHarmonicAnalysis.Lr.C.kL σ hk * RealLieAction σ X * LocalHarmonicAnalysis.Lr.C.kL σ hk' = RealLieAction σ (k.val * X * (k⁻¹).val) := LinearMap.ext fun v => by
  have e : kV σ hk (kV σ hk' v) = v := Subtype.ext (by
    show σ.ρ k (σ.ρ k⁻¹ v.1) = v.1
    rw [← (LocalHarmonicAnalysis.ur σ).mul, mul_inv_cancel, (LocalHarmonicAnalysis.ur σ).one])
  show kV σ hk (DL σ X (kV σ hk' v)) = DL σ (k.val * X * (k⁻¹).val) v
  rw [D_K, e]; rfl
theorem kL_mul_kL_inv {k} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (hk' : k⁻¹ ∈ UnitaryMaximalCompact ℂ (Fin n)) : LocalHarmonicAnalysis.Lr.C.kL σ hk * LocalHarmonicAnalysis.Lr.C.kL σ hk' = 1 := LinearMap.ext fun v =>
  Subtype.ext (by
    show σ.ρ k (σ.ρ k⁻¹ v.1) = v.1
    rw [← (LocalHarmonicAnalysis.ur σ).mul, mul_inv_cancel, (LocalHarmonicAnalysis.ur σ).one])
theorem kL_inv_mul_kL {k} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (hk' : k⁻¹ ∈ UnitaryMaximalCompact ℂ (Fin n)) : LocalHarmonicAnalysis.Lr.C.kL σ hk' * LocalHarmonicAnalysis.Lr.C.kL σ hk = 1 := LinearMap.ext fun v =>
  Subtype.ext (by
    show σ.ρ k⁻¹ (σ.ρ k v.1) = v.1
    rw [← (LocalHarmonicAnalysis.ur σ).mul, inv_mul_cancel, (LocalHarmonicAnalysis.ur σ).one])
theorem gu {k : GL (Fin n) ℂ} : k.val * (k⁻¹).val = 1 ∧ (k⁻¹).val * k.val = 1 :=
  ⟨by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
theorem eig_all {T : End ℂ (KFiniteVectorSpace σ)} (hK : ∀ k (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)), LocalHarmonicAnalysis.Lr.C.kL σ hk * T = T * LocalHarmonicAnalysis.Lr.C.kL σ hk)
    (hD : ∀ X, T * RealLieAction σ X = RealLieAction σ X * T) {c : ℂ} {w : KFiniteVectorSpace σ} (w0 : w ≠ 0) (hw : T w = c • w) (u) : T u = c • u := by
  have := kFinite_submodule_eq_top_of_invariant σ (LinearMap.ker (T - c • 1)) (fun k hk u hu => ?_) (fun X u hu => ?_) ?_
  · have h : u ∈ LinearMap.ker (T - c • 1) := this ▸ Submodule.mem_top
    simpa [sub_eq_zero] using h
  · have h : T u = c • u := by simpa [sub_eq_zero] using hu
    have e := LinearMap.congr_fun (hK k hk) u
    have e' : kV σ hk (T u) = T (kV σ hk u) := e
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [← e', h]; exact Subtype.ext (map_smul (σ.ρ k) c u.1)
  · have h : T u = c • u := by simpa [sub_eq_zero] using hu
    have e := LinearMap.congr_fun (hD X) u
    have e' : T (DL σ X u) = DL σ X (T u) := e
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [e', h, map_smul]
  · intro e
    have : w ∈ LinearMap.ker (T - c • 1) := by simp [sub_eq_zero, hw]
    rw [e] at this
    exact w0 ((Submodule.mem_bot ℂ).1 this)
theorem hol_K {k} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (m) : LocalHarmonicAnalysis.Lr.C.kL σ hk * (holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace =
    (holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace * LocalHarmonicAnalysis.Lr.C.kL σ hk :=
  have hk' := inv_mem hk
  commute_trace_holE_pow_of_conj (R' := LocalHarmonicAnalysis.Lr.C.kL σ hk') gu.1 gu.2 (kL_mul_kL_inv σ hk hk') (kL_inv_mul_kL σ hk hk') (kL_conj_realLieAction σ hk hk') m
theorem anti_K {k} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (m) : LocalHarmonicAnalysis.Lr.C.kL σ hk * (antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace =
    (antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace * LocalHarmonicAnalysis.Lr.C.kL σ hk :=
  have hk' := inv_mem hk
  Am_conj (R' := LocalHarmonicAnalysis.Lr.C.kL σ hk') gu.1 gu.2 (kL_mul_kL_inv σ hk hk') (kL_inv_mul_kL σ hk hk') (kL_conj_realLieAction σ hk hk') m
variable {k : Fin n → ℤ} {u : Fin n → ℂ} {a : σ.E}
theorem S_ex (ha : a ≠ 0) {T : (G ℂ n → ℂ) →ₗ[ℂ] (G ℂ n → ℂ)} (t : IsGKModuleMap (MonoidHom.id _) (PP k u) (MatrixCoefficientModule σ a) T) :
    ∃ S : PP k u →ₗ[ℂ] KFiniteVectorSpace σ, (∀ f, cf σ 1 a (S f) = T f.1) ∧ ∀ X f, S (DD (gk _) X f) = DL σ X (S f) := by
  have inj := matrixCoefficient_injective σ LocalHarmonicAnalysis.Lr.G.ch1 ha
  obtain ⟨s, hs⟩ := (cf σ 1 a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have e : ∀ f : PP k u, cf σ 1 a ((s ∘ₗ T ∘ₗ (PP k u).subtype) f) = T f.1 := fun f => by
    obtain ⟨w, hw⟩ := (t f.1 f.2).1
    show cf σ 1 a (s (T f.1)) = T f.1
    rw [← hw]
    exact congrArg _ (LinearMap.congr_fun hs w)
  refine ⟨s ∘ₗ T ∘ₗ (PP k u).subtype, e, fun X f => inj ?_⟩
  have z : lD X (1 : G ℂ n → ℂ) 1 = 0 := lD_eq_of_hasDerivAt (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ))
  have l : lD X (T f.1) = T (lD X f.1) := funext fun g => lD_eq_of_hasDerivAt (by simpa using (t f.1 f.2).2.2 X g)
  rw [e, restrictedLieDeriv_val]
  have := lD_cf_eq_cf_DL_add σ LocalHarmonicAnalysis.Lr.G.ch1 a X ((s ∘ₗ T ∘ₗ (PP k u).subtype) f)
  rw [z, zero_smul, add_zero, e, l] at this
  exact this
theorem par_eig (ha : a ≠ 0) {φ} (hp : HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule σ a) φ) {lam lam' : Fin n → ℂ} {v : KFiniteVectorSpace σ} (hv : v ≠ 0)
    (e1 : ∀ m, (holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace v = UnitaryWhittaker.pp lam m • v)
    (e2 : ∀ m, (antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace v = UnitaryWhittaker.pp lam' m • v) :
    pz φ = Finset.univ.val.map lam ∧ antiholomorphicExponents φ = Finset.univ.val.map lam' := by
  obtain ⟨b, -, rfl, T, t, f, hf, f0⟩ := hp
  rw [span_principalSeriesKFinite] at t hf
  obtain ⟨S, s1, s2⟩ := S_ex σ (k := fun i => (b i).1) (u := fun i => (b i).2) ha t
  have w0 : S ⟨f, hf⟩ ≠ 0 := fun e => f0 (by rw [← s1 ⟨f, hf⟩, e, map_zero])
  have i1 : ∀ m, UnitaryWhittaker.pp (fun i => (b i).2 + ((b i).1 : ℂ) / 2) m = UnitaryWhittaker.pp lam m := fun m => by
    have c1 := intertwine_trace_pow S (E := holomorphicPartMatrix (A := End ℂ (PP (fun i => (b i).1) fun i => (b i).2)) (RealLinearDerivedAction (gk _)))
      (E' := holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_holE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_holE_principalSeries, map_smul] at c1
    have := eig_all σ (fun k hk => hol_K σ hk m) (fun X => hol_comm (realLieAction_lie σ) m X) w0 c1.symm v
    rw [e1] at this
    exact (smul_left_injective ℂ hv this).symm
  have i2 : ∀ m, UnitaryWhittaker.pp (fun i => (b i).2 - ((b i).1 : ℂ) / 2) m = UnitaryWhittaker.pp lam' m := fun m => by
    have c1 := intertwine_trace_pow S (E := antiholomorphicPartMatrix (A := End ℂ (PP (fun i => (b i).1) fun i => (b i).2)) (RealLinearDerivedAction (gk _)))
      (E' := antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_antiE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_antiE_principalSeries, map_smul] at c1
    have := eig_all σ (fun k hk => anti_K σ hk m) (fun X => anti_comm (realLieAction_lie σ) m X) w0 c1.symm v
    rw [e2] at this
    exact (smul_left_injective ℂ hv this).symm
  exact ⟨(Multiset.map_map _ _ _).trans (multiset_eq_of_powerSum_eq₃ i1), (Multiset.map_map _ _ _).trans (multiset_eq_of_powerSum_eq₃ i2)⟩
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ)
def Alg : Prop := ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
    ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)
theorem contDiff_mvPolynomial_eval_matrix (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ContDiff ℂ ∞ fun x : Fin n → Fin n → ℂ => MvPolynomial.eval (fun q => x q.1 q.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ih.mul (by fun_prop)
theorem contDiff_complex_det : ContDiff ℂ ∞ fun x : Fin n → Fin n → ℂ => (Matrix.of x).det := by
  simp only [Matrix.det_apply, of_apply]
  refine ContDiff.sum fun s _ => ContDiff.const_smul _ ?_
  exact contDiff_prod fun i _ => by fun_prop
variable {ξ}
theorem Alg.R (h : Alg ξ) : ∃ R : Fin d → Fin d → (Fin n → Fin n → ℂ) → ℂ, (∀ i j, ContDiffOn ℂ ∞ (R i j) (InvertibleMatrixSet ℂ (Fin n))) ∧
    ∀ g i j, ξ g i j = R i j (ent g) := by
  obtain ⟨N, P, e⟩ := h
  refine ⟨fun i j x => MvPolynomial.eval (fun q => x q.1 q.2) (P i j) / (Matrix.of x).det ^ N, fun i j => ?_, fun g i j => ?_⟩
  · exact (contDiff_mvPolynomial_eval_matrix _).contDiffOn.div (contDiff_complex_det.pow N).contDiffOn fun x hx => pow_ne_zero _ hx
  · have : g.val.det ≠ 0 := g.det_ne_zero
    simp only [ent, ← e]
    show _ = ξ g i j * g.val.det ^ N / (g.val).det ^ N
    field_simp
variable (ξ)
def dX (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin d) (Fin d) ℂ := of fun i j => deriv (fun t : ℝ => ξ (matrixExpGL X t) i j) 0
variable {ξ}
theorem Alg.sm (h : Alg ξ) (i j) : SmoothG fun g => ξ g i j := by
  obtain ⟨R, r1, r2⟩ := h.R
  exact ⟨R i j, (r1 i j).restrict_scalars ℝ, fun g => r2 g i j⟩
theorem Alg.has (h : Alg ξ) (X i j) : HasDerivAt (fun t : ℝ => ξ (matrixExpGL X t) i j) (dX ξ X i j) 0 := by
  have := hasDerivAt_lD_of_smoothG (h.sm i j) X 1
  simp only [one_mul] at this
  exact this.differentiableAt.hasDerivAt
theorem Alg.lin (h : Alg ξ) : ∃ L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ, ∀ X, L X = dX ξ X := by
  obtain ⟨R, r1, r2⟩ := h.R
  have op : InvertibleMatrixSet ℂ (Fin n) ∈ nhds (ent (1 : GL (Fin n) ℂ)) := isOpen_invertibleMatrixSet.mem_nhds (ent_mem 1)
  have df : ∀ i j, HasFDerivAt (R i j) (fderiv ℂ (R i j) (ent 1)) (ent 1) := fun i j =>
    (((r1 i j).contDiffAt op).differentiableAt (by simp)).hasFDerivAt
  have ev : ∀ X i j, dX ξ X i j = fderiv ℂ (R i j) (ent 1) fun a b => X a b := fun X i j => by
    have c := ((df i j).restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) (by simpa using ent_deriv 1 X) (by simp [expG_zero])
    refine (h.has X i j).unique (c.congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_)
    · simp only [Function.comp, one_mul, r2]
    · simp [one_mul]
  refine ⟨{ toFun := dX ξ, map_add' := fun X Y => ?_, map_smul' := fun c X => ?_ }, fun _ => rfl⟩
  · ext i j
    simp only [Matrix.add_apply, ev]
    exact map_add (fderiv ℂ (R i j) (ent 1)) _ _
  · ext i j
    simp only [Matrix.smul_apply, ev, RingHom.id_apply]
    exact map_smul (fderiv ℂ (R i j) (ent 1)) c _
theorem hasDerivAt_mul_mul_entry {m : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℂ} {M' : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) 0) (A B : Matrix (Fin d) (Fin d) ℂ) (i j) :
    HasDerivAt (fun t => (A * M t * B) i j) ((A * M' * B) i j) 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun a _ => ((h a b).const_mul _).mul_const _
theorem conj_dX_eq_dX_conj (h : Alg ξ) (g : GL (Fin n) ℂ) (X) : ξ g * dX ξ X * ξ g⁻¹ = dX ξ (g.val * X * (g⁻¹).val) := by
  ext i j
  refine (hasDerivAt_mul_mul_entry (m := 0) (M := fun t => ξ (matrixExpGL X t)) (M' := dX ξ X) (h.has X) (ξ g) (ξ g⁻¹) i j).unique ?_
  have := h.has (g.val * X * (g⁻¹).val) i j
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [expG_conj, map_mul]
theorem map_one_of_alg (h : Alg ξ) : ξ 1 = 1 := map_one ξ
theorem lD_matrixCoeff_eq_mul_dX (h : Alg ξ) (X g i j) : lD X (fun g => ξ g i j) g = (ξ g * dX ξ X) i j := by
  refine lD_eq_of_hasDerivAt ?_
  simp only [map_mul, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun a _ => (h.has X a j).const_mul _
theorem lie_dX_commutator (h : Alg ξ) (X Y) : dX ξ (X * Y - Y * X) = dX ξ X * dX ξ Y - dX ξ Y * dX ξ X := by
  ext i j
  have b := congrFun (lieDeriv_bracket (h.sm i j) X Y) 1
  have e : ∀ X Y, lD X (lD Y fun g => ξ g i j) 1 = (dX ξ X * dX ξ Y) i j := fun X Y => by
    have : lD Y (fun g => ξ g i j) = fun g => ∑ a, ξ g i a * dX ξ Y a j := funext fun g => by
      rw [lD_matrixCoeff_eq_mul_dX h, Matrix.mul_apply]
    rw [this]
    refine lD_eq_of_hasDerivAt ?_
    simp only [one_mul, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun a _ => (h.has X i a).mul_const _
  simp only [Pi.add_apply, e, lD_matrixCoeff_eq_mul_dX h, map_one, Matrix.one_mul] at b
  simp only [Matrix.sub_apply, b]; ring
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
section op
variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B]
def OppositeTranspose (M : Matrix ι ι B) : Matrix ι ι Bᵐᵒᵖ := Mᵀ.map MulOpposite.op
theorem Ps_mul (M N : Matrix ι ι B) : OppositeTranspose (M * N) = OppositeTranspose N * OppositeTranspose M := by
  ext a b
  simp only [OppositeTranspose, Matrix.map_apply, transpose_apply, Matrix.mul_apply, MulOpposite.op_mul]
  exact map_sum MulOpposite.opAddEquiv _ _
theorem Ps_one : OppositeTranspose (1 : Matrix ι ι B) = 1 := by
  ext a b
  by_cases e : a = b <;> simp [OppositeTranspose, Matrix.one_apply, e, eq_comm]
theorem Ps_pow (M : Matrix ι ι B) (k : ℕ) : OppositeTranspose (M ^ k) = OppositeTranspose M ^ k := by
  induction k with
  | zero => simp [Ps_one]
  | succ k ih => rw [pow_succ, Ps_mul, pow_succ', ih]
theorem Ps_tr (M : Matrix ι ι B) : (OppositeTranspose M).trace = MulOpposite.op M.trace := by
  simp only [OppositeTranspose, Matrix.trace, Matrix.diag, Matrix.map_apply, transpose_apply]
  exact (map_sum MulOpposite.opAddEquiv _ _).symm
end op
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
def MatrixUnitDerivativeMatrix (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ) := of fun a b => dX ξ (single a b 1)
theorem satisfiesGlRelations_matrixUnitDerivativeMatrix (h : Alg ξ) : SatisfiesGlRelations (MatrixUnitDerivativeMatrix ξ) := fun x y a b => by
  simp only [MatrixUnitDerivativeMatrix, of_apply, ← lie_dX_commutator h, single_commutator_single₂]
  obtain ⟨L, hL⟩ := h.lin
  simp only [← hL, map_sub]
  by_cases e : y = a <;> by_cases f : x = b <;> simp [e, f]
theorem dX_mulVec_highestWeight {a : Fin n → ℤ} {v : Fin d → ℂ} (h : Alg ξ)
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.BlockTriangular id) : dX ξ U *ᵥ v = (∑ c, (a c : ℂ) * U c c) • v := by
  have tr : ∀ t, (matrixExpGL U t).val.BlockTriangular id := fun t => by
    rw [expG_val]; exact BlockTriangular.exp (fun _ _ l => by simp [hU l])
  have e0 : ∀ c, HasDerivAt (fun t : ℝ => (matrixExpGL U t).val c c) (U c c) 0 := fun c => by
    simpa [expG_zero] using exp_deriv U 0 c c
  have e1 : ∀ c, HasDerivAt (fun t : ℝ => (matrixExpGL U t).val c c ^ a c) ((a c : ℂ) * U c c) 0 := fun c => by
    have z := hasDerivAt_zpow (a c) (1 : ℂ) (.inl one_ne_zero)
    have z' := HasDerivAt.scomp_of_eq (𝕜 := ℝ) (𝕜' := ℂ) (h := fun t : ℝ => (matrixExpGL U t).val c c) (x := 0) (y := 1) z (e0 c) (by simp [expG_zero])
    exact z'.congr_deriv (by simp [mul_comm])
  have p := HasDerivAt.fun_finsetProd (u := Finset.univ) fun c _ => e1 c
  funext i
  have l : HasDerivAt (fun t : ℝ => (ξ (matrixExpGL U t) *ᵥ v) i) ((dX ξ U *ᵥ v) i) 0 := by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun c _ => (h.has U i c).mul_const _
  refine l.unique ((p.mul_const (v i)).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_)
  · simp only [hv _ (tr t), Pi.smul_apply, smul_eq_mul]
  · simp [expG_zero, Pi.smul_apply, Matrix.one_apply]
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
section op
variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B] {F : Matrix ι ι B}
theorem Ps_neg (F : Matrix ι ι B) (x y) : OppositeTranspose (-Fᵀ) x y = MulOpposite.op (-F x y) := by simp [OppositeTranspose]
theorem Ps_ap (F : Matrix ι ι B) (x y) : OppositeTranspose F x y = MulOpposite.op (F y x) := rfl
theorem satisfiesGlRelations_oppositeTranspose_neg_transpose (h : SatisfiesGlRelations F) : SatisfiesGlRelations (OppositeTranspose (-Fᵀ)) := fun x y a b => by
  apply MulOpposite.unop_injective
  have H := h x y a b
  simp only [Ps_neg, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg, apply_ite MulOpposite.unop,
    MulOpposite.unop_zero]
  rw [show F a b * F x y - F x y * F a b = -(F x y * F a b - F a b * F x y) by abel, H]
  split_ifs <;> abel
theorem satisfiesGlRelations_oppositeTranspose (h : SatisfiesGlRelations F) : SatisfiesGlRelations (OppositeTranspose F) := fun x y a b => by
  apply MulOpposite.unop_injective
  have H := h b a y x
  simp only [Ps_ap, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op, apply_ite MulOpposite.unop,
    MulOpposite.unop_zero]
  rw [H]
  simp only [eq_comm (a := a) (b := y), eq_comm (a := b) (b := x)]
theorem satisfiesGlRelations_submatrix (h : SatisfiesGlRelations F) (e : ι ≃ ι) : SatisfiesGlRelations (F.submatrix e e) := fun x y a b => by
  simpa [e.injective.eq_iff] using h (e x) (e y) (e a) (e b)
theorem tr_sub (M : Matrix ι ι B) (e : ι ≃ ι) (k : ℕ) : ((M.submatrix e e) ^ k).trace = (M ^ k).trace := by
  have : ∀ k, (M.submatrix e e) ^ k = (M ^ k).submatrix e e := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact e.sum_comp fun a => (M ^ k) a a
end op
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
def opMulVecLinear (v : Fin d → ℂ) : (Matrix (Fin d) (Fin d) ℂ)ᵐᵒᵖ →ₗ[ℂ] (Fin d → ℂ) where
  toFun x := x.unop *ᵥ v
  map_add' x y := by simp [add_mulVec]
  map_smul' c x := by simp [smul_mulVec]
theorem opMulVecLinear_apply (v x) : opMulVecLinear (d := d) v x = x.unop *ᵥ v := rfl
theorem F_conj (h : Alg ξ) (g : GL (Fin n) ℂ) (a b) : ξ g * MatrixUnitDerivativeMatrix ξ a b * ξ g⁻¹ =
    ∑ c, ∑ e, (g.val c a * (g⁻¹).val b e) • MatrixUnitDerivativeMatrix ξ c e := by
  obtain ⟨L, hL⟩ := h.lin
  simp only [MatrixUnitDerivativeMatrix, of_apply]
  rw [conj_dX_eq_dX_conj h, single_conj]
  simp only [← hL, map_sum, map_smul]
theorem schur {T : Matrix (Fin d) (Fin d) ℂ} (hI : WeilDeligneTheory.Irred ξ) (hc : ∀ g, ξ g * T = T * ξ g) {v : Fin d → ℂ} (v0 : v ≠ 0)
    {p : ℂ} (hv : T *ᵥ v = p • v) : T = p • 1 := by
  have := hI.2 (LinearMap.ker (T.mulVecLin - p • LinearMap.id)) (fun g u hu => ?_)
  · rcases this with e | e
    · have : v ∈ LinearMap.ker (T.mulVecLin - p • LinearMap.id) := by simp [sub_eq_zero, hv]
      rw [e] at this
      exact absurd ((Submodule.mem_bot ℂ).1 this) v0
    · ext i j
      have m : Pi.single j 1 ∈ LinearMap.ker (T.mulVecLin - p • LinearMap.id) := e ▸ Submodule.mem_top
      have hj : T *ᵥ Pi.single j 1 = p • Pi.single j 1 := by simpa [sub_eq_zero] using m
      have := congrFun hj i
      simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  · have hu' : T *ᵥ u = p • u := by simpa [sub_eq_zero] using hu
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hu', mulVec_smul]
theorem cm_of {T : Matrix (Fin d) (Fin d) ℂ} (g : GL (Fin n) ℂ) (h : ξ g * T * ξ g⁻¹ = T) : ξ g * T = T * ξ g := by
  calc ξ g * T = ξ g * T * (ξ g⁻¹ * ξ g) := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = _ := by rw [← mul_assoc, h]
theorem gt {g : GL (Fin n) ℂ} : ξ g * ξ g⁻¹ = 1 ∧ ξ g⁻¹ * ξ g = 1 := ⟨by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
theorem self_cm (h : Alg ξ) (m) (g : GL (Fin n) ℂ) : ξ g * ((MatrixUnitDerivativeMatrix ξ) ^ m).trace = ((MatrixUnitDerivativeMatrix ξ) ^ m).trace * ξ g := by
  refine cm_of g ?_
  have := conj_trace_pow_eq (R := ξ g) (R' := ξ g⁻¹) gt.2 (E := MatrixUnitDerivativeMatrix ξ) (F := of fun a b => ∑ c, ∑ e, (g.val c a * (g⁻¹).val b e) • MatrixUnitDerivativeMatrix ξ c e)
    (fun a b => F_conj h g a b) gt.1 m
  rwa [tr_conj g.val (g⁻¹).val gu.1 gu.2 (E := MatrixUnitDerivativeMatrix ξ) (F := of fun a b => ∑ c, ∑ e, (g.val c a * (g⁻¹).val b e) • MatrixUnitDerivativeMatrix ξ c e) (fun a b => rfl)] at this
theorem dual_cm (h : Alg ξ) (m) (g : GL (Fin n) ℂ) : ξ g * ((-(MatrixUnitDerivativeMatrix ξ)ᵀ) ^ m).trace = ((-(MatrixUnitDerivativeMatrix ξ)ᵀ) ^ m).trace * ξ g := by
  refine cm_of g ?_
  have := conj_trace_pow_eq (R := ξ g) (R' := ξ g⁻¹) gt.2 (E := -(MatrixUnitDerivativeMatrix ξ)ᵀ)
    (F := of fun a b => ∑ c, ∑ e, ((g⁻¹).valᵀ c a * g.valᵀ b e) • (-(MatrixUnitDerivativeMatrix ξ)ᵀ) c e) (fun a b => by
      simp only [Matrix.neg_apply, transpose_apply, mul_neg, neg_mul, of_apply, F_conj h g b a, smul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by rw [mul_comm]) gt.1 m
  rwa [tr_conj (g⁻¹).valᵀ g.valᵀ (by rw [← transpose_mul, gu.1, transpose_one]) (by rw [← transpose_mul, gu.2, transpose_one])
    (E := -(MatrixUnitDerivativeMatrix ξ)ᵀ) (F := of fun a b => ∑ c, ∑ e, ((g⁻¹).valᵀ c a * g.valᵀ b e) • (-(MatrixUnitDerivativeMatrix ξ)ᵀ) c e) (fun a b => rfl)] at this
variable {a : Fin n → ℤ} {v : Fin d → ℂ}
theorem matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt (h : Alg ξ) (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    {x y : Fin n} (e : x < y) : MatrixUnitDerivativeMatrix ξ x y *ᵥ v = 0 := by
  rw [MatrixUnitDerivativeMatrix, of_apply, dX_mulVec_highestWeight h hv (tri_off e 1), Finset.sum_eq_zero, zero_smul]
  intro c _
  have : ¬(x = c ∧ y = c) := fun q => e.ne (q.1.trans q.2.symm)
  simp [single_apply, this]
theorem Fm_diag_mulVec_highestWeightVector (h : Alg ξ) (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (x : Fin n) : MatrixUnitDerivativeMatrix ξ x x *ᵥ v = (a x : ℂ) • v := by
  rw [MatrixUnitDerivativeMatrix, of_apply, dX_mulVec_highestWeight h hv (blockTriangular_single_diag x 1)]
  congr 1
  rw [Finset.sum_eq_single x] <;> simp +contextual [single_apply, eq_comm]
theorem pp_comp_equiv {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) (lam : ι → ℂ) (k) : UnitaryWhittaker.pp (fun i => lam (e i)) k = UnitaryWhittaker.pp lam k := by
  unfold UnitaryWhittaker.pp
  congr 2
  exact Equiv.prod_comp e fun i => (1 - PowerSeries.C (lam i + ((Fintype.card ι : ℂ) + 1) / 2) * PowerSeries.X) *
    PowerSeries.mk fun j => (lam i + ((Fintype.card ι : ℂ) - 1) / 2) ^ j
theorem val_dual (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m) : ((-(MatrixUnitDerivativeMatrix ξ)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i)) m • 1 := by
  obtain ⟨hA, hI, v, v0, hv⟩ := h
  have := highestWeight_trace_pow_eq_pp_smul (satisfiesGlRelations_oppositeTranspose_neg_transpose (satisfiesGlRelations_matrixUnitDerivativeMatrix hA)) (opMulVecLinear v) (fun i => -(a i : ℂ)) (fun x y q e => ?_) (fun x q => ?_) m 1
  · rw [mul_one, ← Ps_pow, Ps_tr, opMulVecLinear_apply, MulOpposite.unop_op, show (fun i => -(a i : ℂ) - rhoB n i) = fun i => -((a i : ℂ) + rhoB n i) from
      funext fun i => by ring] at this
    exact schur hI (dual_cm hA m) v0 (by simpa [opMulVecLinear_apply] using this)
  · rw [opMulVecLinear_apply, Ps_neg, MulOpposite.unop_mul, MulOpposite.unop_op, ← mulVec_mulVec, neg_mulVec, matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt hA hv e]; simp
  · rw [opMulVecLinear_apply, opMulVecLinear_apply, Ps_neg, MulOpposite.unop_mul, MulOpposite.unop_op, ← mulVec_mulVec, neg_mulVec, Fm_diag_mulVec_highestWeightVector hA hv x]
    simp [mulVec_smul, mulVec_neg]
theorem val_self (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m) : ((MatrixUnitDerivativeMatrix ξ) ^ m).trace = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) m • 1 := by
  obtain ⟨hA, hI, v, v0, hv⟩ := h
  have := highestWeight_trace_pow_eq_pp_smul (satisfiesGlRelations_submatrix (satisfiesGlRelations_oppositeTranspose (satisfiesGlRelations_matrixUnitDerivativeMatrix hA)) Fin.revPerm) (opMulVecLinear v) (fun i => (a (Fin.rev i) : ℂ)) (fun x y q e => ?_) (fun x q => ?_) m 1
  · rw [mul_one, tr_sub, ← Ps_pow, Ps_tr, opMulVecLinear_apply, MulOpposite.unop_op] at this
    have e : UnitaryWhittaker.pp (fun i => (a (Fin.rev i) : ℂ) - rhoB n i) m = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) m := by
      rw [← pp_comp_equiv Fin.revPerm (fun i => (a i : ℂ) + rhoB n i)]
      congr 1
      funext i
      have c : (((Fin.rev i : Fin n) : ℕ) : ℂ) + (i : ℕ) + 1 = n := by
        have : ((Fin.rev i : Fin n) : ℕ) + i + 1 = n := by have := i.2; simp only [Fin.val_rev]; omega
        exact_mod_cast this
      simp only [rhoB, Fin.revPerm_apply]
      linear_combination c
    rw [e] at this
    exact schur hI (self_cm hA m) v0 (by simpa [opMulVecLinear_apply] using this)
  · simp only [opMulVecLinear_apply, submatrix_apply, Fin.revPerm_apply, Ps_ap, MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [← mulVec_mulVec, matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt hA hv (Fin.rev_lt_rev.2 e)]; simp
  · simp only [opMulVecLinear_apply, submatrix_apply, Fin.revPerm_apply, Ps_ap, MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [← mulVec_mulVec, Fm_diag_mulVec_highestWeightVector hA hv]
    simp [mulVec_smul]
end UnitaryBaseChange.Wt
end
end
