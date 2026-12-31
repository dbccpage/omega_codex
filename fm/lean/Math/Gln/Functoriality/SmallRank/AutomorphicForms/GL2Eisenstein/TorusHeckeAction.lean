import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Main
import Gln.Functoriality.SmallRank.PadicGroups.GL2.HeckeCosets
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev prodGL localComponentGL prodSubgroupPGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
namespace AdelicIwasawaDecomposition₂
section gen
variable {G A ι κ Gf V : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
theorem smooth_comp_mul_left₂ [NormedAddCommGroup V] [NormedSpace ℝ V] {L : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} {φ : G → V} (h : UnitaryBaseChange.IsLocallySmoothRestriction L φ) (a : G) : UnitaryBaseChange.IsLocallySmoothRestriction L fun x => φ (a * x) := fun x => by
  obtain ⟨F, hF, e⟩ := h (a * x)
  refine ⟨fun y => F (L.r a * y), hF.comp (contDiff_const.mul contDiff_id), ?_⟩
  filter_upwards [(continuous_const_mul a).continuousAt.eventually e] with y hy
  rw [hy, map_mul]
theorem form_leftTranslate (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (g : G × Gf) (hΓ : ∀ γ ∈ Γ, g * γ * g⁻¹ ∈ Γ) {c : Frm G Gf ι}
    (h : Form S Γ L c) : Form S Γ L (formLeftTranslation g c) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · have := h.1.eqK k hk (g * x)
    show complexify₂ (Lam (S.adp k)) *ᵥ c (g * (x.1 * k, x.2)) = c (g * x)
    have e : g * (x.1 * k, x.2) = ((g * x).1 * k, (g * x).2) := Prod.ext (mul_assoc _ _ _).symm rfl
    rw [e]; exact this
  · show c (g * (γ * x)) = c (g * x)
    have := h.1.inv _ (hΓ γ hγ) (g * x)
    rw [← this]; congr 1; group
  · have := h.1.lev u (g * x)
    show c (g * (x.1, x.2 * u)) = (L.χ u : ℂ) • c (g * x)
    have e : g * (x.1, x.2 * (u : Gf)) = ((g * x).1, (g * x).2 * u) := Prod.ext rfl (mul_assoc _ _ _).symm
    rw [e]; exact this
  · exact smooth_comp_mul_left₂ (h.2 (g.2 * y)) g.1
end gen
section ring
variable {R : Type} [CommRing R]
theorem val_diagUnit (s : Rˣ) : (dgU R s).val = Matrix.diagonal ![s.val, 1] := rfl
theorem commutator_diag_mem_unitriangularSubgroup (s : Rˣ) (q : GL (Fin 2) R) (h : q.val 1 0 = 0) : dgU R s * q * (dgU R s)⁻¹ * q⁻¹ ∈ UnitriangularSubgroup₂ R := by
  have hi : (dgU R s)⁻¹ = dgU R s⁻¹ := (map_inv (dgU R) s).symm
  have e1 := congrFun (congrFun q.mul_inv 1 ) 0
  have e2 := congrFun (congrFun q.mul_inv 1 ) 1
  have e3 := congrFun (congrFun q.mul_inv 0 ) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply_eq] at e1 e2 e3
  have e1' : q.val 1 1 * (q⁻¹).val 1 0 = 0 := by simpa using e1
  have hR : (q⁻¹).val 1 0 = 0 := by
    have := congrArg (· * (q⁻¹).val 1 1) e1'
    simp only [zero_mul] at this
    rw [mul_right_comm, e2, one_mul] at this
    exact this
  rw [hR, mul_zero, add_zero] at e3
  have hv : ∀ a b, (dgU R s * q * (dgU R s)⁻¹ * q⁻¹).val a b =
      ∑ c, (![s.val, 1] a * q.val a c * ![s⁻¹.val, 1] c) * (q⁻¹).val c b := by
    intro a b
    rw [hi, Units.val_mul, Units.val_mul, Units.val_mul, val_diagUnit, val_diagUnit, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hs : s.val * s⁻¹.val = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]; clear hv; generalize (q⁻¹).val = R' at *
    simp [Fin.sum_univ_two, h, hR]
  · rw [hv]; clear hv; generalize (q⁻¹).val = R' at *
    simp only [Fin.sum_univ_two, hR, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    linear_combination (q.val 0 0 * R' 0 0) * hs + e3
  · rw [hv]; clear hv; generalize (q⁻¹).val = R' at *
    simpa [Fin.sum_univ_two, h] using e2
end ring
section iwa
variable {F : Type} [Field F] [NumberField F]
theorem iwasawa_decomposition_finiteAdele (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : ∃ b, ∃ k ∈ prodGL (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)), b.val 1 0 = 0 ∧ g = b * k := by
  choose y y1 y2 using fun v => LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_integralGL_mul_upperTriangular (localComponentGL v g)
  let m : (∀ v, Matrix (Fin 2) (Fin 2) (Fv F v)) → Prop := fun y => ∀ v, SymplecticTransfer.IsIntegralMatrix₃ v (y v)
  let M : ∀ y, m y → Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fun y h a b => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => y v a b) (.of_forall fun v => h v a b)
  have e : M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).1) * M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).2) = 1 :=
    Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => by
      rw [← Matrix.map_apply (f := AutomorphicRepresentationsGL.ev v), ← Matrix.map_apply (f := AutomorphicRepresentationsGL.ev v), Matrix.map_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrFun (congrFun (y v).mul_inv a) b
  let k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨_, _, e, mul_eq_one_comm.1 e⟩
  have k3 : ∀ v, localComponentGL v k = y v := fun v => Units.ext rfl
  have hk : k ∈ prodGL (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) := Subgroup.mem_iInf.2 fun v => by
    show localComponentGL v k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
    rw [k3]; exact y1 v
  refine ⟨g * k, k⁻¹, inv_mem hk, AutomorphicRepresentationsGL.ext_ev fun v => ?_, by simp⟩
  have := y2 v (show (0 : Fin 2) < 1 by decide)
  rw [map_zero, ← this, ← k3 v, ← map_mul]
  rfl
end iwa
end AdelicIwasawaDecomposition₂
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
open LocallySymmetricDeRham.GLTwoLocalTorus
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem heckeT_apply (v : Pl E) (φ : GLTwoFiniteAdelic E → ℂ) (y : GLTwoFiniteAdelic E) : ArithmeticGroupCohomology.transl ℂ (heckeT v) φ y =
    ∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)),
      φ (y * localToFiniteAdelicHom v (Quotient.out h)) := by
  have hf := CyclicBaseChange.A.DistinguishedPeriods.orbit_fin (K := SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open (UnitaryTraceFormula.tk v 2 1)
  rw [heckeT, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, finsum_mem_eq_finite_toFinset_sum _ hf,
    LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ArithmeticGroupCohomology.transl_single, one_smul]
theorem upperUnipotent_mem_radical₂ (v : Pl E) (b : Fv E v) : SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (nUp v b).val := fun i j h => by
  fin_cases i <;> fin_cases j
  · rfl
  · simp at h
  · rfl
  · rfl
theorem rad_loc (v : Pl E) {wt : Fin 2 → ℤ} {x : GLv (Fin 2) v} (h : SymplecticTransfer.Rad wt x.val) : SymplecticTransfer.Rad wt (ArithmeticGroupCohomology.localToAdelicGL v x).val := fun a b hab =>
  AutomorphicRepresentationsGL.ext_ev fun w => by
    show (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL v x)).val a b = _
    by_cases e : w = v
    · subst e
      rw [cmp_loc, h a b hab]
      simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
    · rw [cmp_loc_ne e]
      simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
theorem sum_doubleCoset_eq_torus_translates (v : Pl E) (Ψ : GLv (Fin 2) v → ℂ) (hK : ∀ a, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), Ψ (a * k) = Ψ a)
    (hZ : ∀ a (j : ℤ), Ψ (a * zCen v ^ j) = Ψ a) (hN : ∀ b a, Ψ (nUp v b * a) = Ψ a) (c : Fv E v) (i j : ℤ) (a : GLv (Fin 2) v)
    (ha : a = nUp v c * UnitaryTraceFormula.tk v 2 1 ^ i * zCen v ^ j) :
    ∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)),
      Ψ (a * Quotient.out h) = (SymplecticTransfer.qv v : ℂ) * Ψ (UnitaryTraceFormula.tk v 2 1 * a) + Ψ ((UnitaryTraceFormula.tk v 2 1)⁻¹ * a) := by
  obtain ⟨R, hR, -, hS⟩ := sum_orb v
  rw [hS (fun h => Ψ (a * h)) fun g k hk => by rw [← mul_assoc, hK _ k hk]]
  generalize ht : UnitaryTraceFormula.tk v 2 1 = t at *
  have zc : ∀ g, zCen v ^ j * g = g * zCen v ^ j := fun g => (Commute.zpow_left (zCen_comm v g) j).eq
  have cj : ∀ b (m : ℤ), ∃ c, t ^ m * nUp v b = nUp v c * t ^ m := fun b m => by
    obtain ⟨c, h⟩ := conj_t v b m
    rw [ht] at h
    exact ⟨c, by rw [← h]; group⟩
  have key : ∀ m : ℤ, Ψ (t ^ m * a) = Ψ (t ^ (m + i)) := fun m => by
    obtain ⟨c', h⟩ := cj c m
    rw [ha, ← mul_assoc, hZ, ← mul_assoc, h, mul_assoc, hN, zpow_add]
  have e1 : ∀ b ∈ R, Ψ (a * heckeCosetRep v b) = Ψ (t * a) := fun b _ => by
    obtain ⟨c', h⟩ := cj b i
    have := key 1
    rw [zpow_one] at this
    rw [this, heckeCosetRep_eq, ht, ha, mul_assoc, zc, ← mul_assoc, hZ, mul_assoc, hN, ← mul_assoc, h, mul_assoc, hN, add_comm, zpow_add,
      zpow_one]
  have e2 : Ψ (a * dLow v) = Ψ (t⁻¹ * a) := by
    have := key (-1)
    rw [zpow_neg_one] at this
    have d : dLow v = t⁻¹ * zCen v ^ (1 : ℤ) := by
      rw [zpow_one, ← zCen_comm, ← dLow_t, ht, mul_inv_cancel_right]
    rw [this, d, ← mul_assoc, hZ, ha, mul_assoc, zc, ← mul_assoc, hZ, mul_assoc, hN, add_comm, zpow_add, zpow_neg_one]
  rw [Finset.sum_congr rfl e1, e2, Finset.sum_const, nsmul_eq_mul, ← hR]
  simp
theorem e0_homL_eq_locGL (v : Pl E) (y) : e0 E (1 + 1) (localToFiniteAdelicHom v y) = ArithmeticGroupCohomology.localToAdelicGL v y := ContinuousMulEquiv.apply_symm_apply _ _
theorem away (v : Pl E) (b : ArithmeticGroupCohomology.GLa E 2) (h : GLv (Fin 2) v) : Commute (b * (ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v b))⁻¹) (ArithmeticGroupCohomology.localToAdelicGL v h) :=
  comm_of fun w => by
    by_cases e : w = v
    · subst e; rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]; exact Commute.one_left _
    · rw [cmp_loc_ne e h]; exact Commute.one_right _
theorem comm_e0 {x y : GLTwoFiniteAdelic E} (h : Commute (e0 E (1 + 1) x) (e0 E (1 + 1) y)) : Commute x y :=
  (e0 E (1 + 1)).injective (by rw [map_mul, map_mul]; exact h)
theorem heckeT_mem {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {v : Pl E} (hv : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) :
    heckeT v ∈ (levelWithCentre J).hecke := by
  have hf := CyclicBaseChange.A.DistinguishedPeriods.orbit_fin (K := SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open (UnitaryTraceFormula.tk v 2 1)
  rw [heckeT, MiddleDegreeVanishing.QuotientMapOrbitPush.dbl_eq _ hf]
  refine MiddleDegreeVanishing.HeckeGeneratorAction.push_mem (K := (levelWithCentre J).K) (localToFiniteAdelicHom v) (fun k hk => lev_K (hv ▸ hk)) (fun x hx => ?_)
    (MiddleDegreeVanishing.QuotientMapOrbitPush.cosetRepresentativeSum_mem_hecke (MiddleDegreeVanishing.QuotientMapOrbitPush.orbit_stable _))
  obtain ⟨b, hb, e⟩ := (show projPGLTwo E x ∈ ArithmeticGroupCohomology.prodSubgroupPGL J from hx)
  obtain ⟨z, hz, e'⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff'.1 e
  have e2 : e0 E (1 + 1) x = b * z := e'.symm
  refine ⟨ArithmeticGroupCohomology.localComponentGL v b, hv ▸ (Subgroup.mem_iInf.1 hb v), fun h => comm_e0 ?_⟩
  have hc := Subgroup.mem_center_iff.1 hz
  rw [map_mul, map_inv, e0_homL_eq_locGL, e0_homL_eq_locGL, e2, mul_assoc, ← hc, ← mul_assoc]
  exact (away v b h).mul_left (hc _).symm
theorem aH_jI_unif_eq_homL_tk (v : Pl E) : aH E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = (1, localToFiniteAdelicHom v (UnitaryTraceFormula.tk v 2 1)) := by
  refine Prod.ext (funext fun i => map_one (dgU ℂ)) (congrArg (e0 E (1 + 1)).symm (gl_ext fun w => Units.ext ?_))
  show (Matrix.diagonal ![AutomorphicRepresentationsGL.upd v 1 (SymplecticTransfer.unif v).val, 1]).map (AutomorphicRepresentationsGL.ev w) = (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL v (UnitaryTraceFormula.tk v 2 1))).val
  by_cases e : w = v
  · subst e
    rw [cmp_loc, heckeElement_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [AutomorphicRepresentationsGL.ev_update_self]
  · rw [cmp_loc_ne e]
    ext i j; fin_cases i <;> fin_cases j <;> simp [AutomorphicRepresentationsGL.ev_update_ne e]
theorem upperUnipotent_mem_adelicUnipotent (v : Pl E) (b : Fv E v) : ((1, localToFiniteAdelicHom v (nUp v b)) : ArchimedeanTimesFiniteGL2 E) ∈ AdelicUnipotentSubgroup E := by
  refine ⟨one_mem _, ?_⟩
  show e0 E (1 + 1) (localToFiniteAdelicHom v (nUp v b)) ∈ UnitriangularSubgroup₂ _
  rw [e0_homL_eq_locGL]
  have := rad_loc v (upperUnipotent_mem_radical₂ v b)
  exact ⟨by simpa using this 1 0 (by simp), by simpa using this 0 0 (by simp), by simpa using this 1 1 (by simp)⟩
theorem heckeT_eq_smul_translate_add_translate (u : GLTwoHarmonicDatum E) (C : Cusps u.S u.Γ (KfTwo E) 1) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (v : Pl E)
    (hv : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) : heckeT v ∈ (levelWithCentre J).hecke ∧ ∀ c, Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c →
    heckeAction₂ (heckeT v) c = (SymplecticTransfer.qv v : ℂ) • formLeftTranslation (aH E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) c + formLeftTranslation (aH E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v))⁻¹) c := by
  refine ⟨heckeT_mem hv, fun c hc => funext fun x => funext fun P => ?_⟩
  have c1 : ∀ k, (levelWithCentre (E := E) J).χ k = 1 := fun _ => rfl
  have lev : ∀ k ∈ (levelWithCentre (E := E) J).K, ∀ y, c (x.1, y * k) = c (x.1, y) := fun k hk y => by
    simpa [c1] using hc.1.lev ⟨k, hk⟩ (x.1, y)
  obtain ⟨yv, hyv⟩ : ∃ yv, yv = ArithmeticGroupCohomology.localComponentGL v (e0 E (1 + 1) x.2) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = x.2 * (localToFiniteAdelicHom v yv)⁻¹ := ⟨_, rfl⟩
  have cm : ∀ h, Commute y' (localToFiniteAdelicHom v h) := fun h => comm_e0 (by
    rw [hy', map_mul, map_inv, e0_homL_eq_locGL, e0_homL_eq_locGL, hyv]; exact away v _ h)
  obtain ⟨b, i, j, κ, hκ, e⟩ := iwasawa_decomposition_gl_two v yv
  have hx : x.2 = y' * localToFiniteAdelicHom v (yv * κ⁻¹) * localToFiniteAdelicHom v κ := by rw [hy', mul_assoc, ← map_mul]; simp
  have L := sum_doubleCoset_eq_torus_translates v (fun a => c (x.1, y' * localToFiniteAdelicHom v a) P) (fun a k hk => by rw [map_mul, ← mul_assoc, lev _ (lev_K (hv ▸ hk))])
    (fun a j => by rw [map_mul, ← mul_assoc, lev _ (lev_Z fun g => (Commute.zpow_left (zCen_comm v g) j).eq)])
    (fun b a => by
      have := hc.1.inv _ (Subgroup.mem_sup_right (upperUnipotent_mem_adelicUnipotent v b)) (x.1, y' * localToFiniteAdelicHom v a)
      rw [map_mul, ← mul_assoc, (cm _).eq, mul_assoc, ← this]
      simp) b i j (yv * κ⁻¹) (by rw [e, mul_inv_cancel_right])
  have sub : (fun y => c (x.1, y) P) ∈ (levelWithCentre J).sub ℂ := fun k g => by
    simp [lev k.1 k.2, c1]
  have t1 : heckeAction₂ (heckeT v) c x P = ArithmeticGroupCohomology.transl ℂ (heckeT v) (fun y => c (x.1, y) P) x.2 := by
    generalize heckeT v = t
    induction t using MonoidAlgebra.induction_linear with
    | zero => simp [heckeAction₂]
    | add s t hs ht => simp only [heckeAction₂, map_add, LinearMap.add_apply, Pi.add_apply] at *; rw [hs, ht]
    | single g s => simp [heckeAction₂, ArithmeticGroupCohomology.transl_single]
  have t2 := (levelWithCentre J).transl_mem (heckeT_mem hv) sub ⟨_, lev_K (hv ▸ hκ)⟩ (y' * localToFiniteAdelicHom v (yv * κ⁻¹))
  have r : ∀ a, c ((1, localToFiniteAdelicHom v a) * x) = c (x.1, y' * localToFiniteAdelicHom v (a * (yv * κ⁻¹))) := fun a => by
    rw [← lev _ (lev_K (hv ▸ hκ)) (y' * _), map_mul, ← mul_assoc y', (cm a).eq, mul_assoc _ y', mul_assoc, ← hx]
    exact congrArg c (Prod.ext (one_mul _) rfl)
  rw [t1, hx, t2, c1, Units.val_one, one_smul, heckeT_apply]
  simp only [mul_assoc y', ← map_mul]
  rw [L, map_inv, aH_jI_unif_eq_homL_tk, Prod.inv_mk, inv_one, ← map_inv]
  simp only [formLeftTranslation, Pi.add_apply, Pi.smul_apply, LinearMap.funLeft_apply, r, smul_eq_mul]
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev prodGL localComponentGL prodSubgroupPGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
namespace HeckeBoundaryAction
open AdelicIwasawaDecomposition₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
abbrev twoSc : GL (Fin (1 + 1)) ℂ := GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero)
theorem gam_dec (u : GLTwoHarmonicDatum E) {x : ArchimedeanTimesFiniteGL2 E} (h : x ∈ u.Γ) : ∃ (γ : GL (Fin (1 + 1)) E) (k : ℤ),
    (∀ i, x.1 i = GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ * twoSc ^ k) ∧
      e0 E (1 + 1) x.2 = GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ := by
  obtain ⟨g, hg, hx⟩ := h
  have hx' : UnitaryTraceFormula.eH E 1 g = x := hx
  have hg' : g ∈ SimpleTraceFormula.Gam E (1 + 1) (Real.log 2) := hg
  clear hx hg
  subst hx'
  obtain ⟨γ, k, rfl⟩ := SimpleTraceFormula.BaseChangeClassIndex.dec u.d.hS (Nat.succ_pos _) (Real.log_pos one_lt_two) hg'
  refine ⟨γ, k, fun i => ?_, ?_⟩
  · rw [UnitaryTraceFormula.adelicEquiv_fst, Prod.fst_mul, map_mul, Pi.mul_apply, UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_rational, UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_scalar_two_zpow]
    simp only [Pi.one_apply, one_mul, inv_one, mul_one]
    rfl
  · rw [UnitaryTraceFormula.adelicEquiv_snd, ContinuousMulEquiv.apply_symm_apply, Prod.snd_mul, Prod.pow_snd]
    have : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin (1 + 1))).2 = 1 := map_one (GeneralLinearGroup.scalar _)
    rw [this, _root_.one_zpow, mul_one]; rfl
theorem rat_mem (u : GLTwoHarmonicDatum E) (γ : GL (Fin (1 + 1)) E) :
    ((fun i => GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ, (e0 E (1 + 1)).symm (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)) : ArchimedeanTimesFiniteGL2 E) ∈ u.Γ := by
  have e : UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ) = ((fun i => GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ, (e0 E (1 + 1)).symm (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)) : ArchimedeanTimesFiniteGL2 E) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rw [UnitaryTraceFormula.adelicEquiv_fst, UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_rational]
    simp only [Pi.one_apply, one_mul, inv_one, mul_one]
    rfl
  have m : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ SimpleTraceFormula.Gam E (1 + 1) (Real.log 2) := Subgroup.mem_sup_left ⟨γ, rfl⟩
  rw [← e]
  exact ⟨_, m, rfl⟩
theorem nonempty_complexPlace : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
def UpTri (x : ArchimedeanTimesFiniteGL2 E) : Prop := (∀ i, (x.1 i).val 1 0 = 0) ∧ (e0 E (1 + 1) x.2).val 1 0 = 0
theorem upperTriangular_of_mem_rationalBorel {u : GLTwoHarmonicDatum E} {C : Cusps u.S u.Γ (KfTwo E) 1} (hu : u.IsCuspGL2 C) {x : ArchimedeanTimesFiniteGL2 E} (h : x ∈ RationalBorelSubgroup₂ u C) : UpTri x := by
  have h1 : ∀ i, (x.1 i).val 1 0 = 0 := (hu.par _).1 h.2
  refine ⟨h1, ?_⟩
  obtain ⟨γ, k, a, b⟩ := gam_dec u h.1
  obtain ⟨i⟩ := nonempty_complexPlace (E := E)
  have h2 := h1 i
  rw [a i, ← map_zpow] at h2
  have h3 : γ.val 1 0 = 0 := by
    have h4 : ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val * Matrix.diagonal fun _ => ((Units.mk0 (2 : ℂ) two_ne_zero) ^ k : ℂˣ).val : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) 1 0 = 0 := h2
    rw [Matrix.mul_diagonal] at h4
    have := (mul_eq_zero.1 h4).resolve_right (Units.ne_zero _)
    exact (map_eq_zero_iff _ (AutomorphicRepresentationsGL.coE i).injective).1 this
  rw [b]
  show algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (γ.val 1 0) = 0
  rw [h3, map_zero]
theorem upperTriangular_of_mem_adelicUnipotent {x : ArchimedeanTimesFiniteGL2 E} (h : x ∈ AdelicUnipotentSubgroup E) : UpTri x :=
  ⟨fun i => ((Subgroup.mem_prod.1 h).1 i (Set.mem_univ i)).1, (Subgroup.mem_prod.1 h).2.1⟩
theorem commutator_torus_borel_mem_adelicUnipotent (s : AutomorphicRepresentationsGL.IdeleGroup₃ E) {x : ArchimedeanTimesFiniteGL2 E} (h : UpTri x) : aH E s * x * (aH E s)⁻¹ * x⁻¹ ∈ AdelicUnipotentSubgroup E := by
  refine Subgroup.mem_prod.2 ⟨fun i _ => commutator_diag_mem_unitriangularSubgroup (s.1.2 i) (x.1 i) (h.1 i), ?_⟩
  show e0 E (1 + 1) ((aH E s * x * (aH E s)⁻¹ * x⁻¹).2) ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have e : e0 E (1 + 1) ((aH E s * x * (aH E s)⁻¹ * x⁻¹).2) =
      dgU _ s.2 * e0 E (1 + 1) x.2 * (dgU _ s.2)⁻¹ * (e0 E (1 + 1) x.2)⁻¹ := by
    simp only [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv]
    rw [show (aH E s).2 = (e0 E (1 + 1)).symm (dgU _ s.2) from rfl, ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  exact commutator_diag_mem_unitriangularSubgroup _ _ h.2
theorem conj_torus_mem_rationalBorelAdelicUnipotent {u : GLTwoHarmonicDatum E} {C : Cusps u.S u.Γ (KfTwo E) 1} (hu : u.IsCuspGL2 C) (s : AutomorphicRepresentationsGL.IdeleGroup₃ E) {γ : ArchimedeanTimesFiniteGL2 E} (h : γ ∈ RationalBorelAdelicUnipotent u C) :
    aH E s * γ * (aH E s)⁻¹ ∈ RationalBorelAdelicUnipotent u C := by
  have : RationalBorelAdelicUnipotent u C ≤ (RationalBorelAdelicUnipotent u C).comap (MulAut.conj (aH E s)).toMonoidHom := sup_le
    (fun x hx => by
      have := commutator_torus_borel_mem_adelicUnipotent s (upperTriangular_of_mem_rationalBorel hu hx)
      have e : aH E s * x * (aH E s)⁻¹ = (aH E s * x * (aH E s)⁻¹ * x⁻¹) * x := by group
      show aH E s * x * (aH E s)⁻¹ ∈ RationalBorelAdelicUnipotent u C
      rw [e]
      exact mul_mem (Subgroup.mem_sup_right this) (Subgroup.mem_sup_left hx))
    (fun x hx => by
      have := commutator_torus_borel_mem_adelicUnipotent s (upperTriangular_of_mem_adelicUnipotent hx)
      have e : aH E s * x * (aH E s)⁻¹ = (aH E s * x * (aH E s)⁻¹ * x⁻¹) * x := by group
      show aH E s * x * (aH E s)⁻¹ ∈ RationalBorelAdelicUnipotent u C
      rw [e]
      exact Subgroup.mem_sup_right (mul_mem this hx))
  exact this h
theorem aH_rational_eq_map_dgU (t : Eˣ) : sg t = ((fun i => GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (dgU E t),
    (e0 E (1 + 1)).symm (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (dgU E t))) : ArchimedeanTimesFiniteGL2 E) := by
  refine Prod.ext (funext fun i => Units.ext ?_) ?_
  · show Matrix.diagonal ![((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2 i).val, 1] = (Matrix.diagonal ![t.val, 1]).map (AutomorphicRepresentationsGL.coE i)
    ext a b; fin_cases a <;> fin_cases b <;> simp [AutomorphicRepresentationsGL.principalIdele₂] <;> rfl
  · show (e0 E (1 + 1)).symm (dgU _ (AutomorphicRepresentationsGL.principalIdele₂ E t).2) = _
    congr 1
    refine Units.ext ?_
    show Matrix.diagonal ![(AutomorphicRepresentationsGL.principalIdele₂ E t).2.val, 1] = (Matrix.diagonal ![t.val, 1]).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    ext a b; fin_cases a <;> fin_cases b <;> simp [AutomorphicRepresentationsGL.principalIdele₂] <;> rfl
theorem auxElement_mem {u : GLTwoHarmonicDatum E} {C : Cusps u.S u.Γ (KfTwo E) 1} (hu : u.IsCuspGL2 C) (t : Eˣ) : sg t ∈ RationalBorelAdelicUnipotent u C := by
  refine Subgroup.mem_sup_left ⟨?_, ?_⟩
  · rw [aH_rational_eq_map_dgU]; exact rat_mem u _
  · refine (hu.par _).2 fun i => ?_
    rw [aH_rational_eq_map_dgU]
    show ((Matrix.diagonal ![t.val, 1]).map (AutomorphicRepresentationsGL.coE i)) 1 0 = 0
    simp
section unit
variable {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)}
def LevelNormalCore (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ where
  carrier := {s | ∀ k ∈ prodGL (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)), k⁻¹ * dgU _ s * k ∈ prodGL J}
  mul_mem' {a b} ha hb k hk := by
    have := mul_mem (ha k hk) (hb k hk)
    rw [map_mul]; convert this using 1; group
  one_mem' k hk := by simp [one_mem]
  inv_mem' {a} ha k hk := by
    have := inv_mem (ha k hk)
    rw [map_inv]; convert this using 1; group
theorem continuous_diagUnit : Continuous (dgU (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  refine Continuous.units_map _ (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [dgM] <;> first | exact continuous_id | exact continuous_const
theorem isOpen_levelNormalCore (hJ : IsLev J) : IsOpen (LevelNormalCore J : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hK0 : IsLev (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) := ⟨fun w => ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩, by simp⟩
  have hK := UnipotentInvariantForms.prodGL_cpt hK0
  have hO := ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ
  have hf : Continuous fun p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ × GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.2⁻¹ * dgU _ p.1 * p.2 :=
    (continuous_snd.inv.mul (continuous_diagUnit.comp continuous_fst)).mul continuous_snd
  have := hK.eventually_forall_of_forall_eventually (x₀ := (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ))
    (P := fun s k => k⁻¹ * dgU _ s * k ∈ prodGL J) fun k hk => by
      exact hf.continuousAt.eventually (hO.mem_nhds (by simp [one_mem]))
  filter_upwards [this] with s hs
  exact hs
theorem localComponent_diagUnit (w : Pl E) (s : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : localComponentGL w (dgU _ s) = dgU _ (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom s) := Units.ext (by
  show (Matrix.diagonal ![s.val, 1]).map (AutomorphicRepresentationsGL.ev w) = Matrix.diagonal ![AutomorphicRepresentationsGL.ev w s.val, 1]
  ext a b; fin_cases a <;> fin_cases b <;> simp)
theorem diagUnit_mem_integralGL2 {v : Pl E} {x : (Fv E v)ˣ} (hx : ‖x.val‖ = 1) : dgU _ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [val_diagUnit, hx]
  · simp [val_diagUnit, Matrix.det_diagonal, Fin.prod_univ_two, hx]
theorem localIdele_mem_levelNormalCore {v : Pl E} (hv : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {x : (Fv E v)ˣ} (hx : ‖x.val‖ = 1) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x).2 ∈ LevelNormalCore J := by
  intro k hk
  refine Subgroup.mem_iInf.2 fun w => ?_
  show localComponentGL w (k⁻¹ * dgU _ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x).2 * k) ∈ J w
  rw [map_mul, map_mul, map_inv, localComponent_diagUnit]
  have hkw : localComponentGL w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := Subgroup.mem_iInf.1 hk w
  by_cases e : w = v
  · subst e
    have : Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2 = x := Units.ext (AutomorphicRepresentationsGL.ev_update_self w 1 x.val)
    rw [this, hv]
    exact mul_mem (mul_mem (inv_mem hkw) (diagUnit_mem_integralGL2 hx)) hkw
  · have : Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x).2 = 1 := Units.ext ((AutomorphicRepresentationsGL.ev_update_ne e 1 x.val).trans (map_one (AutomorphicRepresentationsGL.ev w)))
    rw [this, map_one, mul_one, inv_mul_cancel]
    exact one_mem _
theorem leftTranslate_eq_self_of_mem_levelNormalCore {u : GLTwoHarmonicDatum E} {C : Cusps u.S u.Γ (KfTwo E) 1} {s : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ} (hs : s ∈ LevelNormalCore J) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι}
    (hc : Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c) : formLeftTranslation (aH E (1, s)) c = c := by
  funext x
  show c (aH E (1, s) * x) = c x
  obtain ⟨b, k, hk, hb, e⟩ := iwasawa_decomposition_finiteAdele (e0 E (1 + 1) x.2)
  have hn := commutator_diag_mem_unitriangularSubgroup s b hb
  have hw := hs k hk
  obtain ⟨n, hnd⟩ : ∃ n, n = dgU _ s * b * (dgU _ s)⁻¹ * b⁻¹ := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = k⁻¹ * dgU _ s * k := ⟨_, rfl⟩
  rw [← hnd] at hn
  rw [← hwd] at hw
  have key : dgU _ s * e0 E (1 + 1) x.2 = n * (e0 E (1 + 1) x.2 * w) := by rw [e, hnd, hwd]; group
  have a1 : aH E (1, s) * x = (1, (e0 E (1 + 1)).symm n) * (x.1, x.2 * (e0 E (1 + 1)).symm w) := by
    refine Prod.ext ?_ ?_
    · have a0 : (aH E (1, s)).1 = 1 := funext fun i => map_one (dgU ℂ)
      show (aH E (1, s)).1 * x.1 = (1 : GiTwo E) * x.1
      rw [a0]
    · refine (e0 E (1 + 1)).injective ?_
      show e0 E (1 + 1) ((e0 E (1 + 1)).symm (dgU _ s) * x.2) = e0 E (1 + 1) ((e0 E (1 + 1)).symm n * (x.2 * (e0 E (1 + 1)).symm w))
      simp only [map_mul, ContinuousMulEquiv.apply_symm_apply]
      exact key
  have m1 : ((1, (e0 E (1 + 1)).symm n) : ArchimedeanTimesFiniteGL2 E) ∈ RationalBorelAdelicUnipotent u C := Subgroup.mem_sup_right (Subgroup.mem_prod.2 ⟨one_mem _, by
    show e0 E (1 + 1) ((e0 E (1 + 1)).symm n) ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    rw [ContinuousMulEquiv.apply_symm_apply]; exact hn⟩)
  have m2 : (e0 E (1 + 1)).symm w ∈ (levelWithCentre J).K := ⟨w, hw, by
    show Matrix.ProjGenLinGroup.mk w = Matrix.ProjGenLinGroup.mk (e0 E (1 + 1) ((e0 E (1 + 1)).symm w))
    rw [ContinuousMulEquiv.apply_symm_apply]⟩
  rw [a1, hc.1.inv _ m1]
  have := hc.1.lev ⟨_, m2⟩ x
  rw [this]
  exact one_smul _ _
end unit
end HeckeBoundaryAction
theorem HeckeBoundaryAction.torusHeckeOnInvariantForms_proof : TorusHeckeOnInvariantForms := by
  intro E _ _ _ _ u C hu J hJ
  exact ⟨fun s c h => AdelicIwasawaDecomposition₂.form_leftTranslate _ _ _ _ (fun γ hγ => HeckeBoundaryAction.conj_torus_mem_rationalBorelAdelicUnipotent hu s hγ) h, HeckeBoundaryAction.auxElement_mem hu,
    ⟨HeckeBoundaryAction.LevelNormalCore J, HeckeBoundaryAction.isOpen_levelNormalCore hJ, fun s hs c hc => HeckeBoundaryAction.leftTranslate_eq_self_of_mem_levelNormalCore hs hc, fun v hv x hx => HeckeBoundaryAction.localIdele_mem_levelNormalCore hv hx⟩,
    fun v hv => heckeT_eq_smul_translate_add_translate u C v hv⟩
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
theorem torusHeckeOnInvariantForms_holds : TorusHeckeOnInvariantForms := HeckeBoundaryAction.torusHeckeOnInvariantForms_proof
theorem algH_holds : FiniteAlgebraicHeckeCharacters := IdeleClassRepresentatives.finiteAlgebraicHeckeCharacters_holds
end GLTwoDatum
end LocallySymmetricDeRham
end
