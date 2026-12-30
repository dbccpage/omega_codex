import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base
open scoped Matrix.Norms.Operator
namespace Same
variable {k : Type} [Field k] [NumberField k] {n m : ℕ} (S : Finset (Pl k))

def tp (P Q : G k m → ℂ) (g : G k m) : ℂ := P g * Q (off S g)
def DependsOnlyOnPlaces (P : G k m → ℂ) : Prop := ∀ g x, P (g * off S x) = P g
variable {S} {T : Finset (Pl k)} {μ : G k m →₀ ℂ} {P : G k m → ℂ}
lemma act_placeProduct (hT : T ⊆ S) (h : ∀ y ∈ μ.support, IsTrivialOffPlaces T y) (P Q : G k m → ℂ) : act μ (tp S P Q) = tp S (act μ P) Q := funext fun g => by
  simp only [act, tp, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [map_mul, off_on S hT (h y hy), mul_one, mul_assoc]
lemma dependsOnlyOnPlaces_act (hT : T ⊆ S) (h : ∀ y ∈ μ.support, IsTrivialOffPlaces T y) (hP : DependsOnlyOnPlaces S P) : DependsOnlyOnPlaces S (act μ P) := fun g x =>
  Finset.sum_congr rfl fun y hy => by
    show _ * P _ = _ * P _
    rw [mul_assoc, ← (comm_off S hT (h y hy) x).eq, ← mul_assoc, hP]
lemma convolutionOff_placeProduct [AdeleTopologyProperties k] (hP : DependsOnlyOnPlaces S P) (κ Q : G k m → ℂ) : opD S κ (tp S P Q) = tp S P (opD S κ Q) := funext fun g => by
  simp only [opD, cv, tp, hP _ _, map_mul, off_off, ← integral_const_mul]
  congr 1; funext y; ring
lemma adjointConvolutionOff_placeProduct [AdeleTopologyProperties k] (hP : DependsOnlyOnPlaces S P) (κ Q : G k m → ℂ) : opS S κ (tp S P Q) = tp S P (opS S κ Q) := funext fun g => by
  simp only [opS, cv, tp, ← map_inv, hP _ _, map_mul, off_off, ← integral_const_mul]
  congr 1; funext y; ring
lemma converseOperator_placeProduct [AdeleTopologyProperties k] {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε) (κ Q : G k m → ℂ) (hP : DependsOnlyOnPlaces D.S P) :
    X.T κ (tp D.S P Q) = tp D.S (act X.μ P) (opD D.S X.β (opS D.S κ Q)) := by
  rw [ConverseChoices.T, adjointConvolutionOff_placeProduct hP, act_placeProduct D.sets.1 X.loc.on.1, convolutionOff_placeProduct (dependsOnlyOnPlaces_act D.sets.1 X.loc.on.1 hP)]
lemma exists_ne_zero_of_convolution_ne_zero₄ {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {κ : Y → ℂ} {j : Y → G k m} {f : G k m → ℂ} {g : G k m} (h : cv ν κ j f g ≠ 0) :
    ∃ x, κ x ≠ 0 ∧ f (g * j x) ≠ 0 := by
  by_contra c
  refine h ((integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _))
  by_contra e
  exact c ⟨x, mul_ne_zero_iff.1 e⟩
lemma act_ne {f : G k m → ℂ} {g : G k m} (h : act μ f g ≠ 0) : ∃ y ∈ μ.support, f (g * y) ≠ 0 := by
  obtain ⟨y, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, a, right_ne_zero_of_mul b⟩

lemma logNormDet_mul_eq (g h : G k m) : lnd (g * h) = lnd g + lnd h := (reduction_theory_aux_two k m).lnd.2.1 g h
lemma logNormDet_one : lnd (1 : G k m) = 0 := by simpa using (reduction_theory_aux_two k m).lnd.2.2 1
lemma logNormDet_inv (g : G k m) : lnd g⁻¹ = -lnd g := by have := logNormDet_mul_eq g⁻¹ g; rw [inv_mul_cancel, logNormDet_one] at this; linarith
lemma norm_det_maximalCompact₃ {v : Pl k} {x : AdicGeneralLinear v m} (h : x ∈ KO v m) : ‖x.val.det‖ = 1 := by
  have l (x : AdicGeneralLinear v m) (h : x ∈ KO v m) : ‖x.val.det‖ ≤ 1 := by
    obtain ⟨y, rfl⟩ := h
    have : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype y).val.det = (v.adicCompletionIntegers k).subtype y.val.det :=
      ((v.adicCompletionIntegers k).subtype.map_det y.val).symm
    rw [this]; exact ((adelic_analysis_basis_statement k).nrm v _).1.2 (Subtype.prop _)
  have e : ‖x.val.det‖ * ‖(x⁻¹).val.det‖ = 1 := by rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have := l x h; have := l _ (inv_mem h)
  nlinarith [norm_nonneg x.val.det, norm_nonneg (x⁻¹).val.det]
lemma logNormDet_off_of_mem_maximalCompact {y : G k m} (h : ∀ v ∈ S, gv v y ∈ KO v m) : lnd (off S y) = lnd y := by
  obtain ⟨o, p⟩ := on_part S y
  have k1 := (near_one.1 (near_of_on S o ((mem_integralAtPlacesSubgroup S).2 fun v hv => p v hv ▸ h v hv))).2
  have := (adelic_analysis_logarithm_statement k).fin (GeneralLinearGroup.det (y * (off S y)⁻¹)) ∅
    (((pinf.map_det _).trans (congrArg (·.val.det) o.1)).trans (by simp)) fun v _ => (congrArg _ (det_localComponent v _).symm).trans (norm_det_maximalCompact₃ (k1 v))
  have e := logNormDet_mul_eq y (off S y)⁻¹
  rw [logNormDet_inv, lnd, this] at e
  simp at e; linarith
lemma logNormDet_scalarMatrix_eq_mul (z : (Ad k)ˣ) : lnd (blockScalarDiagonal m z : G k m) = m * ln z := GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ _) z

def Bd (C : ℝ) (g : G k m) : Prop := ‖(glInfiniteComponent g).val‖ ≤ C ∧ ∀ v a b, ‖(gv v g).val a b‖ ≤ 1
lemma Bd.mul {C C' : ℝ} {g h : G k m} (a : Bd C g) (b : Bd C' h) : Bd (C * C') (g * h) := by
  refine ⟨?_, fun v i j => ?_⟩
  · rw [map_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul a.1 b.1 (norm_nonneg _) ((norm_nonneg _).trans a.1))
  · rw [map_mul, Units.val_mul, mul_apply, ((adelic_analysis_basis_statement k).nrm v _).1]
    exact sum_mem fun l _ => mul_mem (((adelic_analysis_basis_statement k).nrm v _).1.1 (a.2 v _ _)) (((adelic_analysis_basis_statement k).nrm v _).1.1 (b.2 v _ _))
lemma Bd.box {C : ℝ} {g : G k m} (h : Bd C g) (a b) : g.val a b ∈ box C := by
  refine ⟨le_trans ?_ h.1, fun v => h.2 v a b⟩
  rw [linfty_opNorm_def]
  exact NNReal.coe_le_coe.2 ((Finset.single_le_sum (f := fun j => ‖(glInfiniteComponent g).val a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖(glInfiniteComponent g).val i j‖₊) (Finset.mem_univ a)))
lemma Bd.off {C : ℝ} {g : G k m} (h : Bd C g) : Bd C (off S g) := ⟨infiniteComponent_off S g ▸ h.1, fun v a b => by
  rw [localComponent_off]; split_ifs
  · rw [Units.val_one, one_apply]; split_ifs <;> simp
  · exact h.2 v a b⟩
lemma one_le : ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ ≤ 1 := by
  rw [← diagonal_one, linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
lemma inf_le {x : GL (Fin m) (EE k)} {ε : ℝ} (h : ‖x.val - 1‖ ≤ ε) (hε : ε ≤ 1 / 2) : ‖x.val‖ ≤ 2 ∧ ‖(x⁻¹).val‖ ≤ 2 := by
  have o := one_le (k := k) (m := m)
  have a := norm_sub_norm_le x.val 1
  have e : (x⁻¹).val = 1 - (x⁻¹).val * (x.val - 1) := by rw [mul_sub, Units.inv_mul]; simp
  have b := e.symm ▸ norm_sub_le 1 ((x⁻¹).val * (x.val - 1))
  have c := norm_mul_le (x⁻¹).val (x.val - 1)
  exact ⟨by linarith, by nlinarith [norm_nonneg (x⁻¹).val]⟩
lemma near_bd {y : G k m} {ε : ℝ} (h : Near Set.univ ε 1 y) (hε : ε ≤ 1 / 2) : Bd 2 y ∧ Bd 2 y⁻¹ :=
  ⟨⟨(inf_le h.1 hε).1, fun v a b => (((adelicAnalysis_aux_three_holds k m).ko v _).1 (h.2.2 v).1 a b).1⟩,
    map_inv glInfiniteComponent y ▸ (inf_le h.1 hε).2, fun v a b => (((adelicAnalysis_aux_three_holds k m).ko v _).1 (h.2.2 v).1 a b).2⟩
lemma mem_boundedSet_two_of_near {y : G k m} {ε : ℝ} (h : Near Set.univ ε 1 y) (hε : ε ≤ 1 / 2) : y ∈ BoundedEntriesSet₂ 2 :=
  fun a b => ⟨(near_bd h hε).1.box a b, (near_bd h hε).2.box a b⟩
lemma small [AdeleTopologyProperties k] {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε) : ε ≤ 1 / 8 := by
  have := X.small; nlinarith [mul_nonneg m.cast_nonneg this.1.le]

section
variable {R : Type} [CommRing R] {y y' : GL (Fin m) R}
lemma uni_mul (h : Uni y) (h' : Uni y') : Uni (y * y') :=
  have M := reductionTheory_matrix_holds R m; (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
lemma uni_inv (h : Uni y) : Uni y⁻¹ := have M := reductionTheory_matrix_holds R m; (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 h))
lemma uni_map {R' : Type} [CommRing R'] (f : R →+* R') (h : Uni y) : Uni (GeneralLinearGroup.map f y) :=
  have M := reductionTheory_matrix_holds R m; ((reductionTheory_matrix_holds R' m).z0 _).1.2 (((M.map R' f).2.2.2 y).2.2.1 0 ((M.z0 _).1.1 h))
lemma lastRow_unipotent_mul_of_pos (hm : 0 < m) (h : Uni y) (g : GL (Fin m) R) : lastRow₄ (y * g) = lastRow₄ g := by
  have M := reductionTheory_matrix_holds R m
  rw [M.lrow, ((M.z0 y).2.2.2.2.2.1 hm).1 fun a b _ e => h a b e, ← M.lrow, one_mul]
lemma lastRow_eq_of_pos (hm : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val ⟨m - 1, by omega⟩ := by
  rw [lastRow₄, lastEntry, Finset.sum_eq_single ⟨m - 1, by omega⟩, if_pos (by simp; omega)]
  · intro b _ e; exact if_neg fun c => e (Fin.ext (by simp; omega))
  · simp
end
lemma whA_tp (hP : DependsOnlyOnPlaces S P) (hw : ∀ y g, Uni y → IsTrivialOffPlaces S y → P (y * g) = psi (sup 0 y) * P g) {Q : G k m → ℂ} (hQ : WhA Q) : WhA (tp S P Q) := fun y g hy => by
  have u := uni_off S hy
  have u' := uni_mul hy (uni_inv u)
  have e : off S (g⁻¹ * off S y * g) = g⁻¹ * off S y * g := off_eq S fun v hv => by simp [localComponent_off, hv]
  have e1 : y * g = y * (off S y)⁻¹ * (g * off S (g⁻¹ * off S y * g)) := by rw [e]; group
  have e2 := (reductionTheory_matrix_holds _ m).sup 0 _ _ u' u
  rw [inv_mul_cancel_right] at e2
  rw [tp, tp, map_mul, hQ _ _ u, e1, hw _ _ u' (on_part S y).1, hP, e2, (adelic_analysis_additive_character k).1]; ring
lemma whA_cv {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (κ : Y → ℂ) (j : Y → G k m) (h : WhA P) : WhA (cv ν κ j P) := fun y g hy => by
  simp only [cv, mul_assoc, h _ _ hy, ← integral_const_mul]
  congr 1; funext x; ring
lemma adelicWhittaker_act (h : WhA P) : WhA (act μ P) := fun y g hy => by
  simp only [act, Finsupp.sum, mul_assoc, h _ _ hy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Same
end GeneralLinearForms.Steinberg
