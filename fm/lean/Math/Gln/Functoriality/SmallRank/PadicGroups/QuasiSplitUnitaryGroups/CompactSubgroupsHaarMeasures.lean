import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem placeComponent_val (w : Ov v) (g : GL ι (SemilocalCompletion v)) : (gw w g).val = g.val.map (evO w) := rfl
theorem placeComponent_val_apply (w : Ov v) (g : GL ι (SemilocalCompletion v)) (i j) : (gw w g).val i j = evO w (g.val i j) := rfl
theorem placeComponent_det (w : Ov v) (g : GL ι (SemilocalCompletion v)) : (gw w g).val.det = evO w g.val.det := ((evO w).map_det _).symm
theorem continuous_semilocalGLComponent (w : Ov v) : Continuous (gw (ι := ι) w) := glMap_cont (continuous_semilocalEval w)
theorem semilocalGL_ext {g h : GL ι (SemilocalCompletion v)} (e : ∀ w, gw w g = gw w h) : g = h :=
  Units.ext (Matrix.ext fun i j => localAlgebra_ext fun w => by rw [← placeComponent_val_apply, e, placeComponent_val_apply])
def semilocalGLOfComponents (x : ∀ w : Ov v, GL ι (Fv E w.1)) : GL ι (SemilocalCompletion v) :=
  ⟨of fun i j => mkA fun w => (x w).val i j, of fun i j => mkA fun w => ((x w)⁻¹).val i j,
    Matrix.ext fun i j => localAlgebra_ext fun w => by
      have := congrFun (congrFun (x w).mul_inv i) j
      simpa [mul_apply, one_apply, apply_ite (evO w)] using this,
    Matrix.ext fun i j => localAlgebra_ext fun w => by
      have := congrFun (congrFun (x w).inv_mul i) j
      simpa [mul_apply, one_apply, apply_ite (evO w)] using this⟩
@[simp] theorem placeComponent_mkGL (x : ∀ w : Ov v, GL ι (Fv E w.1)) (w) : gw w (semilocalGLOfComponents x) = x w := Units.ext rfl
theorem continuous_semilocalGLOfComponents : Continuous (semilocalGLOfComponents : (∀ w : Ov v, GL ι (Fv E w.1)) → _) :=
  cont_gl (fun i j => continuous_semilocalCompletion_of_eval fun w => (gl_entry_cont i j).comp (continuous_apply w))
    fun i j => continuous_semilocalCompletion_of_eval fun w => (gl_inv_entry_cont i j).comp (continuous_apply w)
def glE (ι : Type) [Fintype ι] [DecidableEq ι] (v : V E) : GL ι (SemilocalCompletion v) ≃ₜ* ∀ w : Ov v, GL ι (Fv E w.1) where
  toFun g w := gw w g
  invFun := semilocalGLOfComponents
  left_inv g := semilocalGL_ext fun w => placeComponent_mkGL _ w
  right_inv x := funext fun w => placeComponent_mkGL x w
  map_mul' a b := funext fun w => map_mul _ a b
  continuous_toFun := continuous_pi continuous_semilocalGLComponent
  continuous_invFun := continuous_semilocalGLOfComponents
@[simp] theorem semilocalGLEquivPi_apply (g : GL ι (SemilocalCompletion v)) (w) : glE ι v g w = gw w g := rfl
theorem semilocalGLEquivPi_symm_apply (x) : (glE ι v).symm x = semilocalGLOfComponents x := rfl
theorem continuous_of_continuous_placeComponent {X : Type*} [TopologicalSpace X] {f : X → GL ι (SemilocalCompletion v)} (h : ∀ w, Continuous fun x => gw w (f x)) :
    Continuous f := by
  have := continuous_semilocalGLOfComponents.comp (continuous_pi h)
  rwa [show (semilocalGLOfComponents ∘ fun x w => gw w (f x)) = f from funext fun x => semilocalGL_ext fun w => placeComponent_mkGL _ w] at this
theorem unitriangular_iff_components {u : LocalSiegelLevi n v} : UniT u ↔ ∀ w, UniT (gw w u) :=
  ⟨fun h w => h.map _, fun h i j e => localAlgebra_ext fun w => by
    simpa [placeComponent_val_apply, one_apply, apply_ite (evO w)] using h w i j e⟩
def tU (μ : LocalCocharacter n v) (i : Fin n) : (SemilocalCompletion v)ˣ :=
  (MulEquiv.piUnits (M := fun w : Ov v => Fv E w.1)).symm fun w => unif w.1 ^ μ w i
theorem cocharacterTorusElement_eq_diagonal (μ : LocalCocharacter n v) : tA μ = dg (tU μ) := rfl
theorem semilocalEval_cocharacterUnit (μ : LocalCocharacter n v) (i w) : evO w (tU μ i).val = (unif w.1 ^ μ w i).val := rfl
theorem semilocalEval_cocharacterUnit_inv (μ : LocalCocharacter n v) (i w) : evO w ((tU μ i)⁻¹).val = ((unif w.1 ^ μ w i)⁻¹).val := rfl
theorem placeComponent_tA (μ : LocalCocharacter n v) (w) : gw w (tA μ) = tμ n w.1 (μ w) :=
  Units.ext (diagonal_map (d := fun i => (tU μ i).val) (map_zero (evO w)))
theorem cocharacterTorusElement_add (μ ν : LocalCocharacter n v) : tA (μ + ν) = tA μ * tA ν := semilocalGL_ext fun w => by simp [placeComponent_tA, tμ_add]
@[simp] theorem cocharacterTorusElement_zero : tA (0 : LocalCocharacter n v) = 1 := left_eq_mul.1 ((congrArg tA (add_zero 0).symm).trans (cocharacterTorusElement_add 0 0))
theorem cocharacterTorusElement_neg (μ : LocalCocharacter n v) : tA (-μ) = (tA μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← cocharacterTorusElement_add]; simp)
theorem mem_semilocalIntegralGL_iff {g : GL ι (SemilocalCompletion v)} : g ∈ SemilocalIntegralGL ι v ↔ ∀ w, gw w g ∈ IntegralGLSubgroup w.1 ι := by simp [SemilocalIntegralGL, Subgroup.mem_iInf]
theorem mem_KA' {g : GL ι (SemilocalCompletion v)} : g ∈ SemilocalIntegralGL ι v ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1 := by
  simp only [mem_semilocalIntegralGL_iff, mem_integralGLSubgroup, semilocalCompletion_norm_le_iff, ← map_inv]
  exact ⟨fun h => ⟨fun i j w => (h w).1 i j, fun i j w => (h w).2 i j⟩,
    fun h w => ⟨fun i j => h.1 i j w, fun i j => h.2 i j w⟩⟩
theorem isOpen_semilocalIntegralGL : IsOpen (SemilocalIntegralGL ι v : Set (GL ι (SemilocalCompletion v))) := by
  convert ((isOpen_semilocal_matrix_closedBall (v := v) one_pos).prod (isOpen_semilocal_matrix_closedBall one_pos)).preimage
    (gl_closedEmb (ι := ι)).continuous using 1
  ext g; exact mem_KA'
theorem isCompact_semilocalIntegralGL : IsCompact (SemilocalIntegralGL ι v : Set (GL ι (SemilocalCompletion v))) := by
  convert (gl_closedEmb (ι := ι)).isCompact_preimage
    ((isCompact_semilocal_matrix_closedBall (v := v) 1).prod (isCompact_semilocal_matrix_closedBall 1)) using 1
  ext g; exact mem_KA'
theorem mat_inv {A : Type} [CommRing A] [StarRing A] {S : Matrix ι ι A} (hS : S * S = 1) (g : UG S) :
    mat g⁻¹ = S * (mat g)ᴴ * S := Units.inv_eq_of_mul_eq_one_right (by
  have e : mat g * S * (mat g)ᴴ = S := g.2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, hS])
theorem one_int (i j : ι) : ‖(1 : Matrix ι ι (SemilocalCompletion v)) i j‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
theorem mem_semilocalIntegralGL_subgroupOf_unitary_iff {S : Matrix ι ι (SemilocalCompletion v)} (hS : S * S = 1) (h1 : ∀ i j, ‖S i j‖ ≤ 1) {g : UG S} :
    g ∈ (SemilocalIntegralGL ι v).subgroupOf _ ↔ ∀ i j, ‖mat g i j‖ ≤ 1 := by
  refine mem_KA'.trans ⟨And.left, fun h => ⟨h, fun i j => ?_⟩⟩
  have := norm_semilocal_matrix_mul_apply_le (by norm_num) zero_le_one (norm_semilocal_matrix_mul_apply_le zero_le_one zero_le_one h1
    (h := (mat g)ᴴ) fun i j => (norm_star _).trans_le (h j i)) h1 i j
  rw [← mat_inv hS, mul_one, mul_one] at this; exact this
theorem norm_evenHermitianMatrix_apply_le_one (i j) : ‖EvenFormMatrix n (SemilocalCompletion v) i j‖ ≤ 1 := by
  rcases i with i | i <;> rcases j with j | j <;> simp [EvenFormMatrix, one_int]
theorem norm_oddFormMatrix_apply_le_one (i j) : ‖OddFormMatrix n (SemilocalCompletion v) i j‖ ≤ 1 := by
  rcases i with i | i <;> rcases j with j | j <;> simp [OddFormMatrix, norm_evenHermitianMatrix_apply_le_one]
theorem mem_oddUnitaryIntegralPoints_iff {g : LocalOddUnitary n v} : g ∈ OddUnitaryIntegralPoints n v ↔ ∀ i j, ‖mat g i j‖ ≤ 1 := mem_semilocalIntegralGL_subgroupOf_unitary_iff oddFormMatrix_mul_self norm_oddFormMatrix_apply_le_one
theorem mem_evenUnitaryIntegralPoints_iff {g : LocalEvenUnitary n v} : g ∈ EvenUnitaryIntegralPoints n v ↔ ∀ i j, ‖mat g i j‖ ≤ 1 := mem_semilocalIntegralGL_subgroupOf_unitary_iff evenFormMatrix_mul_self norm_evenHermitianMatrix_apply_le_one
theorem isOpen_oddIntegralSubgroup : IsOpen (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) := isOpen_semilocalIntegralGL.preimage continuous_subtype_val
theorem isOpen_evenIntegralSubgroup : IsOpen (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)) := isOpen_semilocalIntegralGL.preimage continuous_subtype_val
theorem isCompact_oddIntegralSubgroup : IsCompact (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) := isClosedEmbedding_unitaryGroup_val.isCompact_preimage isCompact_semilocalIntegralGL
theorem isCompact_evenIntegralSubgroup : IsCompact (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)) := isClosedEmbedding_unitaryGroup_val.isCompact_preimage isCompact_semilocalIntegralGL
instance : CompactSpace (SemilocalIntegralGL ι v) := isCompact_iff_compactSpace.1 isCompact_semilocalIntegralGL
instance : CompactSpace (OddUnitaryIntegralPoints n v) := isCompact_iff_compactSpace.1 isCompact_oddIntegralSubgroup
instance : CompactSpace (EvenUnitaryIntegralPoints n v) := isCompact_iff_compactSpace.1 isCompact_evenIntegralSubgroup
def KGr (n : ℕ) (r : Ov v → ℝ) (hr : ∀ w, 0 ≤ r w) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | g ∈ OddUnitaryIntegralPoints n v ∧ ∀ a b w, ‖evO w ((mat g - 1) a b)‖ ≤ r w}
  one_mem' := ⟨one_mem _, fun a b w => by simpa [mat] using hr w⟩
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, fun a b w => by
    have e : mat (g * h) - 1 = (mat g - 1) * mat h + (mat h - 1) := by
      show mat g * mat h - 1 = _
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have := norm_mul_entry_le_nonarchimedean (g := (mat g - 1).map (evO w)) (h := (mat h).map (evO w)) (hr w) zero_le_one
      (fun i j => hg.2 i j w) (fun i j => (norm_semilocalEval_le _ _).trans (mem_oddUnitaryIntegralPoints_iff.1 hh.1 i j)) a b
    rw [← Matrix.map_mul, mul_one] at this
    rw [e, Matrix.add_apply, map_add]
    exact norm_add_le_of_le_local this (hh.2 a b w)⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun a b w => by
    have e : mat g⁻¹ - 1 = -((mat g - 1) * mat g⁻¹) := by
      have : mat g * mat g⁻¹ = 1 := g.1.mul_inv
      rw [Matrix.sub_mul, Matrix.one_mul, this]; abel
    have := norm_mul_entry_le_nonarchimedean (g := (mat g - 1).map (evO w)) (h := (mat g⁻¹).map (evO w)) (hr w) zero_le_one
      (fun i j => hg.2 i j w) (fun i j => (norm_semilocalEval_le _ _).trans (mem_oddUnitaryIntegralPoints_iff.1 (inv_mem hg.1) i j)) a b
    rw [← Matrix.map_mul, mul_one] at this
    rw [e, Matrix.neg_apply, map_neg, norm_neg]
    exact this⟩
theorem mem_oddUnitaryCongruenceSubgroup_iff {N : ℕ} {g : LocalOddUnitary n v} :
    g ∈ PrincipalCongruenceOddUnitary n v N ↔ g ∈ OddUnitaryIntegralPoints n v ∧ ∀ a b w, ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖ := by
  have : PrincipalCongruenceOddUnitary n v N = KGr n (fun w => ‖(N : Fv E w.1)‖) fun _ => norm_nonneg _ := Subgroup.closure_eq (KGr n _ _)
  rw [this]; rfl
theorem oddUnitaryCongruenceSubgroup_le (N : ℕ) : PrincipalCongruenceOddUnitary n v N ≤ OddUnitaryIntegralPoints n v := fun _ h => (mem_oddUnitaryCongruenceSubgroup_iff.1 h).1
theorem isOpen_oddUnitaryCongruenceSubgroup {N : ℕ} (hN : N ≠ 0) : IsOpen (PrincipalCongruenceOddUnitary n v N : Set (LocalOddUnitary n v)) := by
  have : (PrincipalCongruenceOddUnitary n v N : Set (LocalOddUnitary n v)) = (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) ∩ ⋂ a, ⋂ b, ⋂ w,
      {g : LocalOddUnitary n v | ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖} := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]; exact mem_oddUnitaryCongruenceSubgroup_iff
  rw [this]
  exact isOpen_oddIntegralSubgroup.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun w => (isClopen_ball w.1 _ (by simpa using hN)).isOpen.preimage
      ((continuous_semilocalEval w).comp ((mat_cont.sub continuous_const).matrix_elem a b)))
theorem isCompact_KN_of_ne_zero {N : ℕ} (hN : N ≠ 0) : IsCompact (PrincipalCongruenceOddUnitary n v N : Set (LocalOddUnitary n v)) :=
  isCompact_oddIntegralSubgroup.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_oddUnitaryCongruenceSubgroup hN)) (oddUnitaryCongruenceSubgroup_le N)
theorem KN_eq_oddIntegralSubgroup_of_norm_eq_one {N : ℕ} (h : ∀ w : Ov v, ‖(N : Fv E w.1)‖ = 1) : PrincipalCongruenceOddUnitary n v N = OddUnitaryIntegralPoints n v :=
  le_antisymm (oddUnitaryCongruenceSubgroup_le N) fun g hg => mem_oddUnitaryCongruenceSubgroup_iff.2 ⟨hg, fun a b w => by
    rw [h]; refine (norm_semilocalEval_le _ _).trans ?_
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact localAlgebra_norm_add_le (mem_oddUnitaryIntegralPoints_iff.1 hg a b) ((norm_neg _).trans_le (one_int a b))⟩
section haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G}
theorem normalisedHaar_isHaarMeasure_and_eq_one (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    (normalizedHaar G K).IsHaarMeasure ∧ normalizedHaar G K K = 1 := normalizedHaar_spec_of_isCompact_isOpen hc ho ⟨1, one_mem _⟩
theorem normalizedHaar_subgroup_spec (hN : IsClosed (N : Set G)) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    (normalizedHaar N {x | x.1 ∈ K}).IsHaarMeasure ∧ normalizedHaar N {x | x.1 ∈ K} {x | x.1 ∈ K} = 1 :=
  haveI := locallyCompactSpace_closed_subgroup hN
  normalizedHaar_spec_of_isCompact_isOpen (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hc) (ho.preimage continuous_subtype_val)
    ⟨1, one_mem K⟩
end haar
instance : (normalizedHaar (GL ι (SemilocalCompletion v)) (SemilocalIntegralGL ι v)).IsHaarMeasure := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_semilocalIntegralGL isOpen_semilocalIntegralGL).1
instance : (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)).IsHaarMeasure := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup).1
instance : (normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v)).IsHaarMeasure := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_evenIntegralSubgroup isOpen_evenIntegralSubgroup).1
theorem normalizedHaar_integralGL_eq_one : normalizedHaar (GL ι (SemilocalCompletion v)) (SemilocalIntegralGL ι v) (SemilocalIntegralGL ι v) = 1 := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_semilocalIntegralGL isOpen_semilocalIntegralGL).2
theorem normalizedHaar_maximalCompactG_eq_one : normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) (OddUnitaryIntegralPoints n v) = 1 := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup).2
theorem normalizedHaar_maximalCompactH_eq_one : normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v) (EvenUnitaryIntegralPoints n v) = 1 := (normalisedHaar_isHaarMeasure_and_eq_one isCompact_evenIntegralSubgroup isOpen_evenIntegralSubgroup).2
instance (wt) : (normalizedHaar (unitaryUnipotentRadical (OddFormMatrix n (SemilocalCompletion v)) wt) {x | x.1 ∈ OddUnitaryIntegralPoints n v}).IsHaarMeasure :=
  (normalizedHaar_subgroup_spec (isClosed_unitaryUnipotentRadical wt) isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup).1
instance (wt) : (normalizedHaar (unitaryUnipotentRadical (EvenFormMatrix n (SemilocalCompletion v)) wt) {x | x.1 ∈ EvenUnitaryIntegralPoints n v}).IsHaarMeasure :=
  (normalizedHaar_subgroup_spec (isClosed_unitaryUnipotentRadical wt) isCompact_evenIntegralSubgroup isOpen_evenIntegralSubgroup).1
example : IsProbabilityMeasure (normalizedHaar (OddUnitaryIntegralPoints n v) Set.univ) := inferInstance
example : (normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ).IsMulRightInvariant := inferInstance
theorem skew_ball_open {r : ℝ} (hr : 0 < r) : IsOpen {b : Skew n (SemilocalCompletion v) | ∀ i j, ‖b.1 i j‖ ≤ r} :=
  (isOpen_semilocal_matrix_closedBall hr).preimage continuous_subtype_val
theorem skew_ball_compact (r : ℝ) : IsCompact {b : Skew n (SemilocalCompletion v) | ∀ i j, ‖b.1 i j‖ ≤ r} :=
  skew_closedEmb.isCompact_preimage (isCompact_semilocal_matrix_closedBall r)
theorem matrixVolume_isAddHaarMeasure_and_integral_eq_one : (volU n v).IsAddHaarMeasure ∧ volU n v {b | ∀ i j, ‖b.1 i j‖ ≤ 1} = 1 :=
  normalizedAddHaar_spec (skew_ball_compact 1) le_rfl (by
    rw [(skew_ball_open one_pos).interior_eq]; exact ⟨0, fun i j => by simp⟩)
instance : (volU n v).IsAddHaarMeasure := matrixVolume_isAddHaarMeasure_and_integral_eq_one.1
theorem matrixVolume_integral_eq_one : volU n v {b | ∀ i j, ‖b.1 i j‖ ≤ 1} = 1 := matrixVolume_isAddHaarMeasure_and_integral_eq_one.2
instance : IsUltrametricDist (Fin n → SemilocalCompletion v) := inferInstance
theorem isOpen_semilocal_vector_closedBall {r : ℝ} (hr : 0 < r) : IsOpen {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ r} := by
  simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : Fin n → SemilocalCompletion v) hr.ne'
theorem isCompact_semilocal_vector_closedBall (r : ℝ) : IsCompact {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ r} := by
  simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin n → SemilocalCompletion v) r
theorem vectorVolume_isAddHaarMeasure_and_unitBall_eq_one : (semilocalVectorHaarMeasure n v).IsAddHaarMeasure ∧ semilocalVectorHaarMeasure n v {x | ‖x‖ ≤ 1} = 1 :=
  normalizedAddHaar_spec (isCompact_semilocal_vector_closedBall 1) le_rfl (by rw [(isOpen_semilocal_vector_closedBall one_pos).interior_eq]; exact ⟨0, by simp⟩)
instance : (semilocalVectorHaarMeasure n v).IsAddHaarMeasure := vectorVolume_isAddHaarMeasure_and_unitBall_eq_one.1
theorem vectorVolume_unitBall_eq_one : semilocalVectorHaarMeasure n v {x | ‖x‖ ≤ 1} = 1 := vectorVolume_isAddHaarMeasure_and_unitBall_eq_one.2
variable {ψ : Psi v}
theorem semilocalAddChar_add₂ (x y : SemilocalCompletion v) : semilocalAddChar₂ ψ (x + y) = semilocalAddChar₂ ψ x * semilocalAddChar₂ ψ y := by
  simp [semilocalAddChar₂, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
@[simp] theorem semilocalAddChar_zero₂ : semilocalAddChar₂ ψ 0 = 1 := by simp [semilocalAddChar₂]
theorem semilocalAddChar_neg (x : SemilocalCompletion v) : semilocalAddChar₂ ψ (-x) = (semilocalAddChar₂ ψ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← semilocalAddChar_add₂]; simp)
theorem norm_semilocalAddChar (x : SemilocalCompletion v) : ‖semilocalAddChar₂ ψ x‖ = 1 := by
  rw [semilocalAddChar₂, norm_prod]; exact Finset.prod_eq_one fun w _ => Circle.norm_coe _
theorem semilocalAddChar_ne_zero (x : SemilocalCompletion v) : semilocalAddChar₂ ψ x ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_semilocalAddChar]; exact one_ne_zero)
theorem conj_semilocalAddChar (x : SemilocalCompletion v) : starRingEnd ℂ (semilocalAddChar₂ ψ x) = (semilocalAddChar₂ ψ x)⁻¹ := by
  simp [semilocalAddChar₂, ← Circle.coe_inv_eq_conj]
theorem continuous_semilocalAddChar (h : IsUnramifiedAdditiveDatum ψ) : Continuous (semilocalAddChar₂ ψ) := continuous_finsetProd _ fun w _ =>
  continuous_subtype_val.comp ((h.cont w).comp (continuous_semilocalEval w))
theorem semilocalChar_eq_one_of_norm_small (h : IsUnramifiedAdditiveDatum ψ) : ∃ η : ℝ, 0 < η ∧ ∀ x, ‖x‖ ≤ η → semilocalAddChar₂ ψ x = 1 := by
  choose η h0 h1 using fun w => char_triv' (ψ w) (h.cont w)
  obtain ⟨w, hw⟩ := Finite.exists_min η
  exact ⟨η w, h0 w, fun x hx => Finset.prod_eq_one fun u _ => by
    rw [h1 u _ ((norm_semilocalEval_le u x).trans (hx.trans (hw u)))]; rfl⟩
theorem isLocallyConstant_semilocalChar (h : IsUnramifiedAdditiveDatum ψ) : IsLocallyConstant (semilocalAddChar₂ ψ) := by
  obtain ⟨η, h0, h1⟩ := semilocalChar_eq_one_of_norm_small h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x h0] with y hy
  rw [← sub_add_cancel y x, semilocalAddChar_add₂, h1 _ (by simpa [dist_eq_norm] using hy), one_mul]
theorem semilocalChar_star (h : IsUnramifiedAdditiveDatum ψ) (x : SemilocalCompletion v) : semilocalAddChar₂ ψ (star x) = semilocalAddChar₂ ψ x := by
  unfold semilocalAddChar₂
  rw [← prod_comp_conjPlaceOver₂]
  exact Finset.prod_congr rfl fun w _ => by rw [semilocalEval_conjPlaceOver_star, h.cj]
theorem semilocalChar_eq_one_of_norm_le_one (h : Odd ψ) {x : SemilocalCompletion v} (hx : ‖x‖ ≤ 1) : semilocalAddChar₂ ψ x = 1 := Finset.prod_eq_one fun u _ => by
  rw [(h u).2.1 _ ((norm_semilocalEval_le u x).trans hx)]; rfl
theorem absDet_eq_prod_norm_det (a : GL ι (SemilocalCompletion v)) : abA a = ∏ w, ‖(gw w a).val.det‖ := by simp [abA, placeComponent_det]
theorem absDet_mul₂ (a b : GL ι (SemilocalCompletion v)) : abA (a * b) = abA a * abA b := by simp [abA, Finset.prod_mul_distrib]
@[simp] theorem absDet_one₃ : abA (1 : GL ι (SemilocalCompletion v)) = 1 := by simp [abA]
theorem absDet_inv₂ (a : GL ι (SemilocalCompletion v)) : abA a⁻¹ = (abA a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← absDet_mul₂]; simp)
theorem absDet_pos₃ (a : GL ι (SemilocalCompletion v)) : 0 < abA a := Finset.prod_pos fun w _ =>
  norm_pos_iff.2 (semilocalCompletion_isUnit_iff.1 (gl_det_isUnit a) w)
theorem continuous_absDet₃ : Continuous (abA : GL ι (SemilocalCompletion v) → ℝ) :=
  continuous_finsetProd _ fun w _ => ((continuous_semilocalEval w).comp gl_det_cont).norm
theorem absDet_eq_one_of_mem_integralGL {k : GL ι (SemilocalCompletion v)} (hk : k ∈ SemilocalIntegralGL ι v) : abA k = 1 := by
  rw [absDet_eq_prod_norm_det]; exact Finset.prod_eq_one fun w _ => norm_det_integralGLSubgroup (mem_semilocalIntegralGL_iff.1 hk w)
theorem isLocallyConstant_absDet : IsLocallyConstant (abA : GL ι (SemilocalCompletion v) → ℝ) :=
  FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨SemilocalIntegralGL ι v, isOpen_semilocalIntegralGL, fun k hk => funext fun g => by
    simp [rt, absDet_mul₂, absDet_eq_one_of_mem_integralGL hk]⟩)
theorem absDet_eq_one_of_unitriangular {u : LocalSiegelLevi n v} (h : UniT u) : abA u = 1 := by simp [abA, h.det]
theorem absDet_torusElement (μ : LocalCocharacter n v) : abA (tA μ) = residueCardAbove v ^ (-∑ w, ∑ i, μ w i) := by
  rw [absDet_eq_prod_norm_det]
  simp only [placeComponent_tA, norm_det_tμ, qv_placeOver_eq_qE]
  rw [← Finset.sum_neg_distrib]
  induction (Finset.univ : Finset (Ov v)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (residueCardAbove_pos₂ v).ne', ih]
end UnitaryLift
