import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.FreeAlgebra
section
open MeasureTheory Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem mat_mem (g : UC S) : mat g * S * (mat g)ᴴ = S := g.2
@[simp] theorem mat_mul (g h : UC S) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : UC S) = 1 := rfl
theorem mat_inj : Function.Injective (mat : UC S → _) := fun _ _ h => Subtype.ext (Units.ext h)
theorem mat_inv_mul (g : UC S) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
theorem mat_mul_inv (g : UC S) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
theorem continuous_unitary_mat : Continuous (mat : UC S → _) := Units.continuous_val.comp continuous_subtype_val
theorem isClosed_UC : IsClosed (UC S : Set (GL ι ℂ)) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
    Units.continuous_val.matrix_conjTranspose) continuous_const
instance unitaryGroup_complex_locallyCompactSpace : LocallyCompactSpace (UC S) := locallyCompactSpace_closed_subgroup isClosed_UC
example : SecondCountableTopology (UC S) := inferInstance
example : BorelSpace (UC S) := inferInstance
example : T2Space (UC S) := inferInstance
theorem IsHermitianInvolution.h (hS : IsHermitianInvolution S) : Sᴴ = S := hS.1
theorem mat_inv (hS : IsHermitianInvolution S) (g : UC S) : mat g⁻¹ = S * (mat g)ᴴ * S := by
  have : mat g * (S * (mat g)ᴴ * S) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_mem, hS.2]
  rw [← Matrix.mul_one (mat g⁻¹), ← this, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul]
def mkU (hS : IsHermitianInvolution S) (M : Matrix ι ι ℂ) (h : M * S * Mᴴ = S) : UC S :=
  have e : M * (S * Mᴴ * S) = 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS.2]
  ⟨⟨M, S * Mᴴ * S, e, mul_eq_one_comm.1 e⟩, h⟩
@[simp] theorem mat_mkU (hS : IsHermitianInvolution S) (M : Matrix ι ι ℂ) (h) : mat (mkU hS M h) = M := rfl
theorem mat_emb (hS : IsHermitianInvolution S) : IsClosedEmbedding (mat : UC S → _) := by
  refine ⟨⟨?_, mat_inj⟩, ?_⟩
  · refine IsInducing.of_comp (g := fun M : Matrix ι ι ℂ => (M, MulOpposite.op (S * Mᴴ * S))) continuous_unitary_mat
      (continuous_id.prodMk (MulOpposite.continuous_op.comp
        ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const))) ?_
    have e : (fun M : Matrix ι ι ℂ => (M, MulOpposite.op (S * Mᴴ * S))) ∘ (mat : UC S → _) =
        Units.embedProduct _ ∘ fun g : UC S => g.1 := by
      funext g
      simp only [Function.comp, ← mat_inv hS]; rfl
    rw [e]; exact Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  · have : Set.range (mat : UC S → _) = {M | M * S * Mᴴ = S} :=
      Set.ext fun M => ⟨fun ⟨g, e⟩ => e ▸ mat_mem g, fun h => ⟨mkU hS M h, rfl⟩⟩
    rw [this]
    exact isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_conjTranspose) continuous_const
def n1 (M : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖
theorem n1_nonneg (M : Matrix ι ι ℂ) : 0 ≤ n1 M := by unfold n1; positivity
theorem le_n1 (M : Matrix ι ι ℂ) (i j) : ‖M i j‖ ≤ n1 M :=
  (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem n1_le {M : Matrix ι ι ℂ} {c : ℝ} (h : ∀ i j, ‖M i j‖ ≤ c) : n1 M ≤ (Fintype.card ι : ℝ) ^ 2 * c := by
  calc n1 M ≤ ∑ _i : ι, ∑ _j : ι, c := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring
theorem n1_mul (M N : Matrix ι ι ℂ) : n1 (M * N) ≤ n1 M * n1 N := by
  calc n1 (M * N) ≤ ∑ i, ∑ k, ∑ j, ‖M i j‖ * ‖N j k‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans (by simp only [norm_mul, le_refl])
    _ ≤ _ := by
      rw [n1, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ∑ j, ‖N i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ j)) (norm_nonneg _)
theorem n1_add (M N : Matrix ι ι ℂ) : n1 (M + N) ≤ n1 M + n1 N := by
  simp only [n1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _
theorem n1_conjTranspose (M : Matrix ι ι ℂ) : n1 Mᴴ = n1 M := by
  simp only [n1, conjTranspose_apply, norm_star]; exact Finset.sum_comm
theorem n1_cont : Continuous (n1 : Matrix ι ι ℂ → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).norm
theorem nrm_eq (g : UC S) : nrm g = 1 + n1 (mat g) := rfl
theorem one_le_nrm (g : UC S) : 1 ≤ nrm g := by have := n1_nonneg (mat g); rw [nrm_eq]; linarith
theorem nrm_pos (g : UC S) : 0 < nrm g := one_pos.trans_le (one_le_nrm g)
theorem nrm_cont : Continuous (nrm : UC S → ℝ) := continuous_const.add (n1_cont.comp continuous_unitary_mat)
theorem nrm_mul (g h : UC S) : nrm (g * h) ≤ nrm g * nrm h := by
  have := n1_mul (mat g) (mat h); have := n1_nonneg (mat g); have := n1_nonneg (mat h)
  simp only [nrm_eq, mat_mul]; nlinarith
def cS (S : Matrix ι ι ℂ) : ℝ := 1 + n1 S ^ 2
theorem one_le_cS : 1 ≤ cS S := by unfold cS; nlinarith [sq_nonneg (n1 S)]
theorem nrm_inv (hS : IsHermitianInvolution S) (g : UC S) : nrm g⁻¹ ≤ cS S * nrm g := by
  have a := n1_mul (S * (mat g)ᴴ) S
  have b := n1_mul S (mat g)ᴴ
  have c := n1_nonneg (mat g); have d := n1_nonneg S
  rw [n1_conjTranspose] at b
  have := mul_le_mul_of_nonneg_right b d
  simp only [nrm_eq, mat_inv hS, cS]; nlinarith [sq_nonneg (n1 S)]
theorem ball_compact (hS : IsHermitianInvolution S) (R : ℝ) : IsCompact {g : UC S | nrm g ≤ R} := by
  have h : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine ((mat_emb hS).isCompact_preimage (K := (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
    Metric.closedBall (0 : ℂ) R : Set (ι → ι → ℂ))) h).of_isClosed_subset (isClosed_le nrm_cont continuous_const)
    fun g hg i _ j _ => ?_
  have := le_n1 (mat g) i j
  have hg : 1 + n1 (mat g) ≤ R := hg
  rw [mem_closedBall_zero_iff]; linarith
theorem mem_realUnitaryMaximalCompact {g : UC S} : g ∈ RealUnitaryMaximalCompact S ↔ mat g * (mat g)ᴴ = 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => simp
  | mul a b _ _ ha hb =>
    rw [mat_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat b), hb, Matrix.one_mul, ha]
  | inv a _ ha =>
    calc _ = mat a⁻¹ * (mat a * (mat a)ᴴ) * (mat a⁻¹)ᴴ := by rw [ha, Matrix.mul_one]
      _ = (mat a⁻¹ * mat a) * (mat a⁻¹ * mat a)ᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mat_inv_mul]; simp
theorem isCompact_realUnitaryMaximalCompact (hS : IsHermitianInvolution S) : IsCompact (RealUnitaryMaximalCompact S : Set (UC S)) := by
  refine (ball_compact hS (1 + (Fintype.card ι : ℝ) ^ 2 * 1)).of_isClosed_subset ?_ fun g hg => ?_
  · have : (RealUnitaryMaximalCompact S : Set (UC S)) = {g | mat g * (mat g)ᴴ = 1} := Set.ext fun _ => mem_realUnitaryMaximalCompact
    rw [this]; exact isClosed_eq (continuous_unitary_mat.matrix_mul continuous_unitary_mat.matrix_conjTranspose) continuous_const
  · have h : mat g ∈ unitaryGroup ι ℂ := mem_unitaryGroup_iff.2 (mem_realUnitaryMaximalCompact.1 hg)
    have := n1_le (entry_norm_bound_of_unitary h)
    show 1 + n1 _ ≤ _; linarith
def InUnitaryLieAlgebra (S X : Matrix ι ι ℂ) : Prop := X * S + S * Xᴴ = 0
def stS (S X : Matrix ι ι ℂ) : Matrix ι ι ℂ := S * Xᴴ * S
theorem inUnitaryLieAlgebra_iff (hS : IsHermitianInvolution S) {X : Matrix ι ι ℂ} : InUnitaryLieAlgebra S X ↔ stS S X = -X := by
  constructor
  · intro h
    have := congrArg (· * S) h
    simp only [Matrix.add_mul, Matrix.mul_assoc X, hS.2, Matrix.mul_one, Matrix.zero_mul] at this
    exact eq_neg_of_add_eq_zero_right this
  · intro h
    have := congrArg (· * S) h
    simp only [stS, Matrix.mul_assoc _ S S, hS.2, Matrix.mul_one, Matrix.neg_mul] at this
    rw [InUnitaryLieAlgebra, this, add_neg_cancel]
theorem stS_add (X Y : Matrix ι ι ℂ) : stS S (X + Y) = stS S X + stS S Y := by
  simp [stS, Matrix.mul_add, Matrix.add_mul]
theorem stS_smul (c : ℂ) (X : Matrix ι ι ℂ) : stS S (c • X) = star c • stS S X := by simp [stS]
theorem stS_stS (hS : IsHermitianInvolution S) (X : Matrix ι ι ℂ) : stS S (stS S X) = X := by
  simp only [stS, conjTranspose_mul, hS.h, conjTranspose_conjTranspose, ← Matrix.mul_assoc, hS.2, Matrix.one_mul]
  rw [Matrix.mul_assoc, hS.2, Matrix.mul_one]
theorem gl_dec (hS : IsHermitianInvolution S) (X : Matrix ι ι ℂ) : ∃ A B, InUnitaryLieAlgebra S A ∧ InUnitaryLieAlgebra S B ∧ X = A + Complex.I • B := by
  refine ⟨(1 / 2 : ℂ) • (X + (-1 : ℂ) • stS S X), (-Complex.I / 2) • (X + stS S X), ?_, ?_, ?_⟩
  · rw [inUnitaryLieAlgebra_iff hS, stS_smul, stS_add, stS_smul, stS_stS hS]; simp
  · rw [inUnitaryLieAlgebra_iff hS, stS_smul, stS_add, stS_stS hS]; simp; module
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]; module
theorem gl_ind (hS : IsHermitianInvolution S) {p : Matrix ι ι ℂ → Prop} (h : ∀ X, InUnitaryLieAlgebra S X → p X)
    (a : ∀ X Y, InUnitaryLieAlgebra S X → InUnitaryLieAlgebra S Y → p X → p Y → p (X + Complex.I • Y)) (X) : p X := by
  obtain ⟨A, B, hA, hB, rfl⟩ := gl_dec hS X; exact a _ _ hA hB (h _ hA) (h _ hB)
theorem exists_isOneParameterSubgroup (hS : IsHermitianInvolution S) {X : Matrix ι ι ℂ} (hX : InUnitaryLieAlgebra S X) : ∃ γ : ℝ → UC S, IsOneParameterSubgroup₂ X γ := by
  refine ⟨fun t => mkU hS (NormedSpace.exp (t • X)) ?_, fun _ => rfl⟩
  let U : (Matrix ι ι ℂ)ˣ := ⟨S, S, hS.2, hS.2⟩
  have e : (t • X)ᴴ = U.val * (-(t • X)) * (U⁻¹).val := by
    have := (inUnitaryLieAlgebra_iff hS).1 hX
    show _ = S * _ * S
    rw [← smul_neg, ← this, stS]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hS.2, Matrix.one_mul]
    rw [Matrix.mul_assoc, hS.2, Matrix.mul_one]; simp
  rw [← Matrix.exp_conjTranspose, e, Matrix.exp_units_conj]
  show _ * S * (S * _ * S) = S
  rw [Matrix.mul_assoc S, ← Matrix.mul_assoc, Matrix.mul_assoc _ S S, hS.2, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right, add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]
variable {X : Matrix ι ι ℂ} {γ : ℝ → UC S}
theorem IsOneParameterSubgroup₂.add (h : IsOneParameterSubgroup₂ X γ) (s t : ℝ) : γ (s + t) = γ s * γ t := mat_inj (by
  rw [mat_mul, h, h, h, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _))
theorem IsOneParameterSubgroup₂.zero (h : IsOneParameterSubgroup₂ X γ) : γ 0 = 1 := mat_inj (by rw [h]; simp)
set_option backward.isDefEq.respectTransparency false in
theorem IsOneParameterSubgroup₂.deriv (h : IsOneParameterSubgroup₂ X γ) (s : ℝ) (a b : ι) :
    HasDerivAt (fun t : ℝ => mat (γ t) a b) ((mat (γ s) * X) a b) s := by
  have h : ∀ t, mat (γ t) = NormedSpace.exp (t • X) := h
  simp only [h]
  letI := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (n := ι) (R := ℝ) (α := ℂ)
  let l : Matrix ι ι ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)
  exact l.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s)
theorem IsOneParameterSubgroup₂.cont (hS : IsHermitianInvolution S) (h : IsOneParameterSubgroup₂ X γ) : Continuous γ :=
  (mat_emb hS).isInducing.continuous_iff.2 (continuous_matrix fun a b =>
    continuous_iff_continuousAt.2 fun s => (h.deriv s a b).continuousAt)
end UnitaryWhittaker
end
end
section
open Matrix Set
open scoped InnerProductSpace ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis
theorem bas_abs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (s x : E →ₗ[ℂ] E)
    (hs : s.IsSymmetric) (hx : x.IsSymmetric) (ss : ∀ v, s (s v) = v) (sx : ∀ v, s (x v) = -x (s v)) :
    ∃ (u : Finset E) (b : OrthonormalBasis u ℂ E) (ε : ℂ), ⇑b = Subtype.val ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v ∈ u, (∃ c : ℝ, x v = (c : ℂ) • v) ∧ (s v ∈ u ∧ s v ≠ v ∨ s v = ε • v) := by
  classical
  let 𝒮 : Set (Finset E) := {t | (∀ v ∈ t, ∀ w ∈ t, ⟪v, w⟫_ℂ = if v = w then 1 else 0) ∧
    ∀ v ∈ t, (∃ c : ℝ, x v = (c : ℂ) • v) ∧ s v ∈ t ∧ s v ≠ v}
  have on : ∀ t ∈ 𝒮, Orthonormal ℂ (Subtype.val : ↥(t : Set E) → E) := fun t ht =>
    orthonormal_subtype_iff_ite.2 ht.1
  obtain ⟨_, ⟨t, ht, rfl⟩, mx⟩ := Set.exists_max_image (Finset.card '' 𝒮) id ((finite_Iic (Module.finrank ℂ E)).subset (by
    rintro _ ⟨t, ht, rfl⟩; simpa using (on t ht).linearIndependent.fintype_card_le_finrank)) ⟨_, ∅, by simp [𝒮], rfl⟩
  let C := (Submodule.span ℂ (t : Set E))ᗮ
  have mC : ∀ v, v ∈ C ↔ ∀ w ∈ t, ⟪w, v⟫_ℂ = 0 := fun v => ⟨fun h w hw => h w (Submodule.subset_span hw), fun h w hw =>
    Submodule.span_induction (p := fun w _ => ⟪w, v⟫_ℂ = 0) h (by simp) (fun _ _ _ _ a b => by rw [inner_add_left, a, b, add_zero])
      (fun _ _ _ a => by rw [inner_smul_left, a, mul_zero]) hw⟩
  have sC : ∀ v ∈ C, s v ∈ C := fun v hv => (mC _).2 fun w hw => by rw [← hs]; exact (mC _).1 hv _ (ht.2 w hw).2.1
  have xC : ∀ v ∈ C, x v ∈ C := fun v hv => (mC _).2 fun w hw => by
    obtain ⟨c, e⟩ := (ht.2 w hw).1
    rw [← hx, e, inner_smul_left, (mC _).1 hv _ hw, mul_zero]
  have no1 : ∀ v ∈ C, ⟪v, v⟫_ℂ = 1 → ∀ c : ℝ, x v = (c : ℂ) • v → ⟪v, s v⟫_ℂ ≠ 0 := fun v hv v1 c e z => by
    have n1 : s v ≠ v := fun h => by rw [h, v1] at z; exact one_ne_zero z
    have n2 : ∀ y ∈ C, ⟪y, y⟫_ℂ = 1 → y ∉ t := fun y hy y1 h => by rw [(mC _).1 hy y h] at y1; exact zero_ne_one y1
    have s1 : ⟪s v, s v⟫_ℂ = 1 := by rw [hs, ss, v1]
    have z' : ⟪s v, v⟫_ℂ = 0 := by rw [hs, z]
    have o1 := (mC _).1 hv
    have o2 := (mC _).1 (sC _ hv)
    have a1 : ∀ w ∈ t, w ≠ v := fun w hw h => n2 v hv v1 (h ▸ hw)
    have a2 : ∀ w ∈ t, w ≠ s v := fun w hw h => n2 _ (sC _ hv) s1 (h ▸ hw)
    have := mx _ ⟨insert v (insert (s v) t), ⟨fun a ha b hb => ?_, fun a ha => ?_⟩, rfl⟩
    · rw [id, id, Finset.card_insert_of_notMem (by simp [n1.symm, n2 v hv v1]),
        Finset.card_insert_of_notMem (n2 _ (sC _ hv) s1)] at this
      omega
    · simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · rw [if_pos rfl, v1]
      · rw [if_neg n1.symm, z]
      · rw [if_neg (a1 _ hb).symm, inner_eq_zero_symm, o1 _ hb]
      · rw [if_neg n1, z']
      · rw [if_pos rfl, s1]
      · rw [if_neg (a2 _ hb).symm, inner_eq_zero_symm, o2 _ hb]
      · rw [if_neg (a1 _ ha), o1 _ ha]
      · rw [if_neg (a2 _ ha), o2 _ ha]
      · exact ht.1 _ ha _ hb
    · simp only [Finset.mem_insert] at ha ⊢
      rcases ha with rfl | rfl | ha
      · exact ⟨⟨c, e⟩, .inr (.inl rfl), n1⟩
      · refine ⟨⟨-c, ?_⟩, .inl (ss v), by rw [ss]; exact n1.symm⟩
        have := sx v
        rw [e, map_smul] at this
        rw [← neg_eq_iff_eq_neg.2 this]; simp
      · exact ⟨(ht.2 a ha).1, .inr (.inr (ht.2 a ha).2.1), (ht.2 a ha).2.2⟩
  have no : ∀ v ∈ C, v ≠ 0 → ∀ c : ℝ, x v = (c : ℂ) • v → ⟪v, s v⟫_ℂ ≠ 0 := fun v hv v0 c e z => by
    have : (‖v‖ : ℂ) ≠ 0 := by simpa using v0
    refine no1 ((‖v‖ : ℂ)⁻¹ • v) (C.smul_mem _ hv) ?_ c (by rw [map_smul, e, smul_comm]) ?_
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp; field_simp
    · rw [map_smul, inner_smul_left, inner_smul_right, z]; simp
  have x0 : ∀ v ∈ C, x v = 0 := fun v hv => by
    have h := hx.restrict_invariant xC
    have : x.restrict xC = 0 := (h.eigenvectorBasis rfl).toBasis.ext fun i => by
      have e := h.apply_eigenvectorBasis rfl i
      have e' : x (h.eigenvectorBasis rfl i).1 = _ := congrArg Subtype.val e
      set y := (h.eigenvectorBasis rfl i)
      set c := h.eigenvalues rfl i
      have := no y.1 y.2 (fun z => (h.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext z)) c e'
      have e2 : (c : ℂ) * ⟪y.1, s y.1⟫_ℂ = -(c * ⟪y.1, s y.1⟫_ℂ) := by
        have e'' : x y.1 = (c : ℂ) • y.1 := e'
        conv_rhs => rw [← inner_smul_right, ← map_smul, ← e'', sx, inner_neg_right, neg_neg, ← hx, e'', inner_smul_left]
        simp
      have c0 : (c : ℂ) = 0 := (mul_eq_zero.1 (self_eq_neg.1 e2)).resolve_right this
      show x.restrict xC y = 0
      rw [e]; show (c : ℂ) • y = 0; rw [c0, zero_smul]
    exact congrArg (fun f : C →ₗ[ℂ] C => (f ⟨v, hv⟩).1) this
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ v ∈ C, s v = ε • v := by
    by_contra! h
    obtain ⟨v, hv, n1⟩ := h 1 (.inl rfl)
    obtain ⟨y, hy, n2⟩ := h (-1) (.inr rfl)
    have b0 : v - s v ≠ 0 := fun z => n1 (by rw [one_smul, sub_eq_zero.1 z, ss, ← sub_eq_zero.1 z])
    have a0 : y + s y ≠ 0 := fun z => n2 (by rw [neg_smul, one_smul, eq_neg_of_add_eq_zero_right z])
    have sb : s (v - s v) = -(v - s v) := by rw [map_sub, ss, neg_sub]
    have sa : s (y + s y) = y + s y := by rw [map_add, ss, add_comm]
    have aC := C.add_mem hy (sC _ hy)
    have bC := C.sub_mem hv (sC _ hv)
    generalize v - s v = b at *
    generalize y + s y = a at *
    have o : ⟪a, b⟫_ℂ = 0 := self_eq_neg.1 (by conv_lhs => rw [← sa, hs, sb, inner_neg_right])
    have o' := inner_eq_zero_symm.1 o
    have m := C.add_mem (C.smul_mem (‖b‖ : ℂ) aC) (C.smul_mem (‖a‖ : ℂ) bC)
    refine no _ m (fun z => ?_) 0 (by rw [x0 _ m]; simp) ?_
    · have := congrArg (fun q => ⟪a, q⟫_ℂ) z
      simp [inner_add_right, inner_smul_right, o, a0, b0] at this
    · simp only [map_add, map_smul, sa, sb, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_neg_right, o, o', inner_self_eq_norm_sq_to_K]
      simp; ring
  obtain ⟨u, b, h1, h2⟩ := (on t ht).exists_orthonormalBasis_extension
  refine ⟨u, b, ε, h2, e1, fun v hv => ?_⟩
  by_cases h : v ∈ t
  · exact ⟨(ht.2 v h).1, .inl ⟨h1 (ht.2 v h).2.1, (ht.2 v h).2.2⟩⟩
  · have : v ∈ C := (mC _).2 fun w hw => by
      have := b.orthonormal.2 (i := ⟨w, h1 hw⟩) (j := ⟨v, hv⟩) fun e => h (by rw [← show w = v from congrArg Subtype.val e]; exact hw)
      rwa [h2] at this
    exact ⟨⟨0, by rw [x0 v this]; simp⟩, .inr (e2 v this)⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem bas (hS : IsHermitianInvolution S) {X : Matrix ι ι ℂ} (hX : Xᴴ = X) (h : S * X = -(X * S)) :
    ∃ (U : Matrix ι ι ℂ) (σ : ι → ι) (ε : ℂ) (lam : ι → ℝ), Uᴴ * U = 1 ∧ X * U = U * diagonal (fun i => (lam i : ℂ)) ∧
      (ε = 1 ∨ ε = -1) ∧ Function.Involutive σ ∧
      ∀ i j, (Uᴴ * S * U) i j = if i = σ j then (if σ j = j then ε else 1) else 0 := by
  classical
  have mm : ∀ (A B : Matrix ι ι ℂ) v, toEuclideanLin A (toEuclideanLin B v) = toEuclideanLin (A * B) v := fun A B v => by
    simp [toEuclideanLin, toLpLin_apply]
  have ss : ∀ v, toEuclideanLin S (toEuclideanLin S v) = v := fun v => by rw [mm, hS.2]; simp [toEuclideanLin, toLpLin_apply]
  obtain ⟨u, b, ε, hb, e1, e2⟩ := bas_abs (toEuclideanLin S) (toEuclideanLin X) (isSymmetric_toEuclideanLin_iff.2 hS.1)
    (isSymmetric_toEuclideanLin_iff.2 hX) ss fun v => by rw [mm, mm, h, map_neg]; rfl
  let e : ι ≃ u := Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b.toBasis]; simp)
  choose lam hl using fun i : ι => (e2 _ (e i).2).1
  let τ : u → u := fun v => if h : toEuclideanLin S v.1 ∈ u then ⟨_, h⟩ else v
  have t1 : ∀ v : u, toEuclideanLin S v.1 = (if τ v = v then ε else 1) • (τ v).1 := fun v => by
    by_cases h : τ v = v
    · rw [if_pos h, h]
      refine (e2 _ v.2).2.resolve_left fun a => a.2 ?_
      simp only [τ, dif_pos a.1] at h; exact congrArg Subtype.val h
    · rw [if_neg h, one_smul]
      by_cases a : toEuclideanLin S v.1 ∈ u
      · simp only [τ, dif_pos a]
      · exact absurd (dif_neg a) h
  have t2 : Function.Involutive τ := fun v => by
    by_cases a : toEuclideanLin S v.1 ∈ u
    · have : τ v = ⟨_, a⟩ := dif_pos a
      rw [this]; simp only [τ, ss, dif_pos v.2]
    · have : τ v = v := dif_neg a
      rw [this, this]
  have on : ∀ v w : u, ⟪v.1, w.1⟫_ℂ = if v = w then 1 else 0 := fun v w => by
    have := orthonormal_iff_ite.1 b.orthonormal v w; rwa [hb] at this
  let U : Matrix ι ι ℂ := of fun i j => (e j).1 i
  have k : ∀ (A : Matrix ι ι ℂ) i j, (Uᴴ * A * U) i j = ⟪(e i).1, toEuclideanLin A (e j).1⟫_ℂ := fun A i j => by
    rw [Matrix.mul_assoc]
    simp [U, mul_apply, PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]
  refine ⟨U, fun i => e.symm (τ (e i)), ε, lam, ?_, ?_, e1, fun i => by simp [t2 (e i)], fun i j => ?_⟩
  · ext i j
    have := k 1 i j
    rw [Matrix.mul_one] at this
    rw [this]; simp [toEuclideanLin, toLpLin_apply, on, one_apply]
  · ext i j
    have := congrArg (fun q : EuclideanSpace ℂ ι => q i) (hl j)
    rw [mul_diagonal, mul_comm]
    exact this
  · rw [k, t1, inner_smul_right, on]
    simp only [Equiv.symm_apply_eq, Equiv.eq_symm_apply]
    split_ifs <;> simp
theorem exists_cartan_diagonalisation (hS : IsHermitianInvolution S) : ∃ 𝒰 : Set (Matrix ι ι ℂ), 𝒰.Finite ∧ (∀ U ∈ 𝒰, Uᴴ * U = 1) ∧ ∀ Z : Matrix ι ι ℂ, Zᴴ = Z →
    S * Z = -(Z * S) → ∃ k ∈ RealUnitaryMaximalCompact S, ∃ U ∈ 𝒰, ∃ lam : ι → ℂ, Z = mat k * (U * diagonal lam * Uᴴ) * (mat k)ᴴ := by
  classical
  let Q : Set (Matrix ι ι ℂ) := {P | ∃ U, Uᴴ * U = 1 ∧ Uᴴ * S * U = P}
  choose ch c1 c2 using fun P : Q => P.2
  let F : Set Q := {P | ∀ i j, P.1 i j ∈ ({0, 1, -1} : Set ℂ)}
  have fF : F.Finite := (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : ι =>
    (Set.toFinite ({0, 1, -1} : Set ℂ))).preimage (f := fun P : Q => P.1) Subtype.val_injective.injOn
  refine ⟨ch '' F, fF.image _, by rintro _ ⟨P, -, rfl⟩; exact c1 P, fun Z h1 h2 => ?_⟩
  obtain ⟨U, σ, ε, lam, u1, u2, e1, -, u3⟩ := bas hS h1 h2
  let P : Q := ⟨_, U, u1, rfl⟩
  have v1 := mul_eq_one_comm.1 (c1 P)
  have u1' := mul_eq_one_comm.1 u1
  have q : ∀ A, (ch P)ᴴ * (ch P * A) = A := fun A => by rw [← Matrix.mul_assoc, c1, Matrix.one_mul]
  refine ⟨mkU hS (U * (ch P)ᴴ) ?_, mem_realUnitaryMaximalCompact.2 ?_, ch P, ⟨P, fun i j => ?_, rfl⟩, fun i => lam i, ?_⟩
  · have := c2 P
    calc _ = U * ((ch P)ᴴ * S * ch P) * Uᴴ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U * Uᴴ) * S * (U * Uᴴ) := by rw [this]; simp only [P, Matrix.mul_assoc]
      _ = S := by simp [u1']
  · simp only [mat_mkU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, q, u1']
  · show (Uᴴ * S * U) i j ∈ _
    rw [u3]; split_ifs <;> rcases e1 with h | h <;> simp [h]
  · simp only [mat_mkU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, q]
    rw [← Matrix.mul_assoc, ← u2, Matrix.mul_assoc, u1', Matrix.mul_one]
theorem polar (hS : IsHermitianInvolution S) (g : UC S) : ∃ X γ, InUnitaryLieAlgebra S X ∧ IsOneParameterSubgroup₂ X γ ∧ ∃ k ∈ RealUnitaryMaximalCompact S, g = γ 1 * k := by
  have hp : (mat g * (mat g)ᴴ).PosDef := by
    simpa using PosDef.one.mul_mul_conjTranspose_same (B := mat g) (vecMul_injective_iff_isUnit.2 g.1.isUnit)
  have sp := hp.1.spectral_theorem
  have l0 := hp.eigenvalues_pos
  have v1 : (hp.1.eigenvectorUnitary.1)ᴴ * hp.1.eigenvectorUnitary.1 = 1 := hp.1.eigenvectorUnitary.2.1
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at sp
  generalize hp.1.eigenvalues = l at *
  generalize hp.1.eigenvectorUnitary.1 = V at *
  have v2 := mul_eq_one_comm.1 v1
  have q : ∀ A, Vᴴ * (V * A) = A := fun A => by rw [← Matrix.mul_assoc, v1, Matrix.one_mul]
  have q' : ∀ A, V * (Vᴴ * A) = A := fun A => by rw [← Matrix.mul_assoc, v2, Matrix.one_mul]
  have gS : (mat g)ᴴ * S * mat g = S := by
    have := congrArg (S * ·) (mat_inv_mul g)
    simpa only [mat_inv hS, ← Matrix.mul_assoc, hS.2, Matrix.one_mul, Matrix.mul_one] using this
  have pS : mat g * (mat g)ᴴ * S * (mat g * (mat g)ᴴ) = S := by
    calc _ = mat g * ((mat g)ᴴ * S * mat g) * (mat g)ᴴ := by simp only [Matrix.mul_assoc]
      _ = S := by rw [gS, mat_mem]
  let d : ι → ℂ := fun i => (Real.log (l i) / 2 : ℝ)
  have dH : (V * diagonal d * Vᴴ)ᴴ = V * diagonal d * Vᴴ := by
    have : star d = d := funext fun i => Complex.conj_ofReal _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, this, Matrix.mul_assoc]
  have hX : InUnitaryLieAlgebra S (V * diagonal d * Vᴴ) := by
    have a : diagonal d * (Vᴴ * S * V) + (Vᴴ * S * V) * diagonal d = 0 := by
      have b := congrArg (fun A => Vᴴ * A * V) pS
      rw [sp] at b
      simp only [Matrix.mul_assoc, q, v1, Matrix.mul_one] at b
      ext i j
      have c := congrFun (congrFun b i) j
      rw [diagonal_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_diagonal, ← Matrix.mul_assoc] at c
      rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
      by_cases z : (Vᴴ * S * V) i j = 0
      · simp [z]
      · have e : l i * l j = 1 := by
          have : ((l i * l j : ℝ) : ℂ) = 1 := mul_right_cancel₀ z (by
            simp only [Function.comp] at c; push_cast; rw [one_mul]; exact .trans (by simp; ring) c)
          exact_mod_cast this
        have : d i + d j = 0 := by
          simp only [d]; rw [← Complex.ofReal_add, ← add_div, ← Real.log_mul (l0 i).ne' (l0 j).ne', e]; simp
        rw [mul_comm, ← mul_add, this]; simp
    have := congrArg (fun A => V * A * Vᴴ) a
    rw [InUnitaryLieAlgebra, dH]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, q', v2, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul] using this
  obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup hS hX
  refine ⟨_, γ, hX, hγ, γ (-1) * g, mem_realUnitaryMaximalCompact.2 ?_, by rw [← mul_assoc, ← hγ.add]; simp [hγ.zero]⟩
  have e1 : (mat (γ (-1)))ᴴ = mat (γ (-1)) := by rw [hγ, ← Matrix.exp_conjTranspose, conjTranspose_smul, dH]; simp
  have e2 : mat g * (mat g)ᴴ = mat (γ 2) := by
    let W : (Matrix ι ι ℂ)ˣ := ⟨V, Vᴴ, v2, v1⟩
    rw [hγ, sp, show (2 : ℝ) • (V * diagonal d * Vᴴ) = W.val * diagonal ((2 : ℝ) • d) * (W⁻¹).val by
      rw [diagonal_smul]; simp [W], Matrix.exp_units_conj, Matrix.exp_diagonal]
    congr 3; funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    simp only [d, Pi.smul_apply, Complex.real_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (l0 i)]; rfl
  rw [mat_mul, conjTranspose_mul, e1, Matrix.mul_assoc, ← Matrix.mul_assoc (mat g), e2, ← mat_mul, ← mat_mul,
    ← hγ.add, ← hγ.add]
  norm_num [hγ.zero]
end UnitaryWhittaker.Adm
end
end
section
open Matrix Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem newton {A F : Type} [CommRing A] [CommRing F] [Algebra ℂ A] [Algebra ℂ F] [Algebra A F] [IsScalarTower ℂ A F]
    (l : ι → F) (h : ∀ j < Fintype.card ι, ∃ a, algebraMap A F a = ∑ i, l i ^ (j + 1)) (i) : IsIntegral A (l i) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · rw [Subsingleton.elim (l i) 0]; exact isIntegral_zero
  let B := (IsScalarTower.toAlgHom ℂ A F).range
  have e : ∀ k ≤ Fintype.card ι, aeval l (esymm ι ℂ k) ∈ B := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · simp
      have a := congrArg (aeval l) (mul_esymm_eq_sum ι ℂ k)
      have b : aeval l (esymm ι ℂ k) = (k : ℂ)⁻¹ • aeval l ((k : MvPolynomial ι ℂ) * esymm ι ℂ k) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, inv_smul_smul₀ (by exact_mod_cast k0.ne')]
      rw [b, a]
      simp only [map_mul, map_sum, map_pow, map_neg, map_one]
      refine B.smul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun p hp => ?_)) _
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      have p3 := Finset.HasAntidiagonal.mem_antidiagonal.1 p1
      refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ p2 (by omega))) ?_
      obtain ⟨x, hx⟩ := h (p.2 - 1) (by omega)
      exact ⟨x, hx.trans (by rw [show p.2 - 1 + 1 = p.2 by omega]; simp [psum])⟩
  let q : Polynomial F := ((Finset.univ.val.map l).map fun t => Polynomial.X - Polynomial.C t).prod
  have qm : q.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  obtain ⟨r, r1, -, r2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap A F) (p := q)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun k => by
      by_cases hk : k ≤ Fintype.card ι
      · rw [Multiset.prod_X_sub_C_coeff _ (by simpa using hk), ← aeval_esymm_eq_multiset_esymm ι ℂ]
        exact mul_mem (pow_mem (neg_mem (one_mem B)) _) (e _ (by simp))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simpa using hk)]
        exact ⟨0, map_zero _⟩) qm
  refine ⟨r, r2, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, r1, Polynomial.eval_multiset_prod]
  exact Multiset.prod_eq_zero (by simp only [Multiset.map_map, Multiset.mem_map]; exact ⟨i, by simp, by simp⟩)
theorem fin_pts {K : Type} (T : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ T] :
    ∃ F : Finset K, ∀ f ∈ T, (∀ k ∈ F, f k = 0) → f = 0 := by
  classical
  let N : Finset K → Submodule ℂ T := fun F => ⨅ k ∈ F, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k ∘ₗ T.subtype)
  have m : ∀ F f, f ∈ N F ↔ ∀ k ∈ F, f.1 k = 0 := fun F f => by simp [N, Submodule.mem_iInf]
  obtain ⟨_, ⟨F, rfl⟩, h⟩ := IsArtinian.set_has_minimal (range N) (range_nonempty N)
  refine ⟨F, fun f hf h0 => funext fun k => ?_⟩
  have : N (insert k F) = N F := ((show N (insert k F) ≤ N F from fun g hg =>
    (m _ _).2 fun j hj => (m _ _).1 hg j (Finset.mem_insert_of_mem hj)).eq_or_lt).resolve_right (h _ ⟨_, rfl⟩)
  exact (m _ ⟨f, hf⟩).1 (this.ge ((m _ _).2 h0)) k (Finset.mem_insert_self _ _)
abbrev Rg (ι : Type) := MvPolynomial (ι × ι) ℂ
def ev (Z : Matrix ι ι ℂ) : Rg ι →ₐ[ℂ] ℂ := aeval fun p => Z p.2 p.1
def lin : Matrix ι ι ℂ →ₗ[ℂ] Rg ι where
  toFun Y := ∑ p : ι × ι, Y p.1 p.2 • X p
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]
def pw (j : ℕ) : Rg ι := ((of fun a b : ι => (X (a, b) : Rg ι)) ^ j).trace
theorem ev_X (Z : Matrix ι ι ℂ) (p) : ev Z (X p) = Z p.2 p.1 := aeval_X _ _
theorem ev_lin (Z Y : Matrix ι ι ℂ) : ev Z (lin Y) = (Y * Z).trace := by
  simp [lin, ev_X, trace, mul_apply, Fintype.sum_prod_type]
theorem lin_single (p : ι × ι) : lin (single p.1 p.2 (1 : ℂ)) = X p := by
  show ∑ q : ι × ι, _ = _
  rw [Finset.sum_eq_single p (fun q _ h => by
    rw [single_apply_of_ne _ _ _ _ _ (fun e => h (Prod.ext e.1.symm e.2.symm)), zero_smul]) (by simp)]
  simp
theorem map_tr {A B : Type} [Ring A] [Ring B] (f : A →+* B) (M : Matrix ι ι A) (j : ℕ) :
    f (M ^ j).trace = (M.map f ^ j).trace := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]; exact AddMonoidHom.map_trace f _
theorem ev_pw_eq_trace_pow (Z : Matrix ι ι ℂ) (j) : ev Z (pw j) = (Z ^ j).trace := by
  rw [← trace_transpose, transpose_pow]
  refine (map_tr (ev Z).toRingHom _ j).trans ?_
  congr 2; ext a b; exact ev_X _ _
theorem tr_conj {W : Matrix ι ι ℂ} (h : Wᴴ * W = 1) (Z : Matrix ι ι ℂ) (j : ℕ) : ((W * Z * Wᴴ) ^ j).trace = (Z ^ j).trace := by
  have : (W * Z * Wᴴ) ^ j = W * Z ^ j * Wᴴ := by
    induction j with
    | zero => simp [mul_eq_one_comm.1 h]
    | succ j ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
theorem herm_zero {g : Rg ι} (h : ∀ Z, Zᴴ = Z → ev Z g = 0) : g = 0 := by
  have k : ∀ A B : Matrix ι ι ℂ, Aᴴ = A → Bᴴ = B → ∀ t : ℂ, ev (A + t • B) g = 0 := fun A B hA hB => by
    let φ : Rg ι →ₐ[ℂ] Polynomial ℂ := aeval fun p => Polynomial.C (A p.2 p.1) + Polynomial.X * Polynomial.C (B p.2 p.1)
    have e : ∀ t : ℂ, (φ g).eval t = ev (A + t • B) g := fun t => by
      have : (Polynomial.aeval t).comp φ = ev (A + t • B) := algHom_ext fun p => by simp [φ, ev_X, mul_comm (B _ _)]
      rw [← this, ← Polynomial.coe_aeval_eq_eval]; rfl
    have : φ g = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((infinite_range_of_injective Complex.ofReal_injective).mono (by
      rintro _ ⟨t, rfl⟩
      exact (e t).trans (h _ (by simp [hA, hB]))))
    exact fun t => by rw [← e, this, Polynomial.eval_zero]
  refine MvPolynomial.funext fun x => ?_
  let Z : Matrix ι ι ℂ := of fun a b => x (b, a)
  have := k ((1 / 2 : ℂ) • (Z + Zᴴ)) ((-Complex.I / 2) • (Z - Zᴴ)) (by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Zᴴ, star_div₀, star_one, star_ofNat]) (by simp; module) Complex.I
  rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg],
    show (1 / 2 : ℂ) • (Z + Zᴴ) + (1 / 2 : ℂ) • (Z - Zᴴ) = Z by module] at this
  rw [map_zero]; exact this
variable {C : Type} [CommRing C] [Algebra ℂ C] (Θ : Rg ι →ₐ[ℂ] C)
theorem van (hS : IsHermitianInvolution S) (h2 : ∀ Y, S * Y = Y * S → Θ (lin Y) = 0) {g : Rg ι}
    (h : ∀ Z, Zᴴ = Z → S * Z = -(Z * S) → ev Z g = 0) : Θ g = 0 := by
  let pr : Matrix ι ι ℂ → Matrix ι ι ℂ := fun Z => (1 / 2 : ℂ) • (Z - S * Z * S)
  have q : ∀ A, S * (S * A) = A := fun A => by rw [← Matrix.mul_assoc, hS.2, Matrix.one_mul]
  let φ : Rg ι →ₐ[ℂ] Rg ι := aeval fun p => lin (pr (single p.1 p.2 1))
  have e1 : Θ.comp φ = Θ := algHom_ext fun p => by
    have := h2 (single p.1 p.2 1 - pr (single p.1 p.2 1)) (by
      simp only [pr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, q, hS.2,
        Matrix.mul_one]; module)
    rw [map_sub, map_sub, lin_single, sub_eq_zero] at this
    simp [φ, this]
  have e2 : ∀ Z, (ev Z).comp φ = ev (pr Z) := fun Z => algHom_ext fun p => by
    have : ∀ A : Matrix ι ι ℂ, (single p.1 p.2 1 * A).trace = A p.2 p.1 := fun A => by
      rw [← ev_lin, lin_single, ev_X]
    rw [AlgHom.comp_apply, aeval_X, ev_lin, ev_X, ← this (pr Z)]
    simp only [pr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_sub, Matrix.mul_assoc]
    rw [trace_mul_comm S]; simp only [Matrix.mul_assoc]
  have : φ g = 0 := herm_zero fun Z hZ => (DFunLike.congr_fun (e2 Z) g).trans (h _ (by
    simp [pr, hZ, hS.h, Matrix.mul_assoc]) (by
    simp only [pr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, q, hS.2,
      Matrix.mul_one]; module))
  rw [← e1, AlgHom.comp_apply, this, map_zero]
theorem alg (hS : IsHermitianInvolution S) (h1 : ∀ j, Θ (pw (j + 1)) = 0) (h2 : ∀ Y, S * Y = Y * S → Θ (lin Y) = 0)
    (T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ)) [FiniteDimensional ℂ T] : ∃ t : Finset (Rg ι), ∀ g : Rg ι,
      (∀ Z, Zᴴ = Z → S * Z = -(Z * S) → (fun k : RealUnitaryMaximalCompact S => ev (mat k.1 * Z * (mat k.1)ᴴ) g) ∈ T) →
      Θ g ∈ Submodule.span ℂ (Θ '' t) := by
  classical
  obtain ⟨𝒰, u1, u2, u3⟩ := exists_cartan_diagonalisation hS
  obtain ⟨F, hF⟩ := fin_pts T
  have kk : ∀ k : RealUnitaryMaximalCompact S, (mat k.1)ᴴ * mat k.1 = 1 := fun k => mul_eq_one_comm.1 (mem_realUnitaryMaximalCompact.1 k.2)
  have := u1.to_subtype
  let W : F × 𝒰 → Matrix ι ι ℂ := fun q => mat q.1.1.1 * q.2.1
  have hW : ∀ q, (W q)ᴴ * W q = 1 := fun q => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (mat _), kk, Matrix.one_mul, u2 _ q.2.2]
  let res : Rg ι →ₐ[ℂ] ((F × 𝒰) × (ι → ℂ) → ℂ) := AlgHom.pi fun q => ev (W q.1 * diagonal q.2 * (W q.1)ᴴ)
  let A := Algebra.adjoin ℂ (range fun j : Fin (Fintype.card ι) => (pw (j + 1) : Rg ι))
  have : Algebra.FiniteType ℂ A := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : Algebra A ((F × 𝒰) × (ι → ℂ) → ℂ) := (res.comp A.val).toRingHom.toAlgebra
  have : IsScalarTower ℂ A ((F × 𝒰) × (ι → ℂ) → ℂ) := .of_algebraMap_eq fun c => ((res.comp A.val).commutes c).symm
  have i1 : ∀ i, IsIntegral A (fun q : (F × 𝒰) × (ι → ℂ) => q.2 i) := newton _ fun j hj =>
    ⟨⟨_, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩, funext fun q => by
      show ev _ (pw _) = _
      rw [ev_pw_eq_trace_pow, tr_conj (hW _), diagonal_pow, trace_diagonal]; simp⟩
  have i2 : ∀ c : F × 𝒰 → ℂ, IsIntegral A (fun q : (F × 𝒰) × (ι → ℂ) => c q.1) := fun c =>
    ((IsIntegral.of_finite ℂ c).map (AlgHom.pi
      fun q : (F × 𝒰) × (ι → ℂ) => Pi.evalAlgHom ℂ (fun _ => ℂ) q.1)).tower_top
  have i3 : ∀ p, IsIntegral A (res (X p)) := fun p => by
    have : res (X p) = ∑ i, (fun q : (F × 𝒰) × (ι → ℂ) => W q.1 p.2 i * star (W q.1 p.1 i)) * fun q => q.2 i :=
      funext fun q => by
        show ev _ _ = _
        rw [ev_X, mul_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_diagonal, conjTranspose_apply, Pi.mul_apply]; ring
    rw [this]
    exact IsIntegral.sum _ fun i _ => (i2 fun q => W q p.2 i * star (W q p.1 i)).mul (i1 i)
  have fg := fg_adjoin_of_finite (R := A) (finite_range fun p => res (X p)) (by rintro _ ⟨p, rfl⟩; exact i3 p)
  let rA : Rg ι →ₗ[A] ((F × 𝒰) × (ι → ℂ) → ℂ) :=
    { toFun := res
      map_add' := map_add _
      map_smul' := fun a g => map_mul res a.1 g }
  have inv : ∀ (k : RealUnitaryMaximalCompact S) Z, ∀ a ∈ A, ev (mat k.1 * Z * (mat k.1)ᴴ) a = ev Z a := fun k Z =>
    Algebra.adjoin_le (S := AlgHom.equalizer _ _) (by
      rintro _ ⟨j, rfl⟩; show ev _ _ = ev _ _; rw [ev_pw_eq_trace_pow, ev_pw_eq_trace_pow, tr_conj (kk k)])
  let M : Submodule A (Rg ι) :=
    { carrier := {g | ∀ Z, Zᴴ = Z → S * Z = -(Z * S) → (fun k : RealUnitaryMaximalCompact S => ev (mat k.1 * Z * (mat k.1)ᴴ) g) ∈ T}
      zero_mem' := fun _ _ _ => by simp only [map_zero]; exact T.zero_mem
      add_mem' := fun a b Z x y => by simp only [map_add]; exact T.add_mem (a Z x y) (b Z x y)
      smul_mem' := fun a g h Z x y => by
        have : ∀ k : RealUnitaryMaximalCompact S, ev (mat k.1 * Z * (mat k.1)ᴴ) (a • g) = ev Z a.1 * ev (mat k.1 * Z * (mat k.1)ᴴ) g :=
          fun k => by rw [← inv k Z _ a.2, ← map_mul]; rfl
        simp only [this]; exact T.smul_mem _ (h Z x y) }
  have fM : (M.map rA).FG := fg.of_le (by
    rintro _ ⟨g, -, rfl⟩
    show res g ∈ Algebra.adjoin A _
    induction g using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ (algebraMap ℂ A c)
    | add p q a b => rw [map_add]; exact add_mem a b
    | mul_X p n a => rw [map_mul]; exact mul_mem a (Algebra.subset_adjoin ⟨n, rfl⟩))
  obtain ⟨s, hs⟩ := fM
  have : ∀ y : s, ∃ g ∈ M, rA g = y := fun y => hs.le (Submodule.subset_span y.2)
  choose G G1 G2 using this
  refine ⟨Finset.univ.image G, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A (v := fun y : s => y.1)).1
    (show rA g ∈ _ by rw [Subtype.range_coe_subtype]; exact hs.ge ⟨g, hg, rfl⟩)
  have m : g - ∑ y, c y • G y ∈ M := M.sub_mem hg (M.sum_mem fun y _ => M.smul_mem _ (G1 y))
  have z : rA (g - ∑ y, c y • G y) = 0 := by simp only [map_sub, map_sum, map_smul, G2, hc, sub_self]
  have := van Θ hS h2 (g := g - ∑ y, c y • G y) fun Z a b => by
    obtain ⟨k, hk, U, hU, lam, e⟩ := u3 Z a b
    have k1 : (mat k)ᴴ * mat k = 1 := kk ⟨k, hk⟩
    have kS : S * mat k = mat k * S := by
      have := congrArg (· * mat k) (mat_mem k)
      simp only [Matrix.mul_assoc, k1, Matrix.mul_one] at this; exact this.symm
    have e' : U * diagonal lam * Uᴴ = (mat k)ᴴ * Z * mat k := by
      rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, Matrix.one_mul, Matrix.mul_assoc _ _ (mat k), k1, Matrix.mul_one]
    have kS' : S * (mat k)ᴴ = (mat k)ᴴ * S := by simpa [hS.h] using congrArg conjTranspose kS.symm
    have := hF _ (m (U * diagonal lam * Uᴴ) (by rw [e']; simp [a, Matrix.mul_assoc]) (by
      rw [e', ← Matrix.mul_assoc, ← Matrix.mul_assoc, kS', Matrix.mul_assoc _ S, b, Matrix.mul_assoc _ (mat k), ← kS]
      simp [Matrix.mul_assoc])) fun j hj => by
        have := congrFun z ((⟨j, hj⟩, ⟨U, hU⟩), lam)
        refine .trans ?_ this
        show _ = ev _ _
        simp only [W, conjTranspose_mul, Matrix.mul_assoc]
    rw [e]; exact congrFun this ⟨k, hk⟩
  rw [map_sub, sub_eq_zero] at this
  rw [this, map_sum]
  refine Submodule.sum_mem _ fun y _ => ?_
  obtain ⟨d, hd⟩ := Algebra.mem_bot.1 (Algebra.adjoin_le (S := (⊥ : Subalgebra ℂ C).comap Θ) (by
    rintro _ ⟨j, rfl⟩; show Θ (pw _) ∈ (⊥ : Subalgebra ℂ C); rw [h1]; exact zero_mem _) (c y).2)
  rw [show Θ (c y • G y) = Θ (c y).1 * Θ (G y) from map_mul _ _ _, ← show algebraMap ℂ C d = Θ (c y).1 from hd, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp, rfl⟩)
end UnitaryWhittaker.Adm
end
end
section
open Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem sum_single (Y : Matrix ι ι ℂ) : ∑ p : ι × ι, Y p.1 p.2 • single p.1 p.2 (1 : ℂ) = Y := by
  conv_rhs => rw [matrix_eq_sum_single Y]
  simp [Fintype.sum_prod_type]
section rees
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def sh : Module.End ℂ (ℕ → V) where
  toFun a n := match n with
    | 0 => 0
    | n + 1 => a n
  map_add' _ _ := funext fun n => by cases n <;> simp
  map_smul' _ _ := funext fun n => by cases n <;> simp
def cw : Module.End ℂ V →ₐ[ℂ] Module.End ℂ (ℕ → V) where
  toFun T := { toFun := fun a n => T (a n), map_add' := fun _ _ => funext fun _ => map_add _ _ _
               map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem commute_sh_cw (T : Module.End ℂ V) : Commute sh (cw T) :=
  LinearMap.ext fun a => funext fun n => by cases n; exacts [(map_zero T).symm, rfl]
abbrev Fr (ι : Type) := FreeAlgebra ℂ (ι × ι)
variable (L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ V)
def θ : Fr ι →ₐ[ℂ] Module.End ℂ (ℕ → V) := FreeAlgebra.lift ℂ fun p => sh * cw (L (single p.1 p.2 1))
theorem θ_ι (p) : θ L (FreeAlgebra.ι ℂ p) = sh * cw (L (single p.1 p.2 1)) := FreeAlgebra.lift_ι_apply _ _
def ab : Fr ι →ₐ[ℂ] Rg ι := FreeAlgebra.lift ℂ MvPolynomial.X
theorem ab_ι (p : ι × ι) : ab (FreeAlgebra.ι ℂ p) = MvPolynomial.X p := FreeAlgebra.lift_ι_apply _ _
theorem θ_bd (f : Fr ι) : ∃ r, ∀ j (a : ℕ → V), (∀ n, j ≤ n → a n = 0) → ∀ n, j + r ≤ n → θ L f a n = 0 := by
  induction f using FreeAlgebra.induction with
  | grade0 c => exact ⟨0, fun j a h n hn => by rw [AlgHom.commutes]; show c • a n = 0; rw [h n hn, smul_zero]⟩
  | grade1 p => exact ⟨1, fun j a h n hn => by
      rw [θ_ι]
      cases n with
      | zero => rfl
      | succ n => show L _ (a n) = 0; rw [h n (by omega), map_zero]⟩
  | mul f g a b =>
    obtain ⟨r, a⟩ := a
    obtain ⟨s, b⟩ := b
    exact ⟨s + r, fun j x h n hn => by rw [map_mul]; exact a _ _ (b j x h) n (by omega)⟩
  | add f g a b =>
    obtain ⟨r, a⟩ := a
    obtain ⟨s, b⟩ := b
    exact ⟨s + r, fun j x h n hn => by
      rw [map_add, LinearMap.add_apply, Pi.add_apply, a j x h n (by omega), b j x h n (by omega), add_zero]⟩
theorem θ_pres {F : ℕ → Submodule ℂ V} (hL : ∀ X m, ∀ x ∈ F m, L X x ∈ F (m + 1)) (f : Fr ι) :
    ∀ a : ℕ → V, (∀ n, a n ∈ F n) → ∀ n, θ L f a n ∈ F n := by
  induction f using FreeAlgebra.induction with
  | grade0 c => exact fun a h n => by rw [AlgHom.commutes]; exact (F n).smul_mem c (h n)
  | grade1 p => exact fun a h n => by rw [θ_ι]; cases n; exacts [zero_mem _, hL _ _ _ (h _)]
  | mul f g a b => exact fun x h => by rw [map_mul]; exact a _ (b x h)
  | add f g a b => exact fun x h n => by rw [map_add]; exact add_mem (a x h n) (b x h n)
theorem rees (hS : IsHermitianInvolution S) (br : ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X)
    (tr : ∀ k, ∃ c : ℂ, (ElementaryImageMatrix L ^ k).trace = algebraMap ℂ _ c) {F : ℕ → Submodule ℂ V} (mono : ∀ m, F m ≤ F (m + 1))
    (hL : ∀ X m, ∀ x ∈ F m, L X x ∈ F (m + 1)) (hK : ∀ Y, S * Y = Y * S → ∀ m, ∀ x ∈ F m, L Y x ∈ F m)
    (T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ)) [FiniteDimensional ℂ T] : ∃ m0, ∀ f : Fr ι,
      (∀ Z, Zᴴ = Z → S * Z = -(Z * S) → (fun k : RealUnitaryMaximalCompact S => ev (mat k.1 * Z * (mat k.1)ᴴ) (ab f)) ∈ T) →
      ∀ w ∈ F 1, ∀ m, m0 ≤ m → θ L f (Pi.single 0 w) m ∈ F m := by
  classical
  let I : Ideal (Fr ι) :=
    { carrier := {f | ∀ a : ℕ → V, (∀ n, a n ∈ F (n + 1)) → ∀ n, θ L f a n ∈ F n}
      zero_mem' := fun a _ n => by rw [map_zero]; exact zero_mem _
      add_mem' := fun a b x h n => by rw [map_add]; exact add_mem (a x h n) (b x h n)
      smul_mem' := fun g f a x h => by rw [smul_eq_mul, map_mul]; exact θ_pres L hL g _ (a x h) }
  have : I.IsTwoSided := ⟨fun g a x h => by
    rw [map_mul]; exact a _ (θ_pres L (F := fun n => F (n + 1)) (fun X m => hL X (m + 1)) g x h)⟩
  have mI : ∀ f (j : ℕ) T, θ L f = sh ^ (j + 1) * cw T → (∀ m, ∀ x ∈ F m, T x ∈ F (m + j)) → Ideal.Quotient.mk I f = 0 :=
    fun f j T e h => Ideal.Quotient.eq_zero_iff_mem.2 fun a ha => by
      have : ∀ j (b : ℕ → V) i, (∀ n, b n ∈ F (n + i + j)) → ∀ n, (sh ^ j : Module.End ℂ (ℕ → V)) b n ∈ F (n + i) := fun j => by
        induction j with
        | zero => exact fun b i h => h
        | succ j ih =>
          intro b i h
          rw [pow_succ]
          refine ih _ i fun n => ?_
          cases n with
          | zero => exact zero_mem _
          | succ n => rw [show n + 1 + i + j = n + i + (j + 1) by omega]; exact h n
      rw [e]
      exact this (j + 1) _ 0 fun n => by rw [show n + 0 + (j + 1) = n + 1 + j by omega]; exact h _ _ (ha n)
  have cm : ∀ x y : Fr ι, Commute (Ideal.Quotient.mkₐ ℂ I x) (Ideal.Quotient.mkₐ ℂ I y) := fun x y => by
    induction x using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Algebra.commutes _ _
    | mul f g a b => rw [map_mul]; exact a.mul_left b
    | add f g a b => rw [map_add]; exact a.add_left b
    | grade1 p =>
    induction y using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
    | mul f g a b => rw [map_mul]; exact a.mul_right b
    | add f g a b => rw [map_add]; exact a.add_right b
    | grade1 q =>
    refine sub_eq_zero.1 ?_
    rw [← map_mul, ← map_mul, ← map_sub]
    refine mI _ 1 _ ?_ (hL (single p.1 p.2 1 * single q.1 q.2 1 - single q.1 q.2 1 * single p.1 p.2 1))
    rw [map_sub, map_mul, map_mul, θ_ι, θ_ι, br, map_sub, map_mul, map_mul, (commute_sh_cw (L (single p.1 p.2 1))).symm.mul_mul_mul_comm,
      (commute_sh_cw (L (single q.1 q.2 1))).symm.mul_mul_mul_comm, mul_sub, pow_succ, pow_one]
  let : CommRing (Fr ι ⧸ I) := { (inferInstance : Ring (Fr ι ⧸ I)) with
    mul_comm := fun x y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact cm x y }
  let Θ : Rg ι →ₐ[ℂ] Fr ι ⧸ I := MvPolynomial.aeval fun p => Ideal.Quotient.mkₐ ℂ I (FreeAlgebra.ι ℂ p)
  have e0 : Θ.comp ab = Ideal.Quotient.mkₐ ℂ I := FreeAlgebra.hom_ext (funext fun p => by simp [Θ, ab_ι])
  have e1 : ∀ f, Θ (ab f) = Ideal.Quotient.mk I f := DFunLike.congr_fun e0
  refine (alg Θ hS (fun j => ?_) (fun Y hY => ?_) T).elim fun t ht => ?_
  rotate_right
  · choose l hl using fun x : Rg ι => Ideal.Quotient.mk_surjective (Θ x)
    choose r hr using fun x => θ_bd L (l x)
    refine ⟨1 + t.sup r, fun f hf w hw m hm => ?_⟩
    have := ht _ hf
    rw [show Θ '' t = (Ideal.Quotient.mkₐ ℂ I).toLinearMap '' (l '' t) by
      rw [image_image]; exact image_congr fun x _ => (hl x).symm, ← Submodule.map_span] at this
    obtain ⟨f', a, b⟩ := this
    have z : θ L f' (Pi.single 0 w) m = 0 := by
      refine Submodule.span_induction (p := fun f' _ => θ L f' (Pi.single 0 w) m = 0) ?_ (by simp)
        (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) a
      rintro _ ⟨x, hx, rfl⟩
      have := Finset.le_sup (f := r) hx
      exact hr x 1 _ (fun n hn => Pi.single_eq_of_ne (by omega) _) m (by omega)
    have := (Ideal.Quotient.eq.1 ((e1 f).symm.trans b.symm)) (Pi.single 0 w) (fun n => by
      cases n
      · exact hw
      · exact zero_mem _) m
    rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, z, sub_zero] at this
  · obtain ⟨c, hc⟩ := tr (j + 1)
    have : pw (j + 1) = ab ((of fun a b : ι => FreeAlgebra.ι ℂ (a, b)) ^ (j + 1)).trace := by
      refine Eq.symm ((map_tr (ab (ι := ι)).toRingHom _ _).trans ?_)
      unfold pw; congr 2; ext1 a b; exact ab_ι _
    rw [this, e1]
    refine mI _ j (algebraMap ℂ _ c) ((map_tr (θ L).toRingHom _ _).trans ?_) fun m x hx =>
      monotone_nat_of_le_succ mono (Nat.le_add_right _ _) ((F m).smul_mem c hx)
    have : ∀ j : ℕ, ((of fun a b : ι => FreeAlgebra.ι ℂ (a, b)).map (θ L).toRingHom) ^ j =
        of fun a b => sh ^ j * cw ((ElementaryImageMatrix L ^ j) a b) := fun j => by
      induction j with
      | zero => ext1 a b; simp [one_apply, apply_ite cw]
      | succ j ih =>
        ext1 a b
        rw [pow_succ, ih, pow_succ (ElementaryImageMatrix L), mul_apply, of_apply, mul_apply, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [of_apply, map_apply, of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, θ_ι, (commute_sh_cw _).symm.mul_mul_mul_comm, map_mul, pow_succ]; rfl
    rw [this, ← hc]; simp [trace, Finset.mul_sum]
  · have : lin Y = ab (∑ p : ι × ι, Y p.1 p.2 • FreeAlgebra.ι ℂ p) := by simp [lin, ab_ι]
    rw [this, e1]
    refine mI _ 0 (L Y) ?_ (hK Y hY)
    conv_rhs => rw [← sum_single Y]
    simp only [map_sum, map_smul, θ_ι, Finset.mul_sum, zero_add, pow_one, mul_smul_comm]
end rees
variable {π : UnitaryContinuousRep (UC S)} (d : Diff π)
def rK (k : RealUnitaryMaximalCompact S) : Module.End ℂ d.D := (π.ρ k.1).toLinearEquiv.toLinearMap.restrict (d.compact_stable k.1 k.2)
theorem rK_mul (k k' : RealUnitaryMaximalCompact S) (u) : rK d (k * k') u = rK d k (rK d k' u) := Subtype.ext (π.mul _ _ _)
theorem rK_one (u) : rK d 1 u = u := Subtype.ext (π.one _)
theorem rK_adj (k : RealUnitaryMaximalCompact S) (x y : d.D) : ⟪rK d k x, y⟫_ℂ = ⟪x, rK d k⁻¹ y⟫_ℂ := π.adj _ _ _
theorem mat_inv_eq_conjTranspose_of_mem {k : UC S} (hk : k ∈ RealUnitaryMaximalCompact S) : mat k⁻¹ = (mat k)ᴴ := by
  rw [← Matrix.mul_one (mat k⁻¹), ← mem_realUnitaryMaximalCompact.1 hk, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul]
theorem isOneParameterSubgroup_conj {X : Matrix ι ι ℂ} {γ : ℝ → UC S} (h : IsOneParameterSubgroup₂ X γ) (g : UC S) :
    IsOneParameterSubgroup₂ (mat g * X * mat g⁻¹) fun t => g * γ t * g⁻¹ := fun t => by
  rw [mat_mul, mat_mul, h]
  exact (Matrix.exp_units_conj g.1 _).symm.trans (by simp [mat])
theorem L_K (hS : IsHermitianInvolution S) (k : RealUnitaryMaximalCompact S) (X) (u : d.D) : rK d k (d.L X u) = d.L (mat k.1 * X * (mat k.1)ᴴ) (rK d k u) := by
  induction X using gl_ind hS with
  | h X hX =>
    obtain ⟨γ, h⟩ := exists_isOneParameterSubgroup hS hX
    have a := d.der _ _ (isOneParameterSubgroup_conj h k.1) (rK d k u)
    rw [mat_inv_eq_conjTranspose_of_mem k.2] at a
    refine Subtype.ext ((((π.L k.1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (d.der _ _ h u)).unique
      (a.congr_of_eventuallyEq (.of_forall fun t => ?_)))
    show π.ρ _ (π.ρ _ _) = π.ρ _ (π.ρ _ _)
    rw [← π.mul, ← π.mul, inv_mul_cancel_right]; rfl
  | a X Y _ _ a b => simp [Matrix.mul_add, Matrix.add_mul, a, b]
theorem L_skew (hS : IsHermitianInvolution S) {X} (hX : InUnitaryLieAlgebra S X) (u v : d.D) : ⟪d.L X v, u⟫_ℂ = -⟪v, d.L X u⟫_ℂ := by
  obtain ⟨γ, h⟩ := exists_isOneParameterSubgroup hS hX
  have := ((d.der _ _ h v).inner ℂ (d.der _ _ h u)).unique ((hasDerivAt_const (0 : ℝ) ⟪v.1, u.1⟫_ℂ).congr_of_eventuallyEq
    (.of_forall fun t => (π.ρ _).inner_map_map _ _))
  simp only [h.zero, π.one] at this
  exact eq_neg_of_add_eq_zero_right this
theorem L_adj (hS : IsHermitianInvolution S) (X) (u v : d.D) : ⟪d.L X v, u⟫_ℂ = ⟪v, d.L (stS S X) u⟫_ℂ := by
  induction X using gl_ind hS with
  | h X hX => rw [(inUnitaryLieAlgebra_iff hS).1 hX, L_skew d hS hX, map_neg, LinearMap.neg_apply, inner_neg_right]
  | a X Y _ _ a b =>
    simp only [stS_add, stS_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, a, b]; rfl
theorem L_der {X γ} (h : IsOneParameterSubgroup₂ X γ) (u : d.D) (s : ℝ) :
    HasDerivAt (fun t => π.ρ (γ t) u.1) (π.ρ (γ s) (d.L X u).1) s := by
  have h' := d.der _ _ h u
  rw [← sub_self s] at h'
  refine (((π.L (γ s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h'.comp_sub_const s s)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  show _ = π.ρ _ (π.ρ _ _)
  rw [← π.mul, ← h.add, add_sub_cancel]
def InCompactLieAlgebra (S Y : Matrix ι ι ℂ) : Prop := Yᴴ = -Y ∧ S * Y = Y * S
theorem InCompactLieAlgebra.inG {Y} (h : InCompactLieAlgebra S Y) : InUnitaryLieAlgebra S Y := by rw [InUnitaryLieAlgebra, h.1, Matrix.mul_neg, h.2, add_neg_cancel]
theorem InCompactLieAlgebra.mem {Y} (h : InCompactLieAlgebra S Y) {γ : ℝ → UC S} (hγ : IsOneParameterSubgroup₂ Y γ) (t) : γ t ∈ RealUnitaryMaximalCompact S := mem_realUnitaryMaximalCompact.2 (by
  rw [hγ, ← Matrix.exp_conjTranspose, conjTranspose_smul, h.1, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Y)).neg_right, add_neg_cancel, NormedSpace.exp_zero])
theorem k_dec (hS : IsHermitianInvolution S) {Y : Matrix ι ι ℂ} (h : S * Y = Y * S) : ∃ A B, InCompactLieAlgebra S A ∧ InCompactLieAlgebra S B ∧ Y = A + Complex.I • B := by
  have h' : S * Yᴴ = Yᴴ * S := by simpa [hS.h] using congrArg conjTranspose h.symm
  refine ⟨(1 / 2 : ℂ) • (Y - Yᴴ), (-Complex.I / 2) • (Y + Yᴴ), ⟨by simp; module, ?_⟩, ⟨by simp; module, ?_⟩, ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h, h']
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h, h']
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]; module
theorem k_st (hS : IsHermitianInvolution S) {U : Submodule ℂ d.D} [FiniteDimensional ℂ U] (hU : ∀ k, ∀ x ∈ U, rK d k x ∈ U)
    {Y} (h : S * Y = Y * S) : ∀ x ∈ U, d.L Y x ∈ U := fun x hx => by
  have k : ∀ A, InCompactLieAlgebra S A → d.L A x ∈ U := fun A hA => by
    obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup hS hA.inG
    have m : ∀ t, π.ρ (γ t) x.1 ∈ U.map d.D.subtype := fun t => ⟨_, hU ⟨_, hA.mem hγ t⟩ x hx, rfl⟩
    obtain ⟨y, a, b⟩ : (d.L A x).1 ∈ U.map d.D.subtype := (U.map d.D.subtype).closed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope_zero.1 (d.der _ _ hγ x))
      (.of_forall fun t => (U.map d.D.subtype).smul_of_tower_mem _ (sub_mem (m _) (m _)))
    rwa [← show y = _ from Subtype.ext b]
  obtain ⟨A, B, a, b, rfl⟩ := k_dec hS h
  rw [map_add, map_smul]
  exact U.add_mem (k A a) (U.smul_mem _ (k B b))
def sp (u : d.D) : Submodule ℂ d.D := Submodule.span ℂ (range fun k => rK d k u)
instance finiteDimensional_orbitSpan (u : d.D) : FiniteDimensional ℂ (sp d u) := by
  have : FiniteDimensional ℂ _ := d.kf _ u.2
  have : FiniteDimensional ℂ ((sp d u).map d.D.subtype) := Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ ((fun k => π.ρ k u.1) '' (RealUnitaryMaximalCompact S : Set (UC S)))) (by
      rw [sp, Submodule.map_span_le]; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k.1, k.2, rfl⟩)
  exact (Submodule.equivMapOfInjective _ d.D.injective_subtype _).symm.finiteDimensional
theorem rK_mem_sp (u : d.D) (k) : ∀ x ∈ sp d u, rK d k x ∈ sp d u :=
  (Submodule.span_le (p := (sp d u).comap (rK d k))).2 (by
    rintro _ ⟨k', rfl⟩; exact Submodule.subset_span ⟨k * k', rK_mul d _ _ _⟩)
theorem self_mem_sp₂ (u : d.D) : u ∈ sp d u := Submodule.subset_span ⟨1, rK_one d u⟩
end UnitaryWhittaker.Adm
end
end
section
open Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {π : UnitaryContinuousRep (UC S)} (d : Diff π)
def MatrixUnitOperator₃ (p : ι × ι) : Module.End ℂ d.D := d.L (single p.1 p.2 1)
theorem L_sum (X : Matrix ι ι ℂ) (u) : d.L X u = ∑ p : ι × ι, X p.1 p.2 • MatrixUnitOperator₃ d p u := by
  conv_lhs => rw [← sum_single X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, MatrixUnitOperator₃]
def act : List (ι × ι) → Module.End ℂ d.D
  | [] => 1
  | p :: l => act l * MatrixUnitOperator₃ d p
theorem act_snoc (p) : ∀ l, act d (l ++ [p]) = MatrixUnitOperator₃ d p * act d l
  | [] => by simp [act]
  | q :: l => by rw [List.cons_append, act, act_snoc p l, act, mul_assoc]
def WordLengthFiltration₂ (W : Submodule ℂ d.D) (m : ℕ) : Submodule ℂ d.D := ⨆ l : {l : List (ι × ι) | l.length < m}, W.map (act d l.1)
variable {W : Submodule ℂ d.D}
instance FiniteDimensional_wordLengthFiltration [FiniteDimensional ℂ W] (m) : FiniteDimensional ℂ (WordLengthFiltration₂ d W m) :=
  have := (List.finite_length_lt (ι × ι) m).to_subtype
  Submodule.finiteDimensional_iSup _
theorem act_mem_wordLengthFiltration {m l w} (h : l.length < m) (hw : w ∈ W) : act d l w ∈ WordLengthFiltration₂ d W m :=
  Submodule.mem_iSup_of_mem (⟨l, h⟩ : {l : List (ι × ι) | l.length < m}) ⟨w, hw, rfl⟩
theorem Vf_le_of_act_mem {m} {U : Submodule ℂ d.D} (h : ∀ l, l.length < m → ∀ w ∈ W, act d l w ∈ U) : WordLengthFiltration₂ d W m ≤ U :=
  iSup_le fun l => by rintro _ ⟨w, hw, rfl⟩; exact h _ l.2 w hw
theorem Vf_le_succ (m) : WordLengthFiltration₂ d W m ≤ WordLengthFiltration₂ d W (m + 1) := Vf_le_of_act_mem d fun _ h _ hw => act_mem_wordLengthFiltration d (by omega) hw
theorem L_mem_Vf_succ (X m) : ∀ x ∈ WordLengthFiltration₂ d W m, d.L X x ∈ WordLengthFiltration₂ d W (m + 1) :=
  Vf_le_of_act_mem d (U := (WordLengthFiltration₂ d W (m + 1)).comap (d.L X)) fun l h w hw => by
    rw [Submodule.mem_comap, L_sum]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    rw [← Module.End.mul_apply, ← act_snoc]; exact act_mem_wordLengthFiltration d (by simpa using h) hw
theorem rK_mem_Vf (hS : IsHermitianInvolution S) (hW : ∀ k, ∀ x ∈ W, rK d k x ∈ W) (m k) : ∀ x ∈ WordLengthFiltration₂ d W m, rK d k x ∈ WordLengthFiltration₂ d W m := by
  have : ∀ (l : List (ι × ι)) j w, rK d k w ∈ WordLengthFiltration₂ d W j → rK d k (act d l w) ∈ WordLengthFiltration₂ d W (j + l.length) := fun l => by
    induction l with
    | nil => exact fun _ _ h => h
    | cons p l ih =>
      intro j w h
      rw [List.length_cons, show j + (l.length + 1) = j + 1 + l.length by omega]
      exact ih _ _ (by rw [MatrixUnitOperator₃, L_K d hS]; exact L_mem_Vf_succ d _ _ _ h)
  exact Vf_le_of_act_mem d (U := (WordLengthFiltration₂ d W m).comap (rK d k)) fun l h w hw =>
    monotone_nat_of_le_succ (Vf_le_succ d) (by omega) (this l 1 w (act_mem_wordLengthFiltration d (l := []) one_pos (hW k w hw)))
def gam (y : d.D) : ℕ → d.D → Fr ι
  | 0, w => algebraMap ℂ _ ⟪w, y⟫_ℂ
  | m + 1, w => ∑ p, gam y m (MatrixUnitOperator₃ d p w) * FreeAlgebra.ι ℂ p
def qq (y : d.D) : ℕ → d.D → ℝ
  | 0, w => ‖⟪y, w⟫_ℂ‖ ^ 2
  | m + 1, w => ∑ p, qq y m (MatrixUnitOperator₃ d p w)
theorem gam_ev (y : d.D) (Z : Matrix ι ι ℂ) : ∀ m w, ev Z (ab (gam d y m w)) = ⟪(d.L Zᴴ ^ m) w, y⟫_ℂ
  | 0, w => by simp [gam]
  | m + 1, w => by
    rw [gam, pow_succ, Module.End.mul_apply, L_sum d _ w]
    simp only [map_sum, map_mul, gam_ev y Z m, ab_ι, ev_X, map_smul, sum_inner, inner_smul_left, conjTranspose_apply]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
theorem gam_θ (y : d.D) : ∀ m j w, ⟪y, θ d.L (gam d y m w) (Pi.single j w) (j + m)⟫_ℂ = qq d y m w
  | 0, j, w => by
    rw [gam, AlgHom.commutes, qq, ← inner_conj_symm w y, Module.algebraMap_end_apply, Pi.smul_apply, add_zero,
      Pi.single_eq_same, inner_smul_right, Complex.conj_mul', Complex.ofReal_pow]
  | m + 1, j, w => by
    rw [gam, qq, map_sum, LinearMap.sum_apply, Finset.sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : θ d.L (FreeAlgebra.ι ℂ p) (Pi.single j w) = Pi.single (j + 1) (MatrixUnitOperator₃ d p w) := by
      rw [θ_ι]; funext n
      cases n with
      | zero => rfl
      | succ n =>
        show MatrixUnitOperator₃ d p (Pi.single (M := fun _ => d.D) j w n) = _
        simp only [Pi.single_apply, Nat.add_right_cancel_iff]
        split_ifs <;> simp
    rw [map_mul, Module.End.mul_apply, this, show j + (m + 1) = j + 1 + m by omega, gam_θ y m]
theorem wordSquareSum_nonneg (y : d.D) : ∀ m w, 0 ≤ qq d y m w
  | 0, _ => sq_nonneg _
  | m + 1, _ => Finset.sum_nonneg fun _ _ => wordSquareSum_nonneg y m _
theorem wordSquareSum_eq_zero (y : d.D) : ∀ (l : List (ι × ι)) w, qq d y l.length w = 0 → ⟪y, act d l w⟫_ℂ = 0
  | [], w, h => by simpa [qq, act] using h
  | p :: l, w, h => wordSquareSum_eq_zero y l _ ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => wordSquareSum_nonneg d y _ _).1 h p (Finset.mem_univ _))
theorem coef_fd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type} (f : K → E)
    [FiniteDimensional ℂ (Submodule.span ℂ (range f))] :
    ∃ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T ∧ ∀ x, (fun k => ⟪x, f k⟫_ℂ) ∈ T := by
  let Φ : (Submodule.span ℂ (range f) →ₗ[ℂ] ℂ) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun l k => l ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨LinearMap.range Φ, inferInstance, fun x => ⟨(innerSL ℂ x).toLinearMap.comp (Submodule.subtype _), rfl⟩⟩
theorem cov_p (hS : IsHermitianInvolution S) (Z) (k : RealUnitaryMaximalCompact S) :
    ∀ (n : ℕ) u, (d.L (mat k.1 * Z * (mat k.1)ᴴ) ^ n) (rK d k u) = rK d k ((d.L Z ^ n) u) := fun n u => by
    induction n with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, ← L_K d hS, Module.End.mul_apply]
theorem cov_e1 (hW : ∀ k, ∀ x ∈ W, rK d k x ∈ W) {J : Type} [Fintype J] (b : OrthonormalBasis J ℂ W) (k : RealUnitaryMaximalCompact S) {w} (hw : w ∈ W) :
    ∑ a, ⟪(b a).1, rK d k⁻¹ w⟫_ℂ • (b a).1 = rK d k⁻¹ w := by
    have := congrArg W.subtype (b.sum_repr' ⟨_, hW k⁻¹ w hw⟩)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, Submodule.coe_inner] using this
theorem cov_e2 (k : RealUnitaryMaximalCompact S) (w) : w = rK d k (rK d k⁻¹ w) := by rw [← rK_mul, mul_inv_cancel, rK_one]
theorem cov_e3 {J : Type} [Fintype J] (b : J → d.D) (k : RealUnitaryMaximalCompact S) (T : Module.End ℂ d.D) (w y) :
    ⟪T (∑ a, ⟪b a, rK d k⁻¹ w⟫_ℂ • b a), y⟫_ℂ = ∑ a, ⟪w, rK d k (b a)⟫_ℂ * ⟪T (b a), y⟫_ℂ := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, inner_smul_left, ← rK_adj d k (b a) w, inner_conj_symm]
theorem cov (hS : IsHermitianInvolution S) (hW : ∀ k, ∀ x ∈ W, rK d k x ∈ W) {J : Type} [Fintype J] (b : OrthonormalBasis J ℂ W)
    {Z : Matrix ι ι ℂ} (hZ : Zᴴ = Z) (k : RealUnitaryMaximalCompact S) (y : d.D) (m : ℕ) {w} (hw : w ∈ W) :
    ev (mat k.1 * Z * (mat k.1)ᴴ) (ab (gam d y m w)) =
      ∑ a, ⟪w, rK d k (b a).1⟫_ℂ * ⟪(d.L Z ^ m) (b a).1, rK d k⁻¹ y⟫_ℂ := by
  have e : (mat k.1 * Z * (mat k.1)ᴴ)ᴴ = mat k.1 * Z * (mat k.1)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ, Matrix.mul_assoc]
  have a := cov_p d hS Z k m (rK d k⁻¹ w)
  rw [← cov_e2] at a
  rw [gam_ev, e, a, rK_adj d k, ← cov_e3 d (fun a => (b a).1), cov_e1 d hW b k hw]
theorem adm (hS : IsHermitianInvolution S) (tr : ∀ k, ∃ c : ℂ, (ElementaryImageMatrix d.L ^ k).trace = algebraMap ℂ _ c) [FiniteDimensional ℂ W]
    (hW : ∀ k, ∀ x ∈ W, rK d k x ∈ W) (T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ)) [FiniteDimensional ℂ T] :
    ∃ m, ∀ n, ∀ x ∈ WordLengthFiltration₂ d W n, (∀ z, (fun k : RealUnitaryMaximalCompact S => ⟪z, rK d k⁻¹ x⟫_ℂ) ∈ T) → x ∈ WordLengthFiltration₂ d W m := by
  let b := stdOrthonormalBasis ℂ W
  choose T1 f1 h1 using fun a => @coef_fd _ _ _ _ (fun k => rK d k (b a).1) (finiteDimensional_orbitSpan d _)
  let T' := (⨆ a, T1 a) * T
  have : FiniteDimensional ℂ T' := Module.Finite.iff_fg.2
    ((Module.Finite.iff_fg.1 inferInstance).mul (Module.Finite.iff_fg.1 inferInstance))
  obtain ⟨m0, h⟩ := rees d.L hS d.br tr (Vf_le_succ d (W := W)) (L_mem_Vf_succ d)
    (fun Y hY m => k_st d hS (fun k => rK_mem_Vf d hS hW m k) hY) T'
  have step : ∀ m, m0 ≤ m → ∀ x ∈ WordLengthFiltration₂ d W (m + 1), (∀ z, (fun k : RealUnitaryMaximalCompact S => ⟪z, rK d k⁻¹ x⟫_ℂ) ∈ T) → x ∈ WordLengthFiltration₂ d W m := by
    intro m hm x hx hT
    have := FiniteDimensional.complete ℂ (WordLengthFiltration₂ d W m)
    let P := (WordLengthFiltration₂ d W m).starProjection
    have PK : ∀ k x, P (rK d k x) = rK d k (P x) := fun k x =>
      Submodule.eq_starProjection_of_mem_orthogonal (rK_mem_Vf d hS hW _ _ _ ((WordLengthFiltration₂ d W m).starProjection_apply_mem x)) (by
        rw [← map_sub]
        refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
        rw [rK_adj]
        exact (Submodule.mem_orthogonal' _ _).1 ((WordLengthFiltration₂ d W m).sub_starProjection_mem_orthogonal x) _ (rK_mem_Vf d hS hW _ _ _ hu))
    have yo := (Submodule.mem_orthogonal' _ _).1 ((WordLengthFiltration₂ d W m).sub_starProjection_mem_orthogonal x)
    have yT : ∀ z, (fun k : RealUnitaryMaximalCompact S => ⟪z, rK d k⁻¹ (x - P x)⟫_ℂ) ∈ T := fun z => by
      simp only [map_sub, inner_sub_right, ← PK, P, ← Submodule.inner_starProjection_left_eq_right]
      exact T.sub_mem (hT z) (hT _)
    have ym : x - P x ∈ WordLengthFiltration₂ d W (m + 1) := sub_mem hx (Vf_le_succ d _ ((WordLengthFiltration₂ d W m).starProjection_apply_mem x))
    have e : x - P x = 0 := by
      generalize x - P x = y at *
      refine inner_self_eq_zero (𝕜 := ℂ).1 (Vf_le_of_act_mem d (U := LinearMap.ker (innerSL ℂ y).toLinearMap) (fun l hl w hw => ?_) ym)
      rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | hl
      swap
      · exact yo _ (act_mem_wordLengthFiltration d hl hw)
      refine wordSquareSum_eq_zero d y l w (Complex.ofReal_injective ((gam_θ d y _ 0 w).symm.trans ?_))
      rw [zero_add]
      refine yo _ (h _ (fun Z hZ _ => ?_) w (act_mem_wordLengthFiltration d (l := []) one_pos hw) _ hm)
      rw [funext fun k => cov d hS hW b hZ k y l.length hw, ← Finset.sum_fn]
      exact Submodule.sum_mem _ fun a _ => Submodule.mul_mem_mul (Submodule.mem_iSup_of_mem a (h1 a w)) (yT _)
    rw [sub_eq_zero.1 e]; exact (WordLengthFiltration₂ d W m).starProjection_apply_mem x
  refine ⟨m0, fun n x hx hT => ?_⟩
  induction n with
  | zero => exact monotone_nat_of_le_succ (Vf_le_succ d) (Nat.zero_le _) hx
  | succ n ih =>
    by_cases hn : m0 ≤ n
    · exact ih (step n hn x hx hT)
    · exact monotone_nat_of_le_succ (Vf_le_succ d) (by omega) hx
end UnitaryWhittaker.Adm
end
end
