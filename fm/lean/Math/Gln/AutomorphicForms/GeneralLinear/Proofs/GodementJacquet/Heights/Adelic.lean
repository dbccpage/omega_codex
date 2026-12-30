import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.MatrixNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.AdelicHeight
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localMatrixSize_eq_max (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v x = max 1 (max (sn x.val) (sn x.inv)) := rfl

theorem one_le_localMatrixSize₂ (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : 1 ≤ localMatrixSize v x := le_max_left _ _

theorem szv_eq_one_of_mem_KO (hC : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : localMatrixSize v x = 1 := by
  have h := (hC.ko v x).1 hx
  exact le_antisymm (max_le le_rfl (max_le ((entrySupNorm_le_iff zero_le_one).2 fun a b => (h a b).1)
    ((entrySupNorm_le_iff zero_le_one).2 fun a b => (h a b).2))) (one_le_localMatrixSize₂ v x)

theorem one_le_localMatrixSize (hC : AdelicGLComponentProperties k n) (v : Pl k) : localMatrixSize v (1 : GL (Fin n) (v.adicCompletion k)) = 1 :=
  szv_eq_one_of_mem_KO hC v 1 (Subgroup.one_mem _)

theorem localMatrixSize_mul_le₃ (hB : AdeleComponentProperties k) (v : Pl k) (x y : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v (x * y) ≤ localMatrixSize v x * localMatrixSize v y := by
  have hu : ∀ a b : v.adicCompletion k, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => ((hB.nrm v a).2.2 b).2
  have h1 := one_le_localMatrixSize₂ v x
  have h2 := one_le_localMatrixSize₂ v y
  have ax : sn x.val ≤ localMatrixSize v x := le_max_of_le_right (le_max_left _ _)
  have ax' : sn x.inv ≤ localMatrixSize v x := le_max_of_le_right (le_max_right _ _)
  have ay : sn y.val ≤ localMatrixSize v y := le_max_of_le_right (le_max_left _ _)
  have ay' : sn y.inv ≤ localMatrixSize v y := le_max_of_le_right (le_max_right _ _)
  rw [localMatrixSize_eq_max]
  refine max_le (one_le_mul_of_one_le_of_one_le h1 h2) (max_le ?_ ?_)
  · exact (entrySupNorm_mul_le hu x.val y.val).trans (mul_le_mul ax ay (entrySupNorm_nonneg _) (by linarith))
  · refine (entrySupNorm_mul_le hu y.inv x.inv).trans ?_
    rw [mul_comm (localMatrixSize v x)]; exact mul_le_mul ay' ax' (entrySupNorm_nonneg _) (by linarith)

theorem szv_mul_of_mem_KO (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (v : Pl k) (x y : GL (Fin n) (v.adicCompletion k)) (hy : y ∈ KO v n) :
    localMatrixSize v (x * y) = localMatrixSize v x := by
  apply le_antisymm
  · have := localMatrixSize_mul_le₃ hB v x y; rwa [szv_eq_one_of_mem_KO hC v y hy, mul_one] at this
  · have := localMatrixSize_mul_le₃ hB v (x * y) y⁻¹
    rwa [mul_inv_cancel_right, szv_eq_one_of_mem_KO hC v _ (Subgroup.inv_mem _ hy), mul_one] at this

theorem localMatrixSize_inv (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v x⁻¹ = localMatrixSize v x := by
  show max 1 (max (sn x.inv) (sn x.val)) = max 1 (max (sn x.val) (sn x.inv))
  rw [max_comm (sn x.inv)]

theorem szv_tinv_eq (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v (transposeInverse₃ x) = localMatrixSize v x := by
  show max 1 (max (sn x.invᵀ) (sn x.valᵀ)) = max 1 (max (sn x.val) (sn x.inv))
  rw [sn_transpose_eq, sn_transpose_eq, max_comm (sn x.inv)]

theorem szv_bl_le_mul {l : ℕ} (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (w : GL (Fin l) (v.adicCompletion k)) :
    localMatrixSize v (bl x w) ≤ localMatrixSize v x * localMatrixSize v w := by
  have h1 : sn (bl x w).val ≤ max (sn x.val) (sn w.val) := sn_fromBlocks_le_max x.val w.val
  have h2 : sn (bl x w).inv ≤ max (sn x.inv) (sn w.inv) := sn_fromBlocks_le_max x.inv w.inv
  have e1 : localMatrixSize v x ≤ localMatrixSize v x * localMatrixSize v w := le_mul_of_one_le_right (zero_le_one.trans (one_le_localMatrixSize₂ v x)) (one_le_localMatrixSize₂ v w)
  have e2 : localMatrixSize v w ≤ localMatrixSize v x * localMatrixSize v w := le_mul_of_one_le_left (zero_le_one.trans (one_le_localMatrixSize₂ v w)) (one_le_localMatrixSize₂ v x)
  have ax : sn x.val ≤ localMatrixSize v x := le_max_of_le_right (le_max_left _ _)
  have ax' : sn x.inv ≤ localMatrixSize v x := le_max_of_le_right (le_max_right _ _)
  have ay : sn w.val ≤ localMatrixSize v w := le_max_of_le_right (le_max_left _ _)
  have ay' : sn w.inv ≤ localMatrixSize v w := le_max_of_le_right (le_max_right _ _)
  rw [localMatrixSize_eq_max]
  exact max_le ((one_le_localMatrixSize₂ v x).trans e1) (max_le (h1.trans (max_le (ax.trans e1) (ay.trans e2)))
    (h2.trans (max_le (ax'.trans e1) (ay'.trans e2))))

def FiniteHeight₃ (g : G k n) : ℝ := ∏ᶠ v, localMatrixSize v (gv v g)

theorem adelicHeight_eq_mul_finiteHeight (g : G k n) : hh g = (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g)) * FiniteHeight₃ g := rfl

theorem fin_supp (hC : AdelicGLComponentProperties k n) (g : G k n) : (Function.mulSupport fun v => localMatrixSize v (gv v g)).Finite :=
  (Filter.eventually_cofinite.1 (hC.ae g)).subset fun v hv hK => hv (szv_eq_one_of_mem_KO hC v _ hK)

theorem fp_le {ι : Type} {f g h : ι → ℝ} (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (hh' : (Function.mulSupport h).Finite) (h0 : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i * h i) :
    ∏ᶠ i, f i ≤ (∏ᶠ i, g i) * ∏ᶠ i, h i := by
  classical
  have hs : ∀ i, i ∈ Function.mulSupport f ∨ i ∈ Function.mulSupport g ∨ i ∈ Function.mulSupport h →
      i ∈ ((hf.toFinset ∪ hg.toFinset ∪ hh'.toFinset : Finset ι) : Set ι) := by
    intro i hi; simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]; tauto
  rw [finprod_eq_prod_of_mulSupport_subset f fun i hi => hs i (Or.inl hi),
    finprod_eq_prod_of_mulSupport_subset g fun i hi => hs i (Or.inr (Or.inl hi)),
    finprod_eq_prod_of_mulSupport_subset h fun i hi => hs i (Or.inr (Or.inr hi)), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i

theorem one_le_P (hC : AdelicGLComponentProperties k n) (g : G k n) : 1 ≤ FiniteHeight₃ g := by
  classical
  rw [FiniteHeight₃, finprod_eq_prod_of_mulSupport_subset _ (fin_supp hC g).coe_toFinset.ge]
  simpa using Finset.prod_le_prod₀ (s := (fin_supp hC g).toFinset) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    fun v _ => one_le_localMatrixSize₂ v (gv v g)

theorem P_nonneg (hC : AdelicGLComponentProperties k n) (g : G k n) : 0 ≤ FiniteHeight₃ g := zero_le_one.trans (one_le_P hC g)

theorem P_mul (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (g h : G k n) : FiniteHeight₃ (g * h) ≤ FiniteHeight₃ g * FiniteHeight₃ h :=
  fp_le (fin_supp hC _) (fin_supp hC g) (fin_supp hC h) (fun v => zero_le_one.trans (one_le_localMatrixSize₂ v _))
    fun v => by rw [map_mul]; exact localMatrixSize_mul_le₃ hB v _ _

theorem finiteHeight_mul_of_mem_maximalCompact (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (g y : G k n) (hy : ∀ v, gv v y ∈ KO v n) : FiniteHeight₃ (g * y) = FiniteHeight₃ g :=
  finprod_congr fun v => by rw [map_mul, szv_mul_of_mem_KO hB hC v _ _ (hy v)]

theorem P_inv (g : G k n) : FiniteHeight₃ g⁻¹ = FiniteHeight₃ g := finprod_congr fun v => by rw [map_inv, localMatrixSize_inv]

theorem P_cont (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) : Continuous (FiniteHeight₃ : G k n → ℝ) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have ht : Tendsto (fun h : G k n => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g⁻¹).tendsto g
  refine (continuousAt_const : ContinuousAt (fun _ : G k n => FiniteHeight₃ g) g).congr ((ht.eventually (hC.opn 1 1 one_pos)).mono fun h hN => ?_)
  have hN' : Near Set.univ 1 1 (g⁻¹ * h) := hN
  have := finiteHeight_mul_of_mem_maximalCompact hB hC g (g⁻¹ * h) fun v => (hN'.2.2 v).1
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem archimedeanSize_nonneg (y : GL (Fin n) (EE k)) : 0 ≤ ConverseTheoremPreliminaries.nm y := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem archimedeanSize_inv (y : GL (Fin n) (EE k)) : ConverseTheoremPreliminaries.nm y⁻¹ = ConverseTheoremPreliminaries.nm y := by
  show ‖y.inv‖ + ‖y.val‖ = ‖y.val‖ + ‖y.inv‖
  exact add_comm _ _

theorem one_add_archimedeanSize_mul_le (y z : GL (Fin n) (EE k)) : 1 + ConverseTheoremPreliminaries.nm (y * z) ≤ (1 + ConverseTheoremPreliminaries.nm y) * (1 + ConverseTheoremPreliminaries.nm z) := by
  have h1 : ‖(y * z).val‖ ≤ ‖y.val‖ * ‖z.val‖ := by rw [Units.val_mul]; exact norm_mul_le _ _
  have h2 : ‖(y * z).inv‖ ≤ ‖z.inv‖ * ‖y.inv‖ := by show ‖z.inv * y.inv‖ ≤ _; exact norm_mul_le _ _
  have a1 := norm_nonneg y.val
  have a2 := norm_nonneg y.inv
  have a3 := norm_nonneg z.val
  have a4 := norm_nonneg z.inv
  show 1 + (‖(y * z).val‖ + ‖(y * z).inv‖) ≤ (1 + (‖y.val‖ + ‖y.inv‖)) * (1 + (‖z.val‖ + ‖z.inv‖))
  nlinarith [mul_nonneg a1 a4, mul_nonneg a2 a3]

theorem archimedeanSize_transposeInv_le (y : GL (Fin n) (EE k)) : ConverseTheoremPreliminaries.nm (transposeInverse₃ y) ≤ n * ConverseTheoremPreliminaries.nm y := by
  show ‖y.invᵀ‖ + ‖y.valᵀ‖ ≤ n * (‖y.val‖ + ‖y.inv‖)
  have h1 := op_transpose y.inv
  have h2 := op_transpose y.val
  simp only [Fintype.card_fin] at h1 h2
  linarith

theorem one_add_nm_bl_le_mul {l : ℕ} (y : GL (Fin n) (EE k)) (z : GL (Fin l) (EE k)) : 1 + ConverseTheoremPreliminaries.nm (bl y z) ≤ (1 + ConverseTheoremPreliminaries.nm y) * (1 + ConverseTheoremPreliminaries.nm z) := by
  have h1 : ‖(bl y z).val‖ ≤ ‖y.val‖ + ‖z.val‖ := op_blk y.val z.val
  have h2 : ‖(bl y z).inv‖ ≤ ‖y.inv‖ + ‖z.inv‖ := op_blk y.inv z.inv
  have a1 : 0 ≤ ‖y.val‖ + ‖y.inv‖ := archimedeanSize_nonneg y
  have a2 : 0 ≤ ‖z.val‖ + ‖z.inv‖ := archimedeanSize_nonneg z
  show 1 + (‖(bl y z).val‖ + ‖(bl y z).inv‖) ≤ (1 + (‖y.val‖ + ‖y.inv‖)) * (1 + (‖z.val‖ + ‖z.inv‖))
  nlinarith [mul_nonneg a1 a2]

theorem hh_cont (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) : Continuous (hh : G k n → ℝ) := by
  have hn : Continuous (ConverseTheoremPreliminaries.nm : GL (Fin n) (EE k) → ℝ) := by
    show Continuous fun y : GL (Fin n) (EE k) => ‖y.val‖ + ‖y.inv‖
    exact (continuous_norm.comp Units.continuous_val).add (continuous_norm.comp Units.continuous_coe_inv)
  show Continuous fun g : G k n => (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g)) * FiniteHeight₃ g
  exact (continuous_const.add (hn.comp hC.cont.1)).mul (P_cont hB hC)

theorem norm_one_mixedSpace_le : ‖(1 : EE k)‖ ≤ 1 := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_⟩ <;> simp

theorem norm_algebraMap_EE_le_abs (r : ℝ) : ‖algebraMap ℝ (EE k) r‖ ≤ |r| := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg r) norm_one_mixedSpace_le

theorem norm_one_matrix_mixedSpace_le : ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ ≤ 1 := by
  rw [← diagonal_one]; exact op_diag _ 1 zero_le_one fun _ => norm_one_mixedSpace_le

theorem archimedeanSize_one_le_two : ConverseTheoremPreliminaries.nm (1 : GL (Fin n) (EE k)) ≤ 2 := by
  show ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ ≤ 2
  linarith [norm_one_matrix_mixedSpace_le (k := k) (n := n)]

theorem ginf_dg_val_eq_diagonal (t : Fin n → (Ad k)ˣ) : (glInfiniteComponent (dg t)).val = diagonal fun i => pinf (t i).val := by
  refine Matrix.ext fun a b => ?_
  show pinf (diagonal (fun i => (t i : Ad k)) a b) = _
  by_cases h : a = b
  · subst h; simp
  · simp [diagonal_apply_ne _ h]

theorem ginf_dg_inv_eq_diagonal (t : Fin n → (Ad k)ˣ) : (glInfiniteComponent (dg t)).inv = diagonal fun i => pinf ((t i)⁻¹ : (Ad k)ˣ).val := by
  refine Matrix.ext fun a b => ?_
  show pinf (diagonal (fun i => ((t i)⁻¹ : (Ad k)ˣ).val) a b) = _
  by_cases h : a = b
  · subst h; simp
  · simp [diagonal_apply_ne _ h]

theorem gv_dg_mem_KO (hC : AdelicGLComponentProperties k n) (v : Pl k) (t : Fin n → (Ad k)ˣ) (h1 : ∀ i, pv v (t i).val = 1)
    (h2 : ∀ i, pv v ((t i)⁻¹ : (Ad k)ˣ).val = 1) : gv v (dg t) ∈ KO v n := by
  refine (hC.ko v _).2 fun a b => ⟨?_, ?_⟩
  · show ‖pv v (diagonal (fun i => (t i : Ad k)) a b)‖ ≤ 1
    by_cases h : a = b
    · subst h; simp [h1]
    · simp [diagonal_apply_ne _ h]
  · show ‖pv v (diagonal (fun i => ((t i)⁻¹ : (Ad k)ˣ).val) a b)‖ ≤ 1
    by_cases h : a = b
    · subst h; simp [h2]
    · simp [diagonal_apply_ne _ h]

theorem realScalarIdele_inv (hL : IdeleLogNormProperties k) (r : ℝ) : (RankinSelbergDefinitions.zr k r)⁻¹ = RankinSelbergDefinitions.zr k (-r) := by
  have h0 : RankinSelbergDefinitions.zr k 0 = 1 := by
    have h := hL.zr'.2 0 0
    rw [add_zero] at h
    exact (mul_left_cancel (a := RankinSelbergDefinitions.zr k 0) (b := 1) (c := RankinSelbergDefinitions.zr k 0) (by rw [mul_one]; exact h)).symm
  exact inv_eq_of_mul_eq_one_right (by rw [← hL.zr'.2, add_neg_cancel, h0])
end

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → AllBlockMatrixIdentities → St_ht := by
  intro base hw hbl k _ _ n
  have hB : AdeleComponentProperties k := base.bas k
  have hC : ∀ m, AdelicGLComponentProperties k m := fun m => base.cmp k m
  have hL : IdeleLogNormProperties k := base.ln k
  have ginf_t : ∀ g : G k n, glInfiniteComponent (transposeInverse₃ g) = transposeInverse₃ (glInfiniteComponent g) := fun g => ((hw (Ad k) n).2.2.2.2.2 (EE k) pinf).2 g
  have gv_t : ∀ (v : Pl k) (g : G k n), gv v (transposeInverse₃ g) = transposeInverse₃ (gv v g) := fun v g => ((hw (Ad k) n).2.2.2.2.2 _ (pv v)).2 g
  refine ⟨fun g => ⟨?_, ?_, ?_, fun h => ?_⟩, hh_cont hB (hC n), fun y => ?_, fun v x => ?_, fun x B hB0 hx => ?_, fun l a d => ?_⟩
  · rw [adelicHeight_eq_mul_finiteHeight]
    exact one_le_mul_of_one_le_of_one_le (by linarith [archimedeanSize_nonneg (glInfiniteComponent g)]) (one_le_P (hC n) g)
  · rw [adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, map_inv, archimedeanSize_inv, P_inv]
  · have hP : FiniteHeight₃ (transposeInverse₃ g) = FiniteHeight₃ g := finprod_congr fun v => by rw [gv_t, szv_tinv_eq]
    rw [adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, ginf_t, hP]
    have e1 := archimedeanSize_transposeInv_le (glInfiniteComponent g)
    have e2 := archimedeanSize_nonneg (glInfiniteComponent g)
    have e3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 + ConverseTheoremPreliminaries.nm (transposeInverse₃ (glInfiniteComponent g)) ≤ ((n : ℝ) + 1) * (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g)) := by nlinarith
    calc (1 + ConverseTheoremPreliminaries.nm (transposeInverse₃ (glInfiniteComponent g))) * FiniteHeight₃ g ≤ (((n : ℝ) + 1) * (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g))) * FiniteHeight₃ g :=
          mul_le_mul_of_nonneg_right key (P_nonneg (hC n) g)
      _ = ((n : ℝ) + 1) * ((1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g)) * FiniteHeight₃ g) := by ring
  · rw [adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, map_mul]
    calc (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g * glInfiniteComponent h)) * FiniteHeight₃ (g * h) ≤ ((1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent g)) * (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent h))) * (FiniteHeight₃ g * FiniteHeight₃ h) :=
          mul_le_mul (one_add_archimedeanSize_mul_le _ _) (P_mul hB (hC n) g h) (P_nonneg (hC n) _)
            (mul_nonneg (by linarith [archimedeanSize_nonneg (glInfiniteComponent g)]) (by linarith [archimedeanSize_nonneg (glInfiniteComponent h)]))
      _ = _ := by ring
  · have hP : FiniteHeight₃ (jE y) = 1 := by
      unfold FiniteHeight₃
      simp only [((hC n).jE y).2, one_le_localMatrixSize (hC n), finprod_one]
    rw [adelicHeight_eq_mul_finiteHeight, hP, ((hC n).jE y).1, mul_one]
  · have hP : FiniteHeight₃ (finitePlaceEmbedding v x) = localMatrixSize v x := by
      unfold FiniteHeight₃
      rw [finprod_eq_single _ v fun w hw => by rw [((hC n).jF v x).2.2 w hw, one_le_localMatrixSize (hC n)], ((hC n).jF v x).2.1]
    rw [adelicHeight_eq_mul_finiteHeight, hP, ((hC n).jF v x).1]
    have := archimedeanSize_one_le_two (k := k) (n := n)
    have := one_le_localMatrixSize₂ v x
    nlinarith
  · have hd : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
    have he : ∀ r : ℝ, |r| ≤ B → ‖pinf (RankinSelbergDefinitions.zr k r).val‖ ≤ Real.exp B := fun r hr => by
      rw [(hL.zr r).2.1]
      refine (norm_algebraMap_EE_le_abs _).trans ?_
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self r, abs_nonneg r]
    have hv : ‖(glInfiniteComponent (dg fun j => RankinSelbergDefinitions.zr k (x j))).val‖ ≤ Real.exp B := by
      rw [ginf_dg_val_eq_diagonal]; exact op_diag _ _ (Real.exp_pos B).le fun i => he _ (hx i)
    have hi : ‖(glInfiniteComponent (dg fun j => RankinSelbergDefinitions.zr k (x j))).inv‖ ≤ Real.exp B := by
      rw [ginf_dg_inv_eq_diagonal]
      refine op_diag _ _ (Real.exp_pos B).le fun i => ?_
      show ‖pinf ((RankinSelbergDefinitions.zr k (x i))⁻¹).val‖ ≤ _
      rw [realScalarIdele_inv hL]; exact he _ (by rw [abs_neg]; exact hx i)
    have hP : FiniteHeight₃ (dg fun j => RankinSelbergDefinitions.zr k (x j) : G k n) = 1 := by
      unfold FiniteHeight₃
      rw [finprod_congr fun v => szv_eq_one_of_mem_KO (hC n) v _ (gv_dg_mem_KO (hC n) v _ (fun i => (hL.zr (x i)).2.2 v)
        (fun i => by show pv v ((RankinSelbergDefinitions.zr k (x i))⁻¹).val = 1; rw [realScalarIdele_inv hL]; exact (hL.zr (-x i)).2.2 v)), finprod_one]
    rw [adelicHeight_eq_mul_finiteHeight, hP, mul_one]
    have h3 := Real.one_le_exp hB0
    show 1 + (‖(glInfiniteComponent (dg fun j => RankinSelbergDefinitions.zr k (x j))).val‖ + ‖(glInfiniteComponent (dg fun j => RankinSelbergDefinitions.zr k (x j))).inv‖) ≤ 3 * Real.exp B
    linarith
  · have e1 : glInfiniteComponent (bl a d) = bl (glInfiniteComponent a) (glInfiniteComponent d) := ((hbl (Ad k) n l).map (EE k) a d).1 pinf
    have e2 : ∀ v : Pl k, gv v (bl a d) = bl (gv v a) (gv v d) := fun v => ((hbl (Ad k) n l).map _ a d).1 (pv v)
    have hP : FiniteHeight₃ (bl a d) ≤ FiniteHeight₃ a * FiniteHeight₃ d :=
      fp_le (fin_supp (hC (n + l)) _) (fin_supp (hC n) a) (fin_supp (hC l) d) (fun v => zero_le_one.trans (one_le_localMatrixSize₂ v _))
        fun v => by rw [e2]; exact szv_bl_le_mul v _ _
    rw [adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, e1]
    calc (1 + ConverseTheoremPreliminaries.nm (bl (glInfiniteComponent a) (glInfiniteComponent d))) * FiniteHeight₃ (bl a d) ≤ ((1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent a)) * (1 + ConverseTheoremPreliminaries.nm (glInfiniteComponent d))) * (FiniteHeight₃ a * FiniteHeight₃ d) :=
          mul_le_mul (one_add_nm_bl_le_mul _ _) hP (P_nonneg (hC (n + l)) _)
            (mul_nonneg (by linarith [archimedeanSize_nonneg (glInfiniteComponent a)]) (by linarith [archimedeanSize_nonneg (glInfiniteComponent d)]))
      _ = _ := by ring

end GeneralLinearForms.GodementJacquet.AdelicHeight
