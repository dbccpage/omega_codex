import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07
import Gln.AbcConjecture.Foundations.JetTheory.DenseCore
import Gln.AbcConjecture.Foundations.JetTheory.IndependenceClass
import Gln.AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping
import Gln.AbcConjecture.Foundations.WittJets.ExactJets.Lifts

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Hadamard
variable {K : Type} [Field K] [Infinite K] {W : LeveledPartitionPartyModel K} {Γ : Type}

variable (W) in
theorem core : Nonempty (Core W) := exists_core (let ⟨a, h⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K); ⟨a, by simpa using h⟩) W
theorem wordClosure_isCone_isClosed_invariant : IsCone {y | HasWordLimitSteps W y} ∧ IsClosed {y | HasWordLimitSteps W y} ∧ ∀ (g : Ren) y, HasWordLimitSteps W y → HasWordLimitSteps W (g • y) := by
  obtain ⟨c⟩ := core W
  simp only [← c.range_inc]
  exact ⟨⟨⟨0, c.inc_zero⟩, by rintro t _ ⟨x, rfl⟩; exact ⟨_, c.inc_smul t x⟩, by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, c.inc_box x y⟩⟩,
    c.isometry_inc.isClosedEmbedding.isClosed_range, by rintro g _ ⟨x, rfl⟩; exact ⟨_, c.inc_g g x⟩⟩
theorem proj_eq_of_dist_le_on_wordClosure {Z : NameSampleSpace → Γ} {u v : W.M.F} (hu : HasWordLimitSteps W u) (hv : Fix Z v) (h : ∀ y, HasWordLimitSteps W y → Fix Z y → dist u v ≤ dist u y) : prZ Z u = v := by
  obtain ⟨a, b, c⟩ := wordClosure_isCone_isClosed_invariant (W := W)
  have k := a.cconv b
  have f := (cone_fix (X := W.M.F) Z).1.cconv (cone_fix Z).2
  refine (proj_unique f hv ((h _ (proj_mem k (prZ Z u)) fun g e => ?_).trans ?_)).symm
  · rw [g_proj g k, show g • prZ Z u = prZ Z u from proj_mem f u g e]
    congr 1
    exact Set.ext fun y => ⟨by rintro ⟨x, m, rfl⟩; exact c g x m, fun m => ⟨_, c g⁻¹ y m, smul_inv_smul g y⟩⟩
  · have := (proj_lip k).dist_le_mul u (prZ Z u)
    rwa [proj_eq_self k hu, NNReal.coe_one, one_mul] at this
theorem variableFil_mem_wordClosure {Z : NameSampleSpace → Γ} (h : Loc Z) : HasWordLimitSteps W (FZ W Z) := let ⟨c⟩ := core W; (c.range_inc _).1 ⟨_, c.inclusion_variableFiltration h⟩
theorem indep_finset_of_indepFamily_of_notMem {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z) {a : σ} {s : Finset σ} (n : a ∉ s) :
    Indep (Z a) fun ω (α : s) => Z α ω := by
  obtain ⟨g, I, d, k⟩ := h.exists_conj_dependsOn_disjoint_family
  have := (indep_of_disjoint (Z' := variableMap₂ g fun ω (α : s) => Z α ω) (I' := s.biUnion I) (k a)
    (fun _ _ e => funext fun α => k α fun i m => e i (by simpa using ⟨α.1, α.2, m⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i m => d (by rintro rfl; exact n m))).variableMap₄ g⁻¹
  rwa [← varMove_mul, ← varMove_mul, inv_mul_cancel] at this

theorem variableFil_laws : JetLimitLawsStatement := fun K _ _ W => by
  obtain ⟨c⟩ := core W
  refine ⟨fun Z h => ⟨norm_sq_varFiltration h, (inInvariantPolarCone_variableFiltration h).mean, fix_varFiltration h, variableFil_mem_wordClosure h, fun g => smul_varFiltration g h⟩, fun _ _ => inner_FZ_eq_entropy_of_funOf,
    fun _ _ a b => (dist_varFiltration_le a b).trans_eq (add_comm _ _), fun Z h => ?_, fun Z Z' Y f i => ?_⟩
  · obtain ⟨𝒦, f, m, -⟩ := N_flat (W := c.W') h fun α => ⟨inInvariantPolarCone_variableFiltration (h.1 α), fix_varFiltration (h.1 α)⟩
    have f' : FlatCone (c.inc '' 𝒦) := ⟨⟨0, f.zero, c.inc_zero⟩, by rintro t _ ⟨x, a, rfl⟩; exact ⟨_, f.smul t x a, c.inc_smul t x⟩,
      by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; exact ⟨_, f.box x a y b, c.inc_box x y⟩,
      by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ _ ⟨z, e, rfl⟩; simp only [← c.inc_box, (c.inner_norm_inclusion _ _).1, f.add x a y b z e]⟩
    have m' : ∀ α, FZ W (Z α) ∈ c.inc '' 𝒦 := fun α => ⟨_, m α, c.inclusion_variableFiltration (h.1 α)⟩
    refine ⟨_, f', m', fun α γ n => (varFiltration_pair ((indep_finset_of_indepFamily_of_notMem h (s := {γ}) (by simpa using n)).mono (funOf_refl _)
      fun _ _ e => congrFun e ⟨γ, by simp⟩)).2, fun s => ?_⟩
    induction s using Finset.induction with
    | empty => exact (finsetBoxSum_empty₃ _).trans ((varFiltration_const ()).symm.trans (varFiltration_congr (fun _ _ _ => rfl) fun _ _ _ => funext fun α => absurd α.2 (Finset.notMem_empty _)))
    | insert a s n ih =>
      rw [finsetBoxSum_insert f' n fun α _ => m' α, ih, ← (varFiltration_pair (indep_finset_of_indepFamily_of_notMem h n)).1]
      refine varFiltration_congr (fun _ _ e => Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun α => congrFun e ⟨α, by simp [α.2]⟩)) fun _ _ e => funext fun ⟨α, k⟩ => ?_
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨α, k⟩]
  · have l := i.2.1.funOf f
    have e := (varFiltration_pair (W := c.W') (i.symm.mono f (funOf_refl _))).1
    refine proj_eq_of_dist_le_on_wordClosure (variableFil_mem_wordClosure (l.pair i.1)) ((fix_varFiltration l).mono f) fun y a b => ?_
    obtain ⟨y, rfl⟩ := (c.range_inc y).2 a
    have n := inInvariantPolarCone_variableFiltration (W := c.W') i.1
    have := (N_prod_var i n (x' := 0) (fun _ _ => by simp) (by rwa [box_zero]) (fix_varFiltration i.1) (cone_fix _).1.zero ((fix_varFiltration l).mono f) ((c.fix_inc _ _).1 b)).1
    rw [← c.inclusion_variableFiltration l, ← c.inclusion_variableFiltration (l.pair i.1), c.isometry_inc.dist_eq, c.isometry_inc.dist_eq, e, dist_comm, dist_box_self, box_comm]
    rw [zero_box] at this
    exact abs_le_of_sq_le_sq' (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) dist_nonneg |>.2

theorem jetSystems_holds : SyStmt := fun A w => ⟨fun p h => Classical.indefiniteDescription _ (by
  refine (WittJets.exists_jets_hasExact (p := p.1) (A.res p) w (1 / 8) (AbuttingWindows p.1) (by norm_num) (by norm_num) (fun l m => ?_) (fun l m l' m' k => ?_) h).imp
    fun _ a => a.1.1
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 m
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact ⟨le_mul_of_one_le_right zero_le_two (one_le_pow₀ (by norm_num)), b⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 m).1
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 m').1
    have : i < i' := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 34 / 31)).1 (by linarith)
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 34 / 31) (Nat.succ_le_of_lt this)
    rw [pow_succ] at this
    unfold JetTheory.hi JetTheory.lo; linarith)⟩

end JetModuleSystems.U
