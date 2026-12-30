import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.PartialFlags
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {n : ℕ}

variable (E ι) in
theorem exists_kernel : ∃ κ : (ι → Adele E) → ℂ, Integrable κ ∧ HasCompactSupport (transform κ) ∧ ∫ z, κ z = 1 := by
  classical
  obtain ⟨f, s, c, d, -, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Metric.closedBall_mem_nhds (0 : mixedEmbedding.mixedSpace E) one_pos)
  have b := bruhat_basic ((c.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp d))
  let Φ : Adele E → ℂ := basic fun x => f x
  replace b : Bruhat fun y : Unit → Adele E => Φ (y ()) := b
  have e (x) : transform₁ (transform₁ Φ) x = Φ (-x) := by simpa only [transform_unit, Pi.neg_apply] using b.inversion fun _ => x
  have i := b.dual.integrable
  rw [transform_unit] at i
  replace i := ((volume_preserving_funUnique Unit (Adele E)).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := transform₁ Φ)).1 i
  refine ⟨fun y => ∏ i, transform₁ Φ (y i), .fintype_prod fun _ => i, .intro (isCompact_univ_pi fun _ => (isCompact_cube (r := 1)).neg) fun x h => ?_, ?_⟩
  · simp only [transform_prod fun _ => transform₁ Φ, e]
    contrapose! h
    intro i _
    have := ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))
    exact ⟨mem_closedBall_zero_iff.1 (s (subset_tsupport _ (Complex.ofReal_ne_zero.1 this.2))), this.1⟩
  · simp only [← transform_zero, transform_prod fun _ => transform₁ Φ, e]
    simp [Φ, basic, one]

theorem hasSum_kernel {κ : (ι → Adele E) → ℂ} (i : Integrable κ) {F : (Fin n → Adele E) → ℂ} (t : OnTorus F) {B} (b : ∀ x, ‖F x‖ ≤ B)
    (M : Matrix (Fin n) ι (Adele E)) (s : Summable fun ξ => transform κ (rat ξ ᵥ* M) * modes F ξ) :
    HasSum (fun ξ => transform κ (rat ξ ᵥ* M) * modes F ξ) (∫ z, κ z * F (-(M *ᵥ z))) := by
  have c : Continuous fun z : ι → Adele E => -(M *ᵥ z) := (continuous_const.matrix_mulVec continuous_id').fun_neg
  have u : OnTorus fun x => ∫ z, κ z * F (x + -(M *ᵥ z)) := ⟨continuous_of_dominated (fun x => i.1.mul (t.1.comp' (c.const_add x)).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (b _)) (i.norm.mul_const B) (.of_forall fun _ => (t.1.comp' (continuous_add_const _)).const_mul _),
    fun v x => by simp only [add_assoc, t.2]⟩
  have e : modes (fun x => ∫ z, κ z * F (x + -(M *ᵥ z))) = fun ξ => transform κ (rat ξ ᵥ* M) * modes F ξ := funext fun ξ => by
    rw [transform, ← integral_mul_const]
    simp only [modes, ← integral_mul_const, mul_assoc]
    rw [integral_integral_swap ((i.comp_snd _).mul_bdd (c := B) ((t.1.comp' (continuous_fst.fun_add c.snd')).fun_mul
      (continuous_coe_psi.comp' ((continuous_const (y := rat ξ)).dotProduct continuous_fst).fun_neg)).aestronglyMeasurable (.of_forall fun _ => by simpa using b _))]
    · refine congrArg _ (funext fun z => ?_)
      rw [integral_const_mul, ← integral_cell_add (f := fun x => F x * psi (-(rat ξ ⬝ᵥ x))) (fun v x => by
        simp [t.2, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]) (-(M *ᵥ z)), ← integral_const_mul (psi _ : ℂ)]
      refine congrArg _ (congrArg _ (funext fun x => ?_))
      rw [mul_left_comm, ← coe_psi_add, dotProduct_add, dotProduct_neg, dotProduct_mulVec]
      congr 3; ring
  simpa [e] using u.hasSum (e ▸ s) 0

theorem exists_idele {U : Set (Adele E)} (h : U ∈ 𝓝 0) : ∃ a : Idele E, a.1 ∈ U := by
  classical
  obtain ⟨N, ne, s⟩ := exists_small_subset h
  have := mul_mem_small (Bounded.natCast_mem_small (E := E) N) (dilate_mul_mem_cube (z := 1) (r := 1) ⟨by simp, one_mem _⟩ (.log ((N : ℝ)⁻¹ / N)))
  rw [Real.exp_log (by positivity), one_mul, mul_one, mul_div_cancel₀ _ (by positivity), ← map_natCast (algebraMap E (Adele E))] at this
  exact ⟨GaussianFoundations.Ideles.diag (.mk0 (N : E) (by simpa)) * dilate E _, s this⟩

theorem finite_wedge {C : Set (GA n E)} {K} (c : IsCompact C) (ck : IsCompact K) (k : Fin n) :
    {ξ : Frequency₂ E k | ∃ g ∈ C, rat ξ.1 ᵥ* wedge k g ∈ K}.Finite :=
  ((finite_rat ((c.prod ck).image (continuous_unwedge (k := k)))).preimage Subtype.val_injective.injOn).subset fun ξ ⟨g, a, b⟩ =>
    ⟨(g, rat ξ.1 ᵥ* wedge k g), ⟨a, b⟩, by rw [Function.uncurry_apply_pair, unwedge_wedge, ← rat_cut, ξ.2.2]⟩

theorem stage_coeff {φ W : GA n E → ℂ} {k l : Fin n} (s : Stage φ k W) (e : l.1 + 1 = k) (ne : coeff W k (Pi.single l 1) ≠ 0) :
    Stage φ l (coeff W k (Pi.single l 1)) := by
  obtain ⟨C, b⟩ := s.bounded
  have b (g) (t : Adele E) : ‖W g * psi t‖ ≤ C := by simpa using b g
  have c := s.continuous
  have fix {R : Type} [CommRing R] {Y : Matrix (Fin n) (Fin n) R} (h : ∀ j, Y l j = 0) (a) : Pi.single l a ᵥ* Y = 0 := by ext; simp [h]
  have single : rat (Pi.single l 1) = Pi.single l (algebraMap E (Adele E) 1) := by ext j; by_cases h : j = l <;> simp [h]
  refine ⟨ne, ?_, ⟨C, fun g => ?_⟩, fun t d h p g => ?_, fun γ Y p sh z g => ?_, fun r pos le g => ?_, fun i j p q => ?_⟩
  · exact continuous_of_dominated (fun g => (s.integrand _ g).1.aestronglyMeasurable) (fun g => .of_forall fun x => b ..) (integrable_const C)
      (.of_forall fun x => (c.comp (continuous_const_mul _)).mul_const _)
  · exact (norm_integral_le_of_norm_le_const (.of_forall fun x => b ..)).trans (by simp)
  · simp only [coeff, modes, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (integrable_cell (s.integrand _ _).1).const_mul _]
    simp only [← mul_assoc, ← Finset.sum_mul, s.right t d h p, zero_mul, integral_zero]
  · rw [s.coeff_global p sh fun i j p => z i j (by omega), fix fun j => z l j (.inl le_rfl), add_zero]
  · have (y : Fin n → Fin n → Adele E) := s.coeff_mul (ξ := Pi.single l 1) (η := Pi.single l 1) (g := g) (h := unipotent r y) rfl
      ⟨(·.1 < r), by simp only [of_apply]; grind⟩ (by simp only [of_apply]; grind)
      (by rw [single, fix (by simp [le.not_gt])]; ext; simp [cut])
    simp only [this]
    simp only [coeff, modes]
    rw [integral_integral_swap (.of_bound (Continuous.aestronglyMeasurable ?_) C (.of_forall fun x => b ..))]
    · simp only [integral_mul_const, s.cuspidal r pos (by omega), zero_mul, integral_zero]
    · exact (c.comp' (continuous_unipotent.fst'.fun_mul (continuous_column.snd'.mul_const g))).fun_mul
        (continuous_coe_psi.comp' (continuous_const.dotProduct continuous_snd).fun_neg)
  · obtain rfl | p := (Fin.le_def.2 p).eq_or_lt
    · obtain rfl : k = j := by omega
      exact ⟨1, one_ne_zero, fun x g => by rw [s.coeff_column, single, single_dotProduct]⟩
    refine (s.columns i j (by omega) q).imp fun a' h => ⟨h.1, fun y g => ?_⟩
    simp only [coeff, modes, ← integral_const_mul]
    refine congrArg _ (funext fun x => ?_)
    rw [← mul_assoc, mul_column (column_val x) (by simp only [vecMulVec_apply, cut]; grind), mul_assoc, h.2, mul_assoc]
    simp [vecMulVec_mulVec, cut, show ¬i < k by omega, show k < j by omega]

variable {f : GA (n + 1) E → ℂ} {k l : Fin (n + 1)} {C : Set (GA (n + 1) E)}

theorem stage_rep (c : IsCusp f) (e : l.1 + 1 = k) (ξ g) : stage l f (global (rep e ξ) * g) = coeff (stage k f) k ξ g := by
  rw [stage_step c.1 e, (mirabolic_stage c k).coeff_global (rep_mem e ξ), single_one_vecMul, ← rep_row e ξ]; rfl

theorem isStage (c : IsCusp f) (ne : f ≠ 0) (k : Fin (n + 1)) : Stage f k (stage k f) := by
  have nz (k : Fin (n + 1)) : stage k f ≠ 0 := by
    induction k using Fin.induction with
    | zero => exact fun z => ne (c.eq_zero_of_whittaker (congrFun (stage_zero.symm.trans z)))
    | succ k h => exact fun z => h (by rw [stage_step c.1 (k := k.succ) rfl, z]; ext; simp [coeff, modes])
  induction k using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, stage_last]
    exact ⟨ne, c.1, c.bounded, fun _ _ _ h => h, fun γ _ _ _ _ => c.left γ, fun r p l => c.cuspidal r p (Nat.lt_succ_of_le l), by grind⟩
  | cast k s =>
    have e := stage_step c.1 (l := k.castSucc) (k := k.succ) rfl
    exact e ▸ stage_coeff s rfl (e ▸ nz _)

theorem stage_global (c : IsCusp f) (ne : f ≠ 0) {γ} (p : γ ∈ pinned (n + 1) E k) (g) : stage k f (global γ * g) = stage k f g := by
  let H : Subgroup (GL (Fin (n + 1)) E) := ⟨⟨⟨{γ | ∀ g, stage k f (global γ * g) = stage k f g}, fun a b g => by rw [map_mul, mul_assoc, a, b]⟩, by simp⟩,
    fun a g => by rw [← a, map_inv, mul_inv_cancel_left]⟩
  refine pinned_le (H := H) (fun γ b => mirabolic_stage c k γ (block_mono k.1.le_succ b) (b k le_rfl).1) (fun j l x g => ?_) p g
  obtain rfl | ne' := eq_or_ne k j
  · exact mirabolic_stage c k _ (column_mem_block x) (single_vecMul_column x) g
  obtain ⟨a, -, h⟩ := (isStage c ne k).columns ⟨j - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
  rw [global_column, h, rat_apply, ← adeleClassCharacter_apply, addChar_algebraMap_eq_one, one_mul]

theorem stage_decay (d : Decays f) (c : IsCompact C) (k : Fin (n + 1)) (r) (A : ℕ) :
    ∃ B, ∀ g, Lies k C r g → ∀ x, ‖stage k f (column k x * g)‖ ≤ B / height g ^ A := (exists_decay d c k r A).imp fun B b g l x => by
  refine (norm_integral_le_of_norm_le_const (C := B / height g ^ A) (.of_forall fun y => ?_)).trans (by simp)
  rw [norm_mul, Circle.norm_coe, mul_one]
  refine b g _ l ((l.unipotent (column_mem_pinned x)).unipotent (upper_mem_pinned _)) ?_
  rw [wedge_eq (upper_mem_pinned _), wedge_eq (column_mem_pinned _)]
  · simp only [column_apply, Units.val_one, one_apply]; grind
  · simp only [upper_apply, RamanujanBound.Change.Whittaker.tail, Units.val_one, one_apply]; grind

def partialSum (κ : (Fin (n + 1) × (Fin (n + 1) → Fin (n + 1)) → Adele E) → ℂ) (k : Fin (n + 1)) (f : GA (n + 1) E → ℂ) (a : Adele E) (g : GA (n + 1) E) : ℂ :=
  ∫ z, κ z * stage k f (column k (-((a • wedge k g) *ᵥ z)) * g)

variable {κ : (Fin (n + 1) × (Fin (n + 1) → Fin (n + 1)) → Adele E) → ℂ}

theorem continuous_partialSum (c : IsCusp f) (ne : f ≠ 0) (i : Integrable κ) : Continuous (partialSum κ k f).uncurry := by
  obtain ⟨B, b⟩ := (isStage c ne k).bounded
  have : Continuous fun p : (Adele E × GA (n + 1) E) × _ => stage k f (column k (-((p.1.1 • wedge k p.1.2) *ᵥ p.2)) * p.1.2) :=
    (continuous_stage c k).comp' ((continuous_column.comp' ((continuous_fst.fun_smul continuous_wedge.snd').fst'.matrix_mulVec continuous_snd).fun_neg).fun_mul
      continuous_snd.fst')
  exact continuous_of_dominated (fun p => i.1.mul (this.comp' (.prodMk_right p)).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (b _)) (i.norm.mul_const B) (.of_forall fun z => (this.comp' (.prodMk_left z)).const_mul _)

theorem hasSum_partialSum (c : IsCusp f) (ne : f ≠ 0) (pos : 0 < k.1) (i : Integrable κ) {a : Adele E}
    (cs : HasCompactSupport fun y => transform κ (a • y)) (g) :
    HasSum (fun ξ : Frequency₂ E k => transform κ (a • rat ξ.1 ᵥ* wedge k g) * coeff (stage k f) k ξ g) (partialSum κ k f a g) := by
  have s := isStage c ne k
  obtain ⟨B, b⟩ := s.bounded
  have z (ξ) (h : ξ ∉ Set.range (Subtype.val : Frequency₂ E k → _)) : transform κ (a • rat ξ ᵥ* wedge k g) * coeff (stage k f) k ξ g = 0 :=
    mul_eq_zero_of_right _ <| by_contra fun nz => h ⟨⟨ξ, fun e => nz (e ▸ s.coeff_zero pos),
      funext fun j => ite_eq_left_iff.2 fun l => (not_not.1 (mt (s.lt_of_coeff nz) l)).symm⟩, rfl⟩
  have := hasSum_kernel i (s.onTorus g) (fun _ => b _) (a • wedge k g)
  simp only [vecMul_smul] at this
  exact (Subtype.val_injective.hasSum_iff z).2 <| this <| (Subtype.val_injective.summable_iff z).1 <| summable_of_hasFiniteSupport <|
    (finite_wedge isCompact_singleton cs k).subset fun ξ h => ⟨g, rfl, subset_tsupport _ (left_ne_zero_of_mul h)⟩

end FormsAsCovers.Boundary.Whittaker
