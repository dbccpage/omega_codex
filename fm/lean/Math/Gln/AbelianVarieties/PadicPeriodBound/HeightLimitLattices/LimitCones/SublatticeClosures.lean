import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeStatements
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.WF
open AbcFoundations HCone ValLat

section Par
variable {A : Arith} {y : A.M.F}
theorem par_norm (h : IsPar A y) : ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), c ≠ 0 ∧ x.Plus ∧ y = c • A.F x := by
  obtain ⟨c, x, hx, rfl⟩ := h
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, .zero, one_ne_zero, isLeveledPartitionPartyClass_plus.zero, by rw [HCone.zero_smul, A.F_zero, HCone.smul_zero]⟩
  · exact ⟨c, x, hc, hx, rfl⟩
theorem par_step (h : IsPar A y) (b : ℝ) : y.step b ∈ A.steps := by
  obtain ⟨c, x, hc, hx, rfl⟩ := par_norm h
  exact ⟨x, b / c, hx, Fil.smul_step hc _ _⟩
theorem par_mv (h : IsPar A y) (g : GG Name) : IsPar A (A.mv g y) := by
  obtain ⟨c, x, hx, rfl⟩ := h
  exact ⟨c, _, hx.move g.2, by rw [A.mv_smul, A.mv_F g hx]⟩
theorem par_law (h : IsPar A y) : y.law = (gaussianReal 0 1).map fun z => nrm y * z := by
  obtain ⟨c, x, hc, hx, rfl⟩ := par_norm h
  refine Fil.law_unique _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, Fil.smul_step hc, FiniteLengthSystem.val_eq_length, A.length_step_of_plus hx,
    nrm_smul, (A.mean_F hx).2, normalTail]
  congr 1
  ext z
  have : (0 : ℝ) < c := by positivity
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq, div_le_iff₀' this, mul_assoc]
theorem dist_truncation_le_of_partition (A : Arith) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ≥0, ∀ y, IsPar A y → nrm y ≤ R → dist y (y.clip a) ≤ ε := by
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (.of_forall fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) z
  set m := ∫ z, z ^ 4 ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun z => by positivity
  have ha : 0 < (R ^ 4 * m + 1) / ε := by positivity
  refine ⟨((R ^ 4 * m + 1) / ε).toNNReal, fun y hy hR => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ hε.le |>.2
  rw [Fil.dist_clip_sq, par_law hy, integral_map (by fun_prop) (by fun_prop), Real.coe_toNNReal _ ha.le]
  set a := (R ^ 4 * m + 1) / ε with hae
  have h4 : nrm y ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (nrm_nonneg y) hR 4
  calc _ ≤ ∫ z, R ^ 4 / a ^ 2 * z ^ 4 ∂gaussianReal 0 1 := by
        refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hi.const_mul _) (.of_forall fun z => ?_)
        have h1 : max (|nrm y * z| - a) 0 ≤ (nrm y * z) ^ 2 / a := by
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ ha, ← sq_abs]
          nlinarith [sq_nonneg (|nrm y * z| - a), abs_nonneg (nrm y * z)]
        refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
        have : ((nrm y * z) ^ 2 / a) ^ 2 = nrm y ^ 4 / a ^ 2 * z ^ 4 := by ring
        rw [this]
        beta_reduce
        gcongr
    _ = R ^ 4 / a ^ 2 * m := integral_const_mul _ _
    _ ≤ ε ^ 2 := by
        have e : ε * a = R ^ 4 * m + 1 := by rw [hae]; field_simp
        have p : 0 ≤ R ^ 4 * m := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_pow, e]
        nlinarith
end Par

section Cl
variable {N : Type} [RkLat N] {K : Sublattice N}
theorem iSup_mem (hb : ⊥ ∈ K) {J : Type} {a : J → N} (h : ∀ j, a j ∈ cl (K : Set N)) : ⨆ j, a j ∈ cl (K : Set N) := by
  rw [← cl_cl]
  intro ε hε
  obtain ⟨s, hs⟩ := RkLat.exists_finset_sup a hε
  refine ⟨s.sup a, Finset.sup_induction (p := fun x => x ∈ cl (K : Set N)) (subset_cl _ hb)
    (fun _ p _ q => cl_sup K.supClosed p q) fun j _ => h j, ?_⟩
  rw [d1_comm, d1_of_le (Finset.sup_le fun j _ => le_iSup a j)]
  linarith
theorem iInf_mem (ht : ⊤ ∈ K) {J : Type} {a : J → N} (h : ∀ j, a j ∈ cl (K : Set N)) : ⨅ j, a j ∈ cl (K : Set N) := by
  rw [← cl_cl]
  intro ε hε
  obtain ⟨s, hs⟩ := RkLat.exists_finset_inf a hε
  refine ⟨s.inf a, Finset.inf_induction (p := fun x => x ∈ cl (K : Set N)) (subset_cl _ ht)
    (fun _ p _ q => cl_inf K.infClosed p q) fun j _ => h j, ?_⟩
  rw [d1_of_le (Finset.le_inf fun j _ => iInf_le a j)]
  linarith
def St (K : Sublattice N) : Set (Fil N) := {x | ∀ a, x.step a ∈ cl (K : Set N)}
theorem St_closed : IsClosed (St K) := Fil.isClosed_steps (cl_cl _).le
theorem biInf_mem (ht : ⊤ ∈ K) {c : ℝ} {a : ℝ → N} (h : ∀ j, a j ∈ cl (K : Set N)) :
    ⨅ j ∈ Set.Iio c, a j ∈ cl (K : Set N) := by
  rw [iInf_subtype']
  exact iInf_mem ht fun _ => h _
theorem St_box (ht : ⊤ ∈ K) (hb : ⊥ ∈ K) {x y} (hx : x ∈ St K) (hy : y ∈ St K) : x ⊞₂ y ∈ St K := fun c => by
  rw [Fil.box_step]
  exact biInf_mem ht fun _ => iSup_mem hb fun _ => cl_inf K.infClosed (hx _) (hy _)
theorem St_smul (ht : ⊤ ∈ K) (hb : ⊥ ∈ K) (c : ℝ≥0) {x} (hx : x ∈ St K) : c • x ∈ St K := fun a => by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [HCone.zero_smul, Fil.zero_step]
    split_ifs
    exacts [subset_cl _ ht, subset_cl _ hb]
  · rw [Fil.smul_step hc]; exact hx _
theorem cl_map {f : N → N} (hf : Monotone f) (hv : ∀ a, val (f a) = val a) (h : ∀ x ∈ K, f x ∈ K) {x}
    (hx : x ∈ cl (K : Set N)) : f x ∈ cl (K : Set N) := fun ε hε =>
  let ⟨b, hb, hd⟩ := hx ε hε
  ⟨f b, h b hb, (d1_map_le hf hv _ _).trans_lt hd⟩
theorem valDist_inf_inf_le {L : Type*} [RkLat L] (a b c d : L) : d1 (a ⊓ b) (c ⊓ d) ≤ d1 a c + d1 b d := by
  have h₁ := d1_inf_le a c b
  have h₂ := d1_inf_le b d c
  rw [inf_comm b, inf_comm d] at h₂
  linarith [d1_triangle (a ⊓ b) (c ⊓ b) (c ⊓ d)]
theorem inf_cl {W : Type 1} [RkLat W] {f : N → W} (hf : Monotone f) (hv : ∀ a, val (f a) = val a)
    (h : ∀ x ∈ K, ∀ y ∈ K, f (x ⊓ y) = f x ⊓ f y) {x y} (hx : x ∈ cl (K : Set N)) (hy : y ∈ cl (K : Set N)) :
    f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (d1_nonneg _ _))
  obtain ⟨a, ha, da⟩ := hx (ε / 4) (by positivity)
  obtain ⟨b, hb, db⟩ := hy (ε / 4) (by positivity)
  have h₁ := (d1_map_le hf hv _ _).trans (valDist_inf_inf_le x y a b)
  have h₂ := valDist_inf_inf_le (f a) (f b) (f x) (f y)
  have h₃ := d1_map_le hf hv a x
  have h₄ := d1_map_le hf hv b y
  rw [h a ha b hb] at h₁
  rw [d1_comm a x] at h₃
  rw [d1_comm b y] at h₄
  linarith [d1_triangle (f (x ⊓ y)) (f a ⊓ f b) (f x ⊓ f y)]
end Cl

theorem map_biInf {L L' : Type*} [RkLat L] [RkLat L'] {f : L → L'} (hf : Monotone f) (hv : ∀ a, val (f a) = val a)
    {a : ℝ → L} (ha : Antitone a) (c : ℝ) : f (⨅ b ∈ Set.Iio c, a b) = ⨅ b ∈ Set.Iio c, f (a b) := by
  rw [iInf_subtype', iInf_subtype']
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  exact RkLat.map_iInf_of_directed hf (C := 1) (fun x y _ => by rw [hv, hv, one_mul])
    (Antitone.directed_ge (fun _ _ h => ha h))

theorem dist_sup_le {L : Type} [RkLat L] (x y z : Fil L) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y := by
  have key : ∀ x y : Fil L, ∀ r ∈ Set.Ioi (0 : ℝ), Fil.ell (x ⊔ z) (y ⊔ z) r ≤ Fil.ell x y r := fun x y r hr => by
    refine integral_mono (Fil.integrable_rel _ _ r (le_of_lt hr)) (Fil.integrable_rel _ _ r (le_of_lt hr)) fun a => ?_
    refine le_trans (rel_mono_left (sup_le_sup_left (z.anti (sub_le_self a (le_of_lt hr))) _) _) (rel_sup_le _ _ _)
  rw [Fil.dist_def, Fil.dist_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact setIntegral_mono_on ((Fil.integrableOn_ell _ _).add (Fil.integrableOn_ell _ _))
    ((Fil.integrableOn_ell _ _).add (Fil.integrableOn_ell _ _)) measurableSet_Ioi
    fun r hr => add_le_add (key x y r hr) (key y x r hr)

theorem exists_above {L J : Type} [RkLat L] (y : Fil L) (w : J → Fil L) (s : Finset J) :
    ∃ z, y ≤ z ∧ (∀ n ∈ s, w n ≤ z) ∧ dist y z ≤ ∑ n ∈ s, dist y (w n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, le_rfl, by simp, by simp⟩
  | insert n s hn ih =>
    obtain ⟨z, h₁, h₂, h₃⟩ := ih
    refine ⟨w n ⊔ z, h₁.trans le_sup_right, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      exacts [le_sup_left, (h₂ m hm).trans le_sup_right]
    · have := dist_sup_le y (w n) z
      rw [sup_eq_right.2 h₁] at this
      rw [Finset.sum_insert hn]
      linarith [dist_triangle y z (w n ⊔ z)]

end HeightLimitLattices.WF
