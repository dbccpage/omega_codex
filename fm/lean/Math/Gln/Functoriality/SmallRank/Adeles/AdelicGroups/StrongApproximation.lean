import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem Kf_eq : Kf S0 n = KfG (F := F) S0 n 0 := Subgroup.ext fun _ => mem_Kf.trans mem_adelicCongruenceSp_zero_iff.symm
theorem Kf_open : IsOpen (Kf S0 n : Set (FiniteAdelicSymplecticGroup F S0 n)) := Kf_eq (F := F) ▸ isOpen_adelicCongruenceSp (.of_forall fun _ => rfl)
theorem Kf_compact : IsCompact (Kf S0 n : Set (FiniteAdelicSymplecticGroup F S0 n)) := Kf_eq (F := F) ▸ isCompact_adelicCongruenceSp 0
instance compactSpace_finiteMaximalCompact : CompactSpace (Kf (F := F) S0 n) := isCompact_iff_compactSpace.1 Kf_compact
instance compactSpace_finiteLevelSp (m) : CompactSpace (KfG (F := F) S0 n m) := isCompact_iff_compactSpace.1 (isCompact_adelicCongruenceSp m)
instance compactSpace_finiteLevelGL {ι : Type} [Fintype ι] [DecidableEq ι] (m) : CompactSpace (KfL (F := F) S0 ι m) :=
  isCompact_iff_compactSpace.1 (isCompact_adelicCongruenceGL m)
theorem congruenceSubgroupSp_le_maximalCompact (m) : KfG S0 n m ≤ Kf (F := F) S0 n := Kf_eq (F := F) ▸ antitone_adelicCongruenceSp zero_le
theorem finitePlaceEmbeddingSp_mem_compact_iff {v : Pf F S0} {g : Sp n (Fv F v.1)} : finitePlaceEmbeddingSp v g ∈ Kf S0 n ↔ g ∈ Kv n v.1 :=
  mem_Kf.trans ⟨fun h => eval_finitePlaceEmbeddingSp_self v g ▸ h v, fun h v' => by
    by_cases e : v' = v
    · subst e; rwa [eval_finitePlaceEmbeddingSp_self]
    · rw [eval_finitePlaceEmbeddingSp_of_ne e]; exact one_mem _⟩
theorem commute_finitePlaceEmbeddingSp {v v' : Pf F S0} (h : v ≠ v') (g : Sp n (Fv F v.1)) (g' : Sp n (Fv F v'.1)) :
    Commute (finitePlaceEmbeddingSp v g) (finitePlaceEmbeddingSp v' g') := finiteAdelicSp_ext fun u => by
  rw [spMap_mul, spMap_mul]
  by_cases hu : u = v
  · rw [eval_finitePlaceEmbeddingSp_of_ne (v := v') (hu ▸ h)]; simp
  · rw [eval_finitePlaceEmbeddingSp_of_ne hu]; simp
theorem embG_mem_unipotentRadicalSp {wt} {v : Pf F S0} {g : Sp n (Fv F v.1)} (h : g ∈ unipotentRadicalSp wt (Fv F v.1)) :
    finitePlaceEmbeddingSp v g ∈ unipotentRadicalSp wt (Af F S0) := by
  refine mem_unipotentRadicalSp.2 (radical_iff_forall_finiteAdeleEval.2 fun v' => ?_)
  show Rad wt (spMap (finiteAdeleEval v') (finitePlaceEmbeddingSp v g)).val
  by_cases e : v' = v
  · subst e; rw [eval_finitePlaceEmbeddingSp_self]; exact mem_unipotentRadicalSp.1 h
  · rw [eval_finitePlaceEmbeddingSp_of_ne e]; exact Rad.one wt
def KfEquiv (S0 : Finset (Pl F)) (n : ℕ) : Kf S0 n ≃ₜ* ((v : Pf F S0) → Kv n v.1) where
  toFun k v := ⟨spMap (finiteAdeleEval v) k.1, mem_Kf.1 k.2 v⟩
  invFun x := ⟨(exists_finiteAdelicSp_map_eq (fun v => (x v).1) (.of_forall fun v => (x v).2)).choose,
    mem_Kf.2 fun v => by
      rw [(exists_finiteAdelicSp_map_eq (fun v => (x v).1) (.of_forall fun v => (x v).2)).choose_spec]; exact (x v).2⟩
  left_inv k := Subtype.ext (finiteAdelicSp_ext fun v => (exists_finiteAdelicSp_map_eq _ (.of_forall (mem_Kf.1 k.2))).choose_spec v)
  right_inv x := funext fun v => 
    Subtype.ext ((exists_finiteAdelicSp_map_eq _ (.of_forall fun v => (x v).2)).choose_spec v)
  map_mul' k k' := funext fun v => Subtype.ext (spMap_mul _ _ _)
  continuous_toFun := continuous_pi fun v =>
    ((spMap_cont (continuous_finiteAdeleEval v)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_finiteAdelicSp_of_components ∅ (fun x v _ => ?_) fun v => ?_) _
    · rw [(exists_finiteAdelicSp_map_eq (fun v => (x v).1) (.of_forall fun v => (x v).2)).choose_spec v]; exact (x v).2
    · rw [funext fun x : (v : Pf F S0) → Kv n v.1 =>
        (exists_finiteAdelicSp_map_eq (fun v => (x v).1) (.of_forall fun v => (x v).2)).choose_spec v]
      exact continuous_subtype_val.comp (continuous_apply v)
@[simp] theorem KfEquiv_val (k : Kf S0 n) (v : Pf F S0) :
    (KfEquiv S0 n k v).1 = spMap (finiteAdeleEval v) k.1 := rfl
theorem continuous_realPlaceEmbeddingSp (w : InfinitePlace F) : Continuous (realPlaceEmbeddingSp w : Sp n ℝ → GA F S0 n) := by
  classical
  unfold realPlaceEmbeddingSp
  refine (Continuous.prodMk ?_ continuous_const).prodMk continuous_const
  convert continuous_mulSingle (A := fun _ : InfinitePlace F => Sp n ℝ) w
theorem continuous_sPlaceEmbeddingSp (v : S0) : Continuous (jS v : Sp n (Fv F v.1) → GA F S0 n) := by
  classical
  unfold jS
  refine (continuous_const.prodMk ?_).prodMk continuous_const
  convert continuous_mulSingle (A := fun v : S0 => Sp n (Fv F v.1)) v
theorem realPlaceEmbeddingSp_mul (w : InfinitePlace F) (g h : Sp n ℝ) : (realPlaceEmbeddingSp w (g * h) : GA F S0 n) = realPlaceEmbeddingSp w g * realPlaceEmbeddingSp w h := by
  simp [realPlaceEmbeddingSp, Pi.mulSingle_mul]
theorem jS_map_mul (v : S0) (g h : Sp n (Fv F v.1)) : (jS v (g * h) : GA F S0 n) = jS v g * jS v h := by
  simp [jS, Pi.mulSingle_mul]
instance discSubOf {G : Type} [Group G] [TopologicalSpace G] (Γ U : Subgroup G) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.subgroupOf U) :=
  DiscreteTopology.of_continuous_injective (f := fun x => (⟨x.1.1, x.2⟩ : Γ))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
theorem ιG_finite {K : Set (GA F S0 n)} (hK : IsCompact K) : {γ : Sp n F | ιG S0 γ ∈ K}.Finite :=
  ΓG_finite hK
section
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
def radBEquiv (n : ℕ) (A : Type) [CommRing A] : (unitriangularSubgroup (Fin n) A × Sym n A) ≃ unipotentRadicalSp (wtB n) A :=
  Equiv.ofBijective (fun p => ⟨mS p.1.1 * nS p.2, mem_borelRadical_iff_levi_mul_unipotent.2 ⟨_, _, p.1.2, rfl⟩⟩)
    ⟨fun p q h => by
      have := siegelLevi_mul_siegelUnipotent_inj (Subtype.mk.inj h)
      exact Prod.ext (Subtype.ext this.1) this.2,
    fun x => by
      obtain ⟨u, b, hu, e⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 x.2
      exact ⟨(⟨u, hu⟩, b), Subtype.ext e.symm⟩⟩
theorem continuous_of_continuous_levi_mul_unipotent {X : Type} [TopologicalSpace X] {u : X → GL (Fin n) A} {b : X → Sym n A}
    (h : Continuous fun x => mS (u x) * nS (b x)) : Continuous u ∧ Continuous b := by
  have hx (i j) := (continuous_symplectic_entry i j).comp h
  have h1 : Continuous u := by
    refine cont_gl (fun i j => ?_) fun i j => ?_
    · exact (hx (.inl i) (.inl j)).congr fun x => by simp only [Function.comp, siegelLevi_mul_siegelUnipotent_val]; rfl
    · exact (hx (.inr j) (.inr i)).congr fun x => by simp only [Function.comp, siegelLevi_mul_siegelUnipotent_val]; rfl
  have h2 : Continuous fun x => nS (b x) :=
    ((continuous_siegelLevi₂.comp h1).inv.mul h).congr fun x => inv_mul_cancel_left _ _
  exact ⟨h1, Continuous.subtype_mk (continuous_matrix fun i j =>
    (continuous_symplectic_entry (.inl i) (.inr j)).comp h2) fun x => (b x).2⟩
def radBHomeo (n : ℕ) (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    (unitriangularSubgroup (Fin n) A × Sym n A) ≃ₜ unipotentRadicalSp (wtB n) A where
  toEquiv := radBEquiv n A
  continuous_toFun := ((continuous_siegelLevi₂.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_siegelUnipotent.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h := continuous_of_continuous_levi_mul_unipotent (u := fun x => ((radBEquiv n A).symm x).1.1)
      (b := fun x => ((radBEquiv n A).symm x).2) (continuous_subtype_val.congr fun x =>
        congrArg Subtype.val ((radBEquiv n A).apply_symm_apply x).symm)
    exact (h.1.subtype_mk fun x => ((radBEquiv n A).symm x).1.2).prodMk h.2
theorem radBHomeo_val (p : unitriangularSubgroup (Fin n) A × Sym n A) :
    (radBHomeo n A p).1 = mS p.1.1 * nS p.2 := rfl
end
theorem strong_approx (y : (v : S0) → Fv F v.1) (x : Af F S0) (T : Finset (Pf F S0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : F, (∀ v : S0, ‖toV v.1 q - y v‖ ≤ ε) ∧ (∀ v ∈ T, ‖toV v.1 q - finiteAdeleEval v x‖ ≤ ε) ∧
      ∀ v, ‖toV v.1 q - finiteAdeleEval v x‖ ≤ 1 := by
  classical
  obtain ⟨T', hT'⟩ := exists_mem_adelesIntegralOutside x
  obtain ⟨q, hq, h⟩ := CellEstimates.exists_sInteger_div_approx_completions (S := S0 ∪ (T ∪ T').image Subtype.val) CellEstimates.primeTo_one
    (fun v => if h : v.1 ∈ S0 then y ⟨v.1, h⟩ else finiteAdeleEval ⟨v.1, h⟩ x) (lt_min hε one_pos)
  simp only [map_one, div_one] at h
  have h2 (v : Pf F S0) (hv : v ∈ T ∪ T') : ‖toV v.1 q - finiteAdeleEval v x‖ ≤ min ε 1 := by
    have := h ⟨v.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
    rwa [dif_neg v.2] at this
  refine ⟨q, fun v => ?_, fun v hv => (h2 v (Finset.mem_union_left _ hv)).trans (min_le_left _ _),
    fun v => ?_⟩
  · have := h ⟨v.1, Finset.mem_union_left _ v.2⟩
    rw [dif_pos v.2] at this
    exact this.trans (min_le_left _ _)
  · by_cases hv : v ∈ T ∪ T'
    · exact (h2 v hv).trans (min_le_right _ _)
    · refine norm_sub_le_of_le_local ?_ (hT' v fun h => hv (Finset.mem_union_right _ h))
      rw [norm_toCompletion_eq_finitePlaceAbs]
      refine (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one q).1 hq v.1 fun h => ?_
      rcases Finset.mem_union.1 h with h | h
      · exact v.2 h
      · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
        exact hv (Subtype.ext e ▸ hu)
theorem exists_finiteAdeles_nhds_basis {x : Af F S0} {U : Set (Af F S0)} (hU : U ∈ 𝓝 x) : ∃ (T : Finset (Pf F S0)) (ε : ℝ),
    0 < ε ∧ ∀ y, (∀ v ∈ T, ‖finiteAdeleEval v y - finiteAdeleEval v x‖ ≤ ε) → (∀ v, ‖finiteAdeleEval v y - finiteAdeleEval v x‖ ≤ 1) → y ∈ U := by
  classical
  have hc : IsCompact ((· + x) '' (IntegralFiniteAdeles₃ F S0 : Set (Af F S0))) := isCompact_integralFiniteAdeles₃.image (by fun_prop)
  obtain ⟨⟨T, m⟩, hm⟩ := exists_subset_nhds_of_isCompact (U := U)
    (V := fun p : Finset (Pf F S0) × ℕ => (· + x) '' (IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) ∩
      ⋂ v ∈ p.1, {y | ‖finiteAdeleEval v y - finiteAdeleEval v x‖ ≤ (1 / 2) ^ p.2})
    (directed_of_isDirected_le fun p q (h : p ≤ q) => Set.inter_subset_inter_right _ fun y hy =>
      Set.mem_iInter₂.2 fun v hv => le_trans (Set.mem_iInter₂.1 hy v (Finset.mem_of_subset h.1 hv))
        (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) h.2))
    (fun p => hc.inter_right (isClosed_biInter fun v _ =>
      isClosed_le ((continuous_finiteAdeleEval v).sub continuous_const).norm continuous_const))
    <| mem_nhdsSet_iff_forall.2 fun y hy => by
      obtain rfl : y = x := finiteAdelesAway_ext fun v => by
        rw [← sub_eq_zero, ← norm_le_zero_iff]
        exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)) fun k => Set.mem_iInter₂.1 (Set.mem_iInter.1 hy ({v}, k)).2 v (by simp)
      exact hU
  exact ⟨T, (1 / 2) ^ m, by positivity, fun y h h' =>
    hm ⟨⟨y - x, fun v => by rw [map_sub]; exact h' v, by simp⟩, Set.mem_iInter₂.2 h⟩⟩
theorem dense_fin : DenseRange fun q : F =>
    (((fun v : S0 => toV v.1 q), toFiniteAdelesAway F S0 q) : ((v : S0) → Fv F v.1) × Af F S0) := by
  rintro ⟨y, x⟩
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨V, hV, W, hW, h⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨T, ε, hε, hT⟩ := exists_finiteAdeles_nhds_basis hW
  obtain ⟨δ, hδ, hV'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  obtain ⟨q, h1, h2, h3⟩ := strong_approx y x T (lt_min hε hδ)
  have a1 : (fun v : S0 => toV v.1 q) ∈ V := hV' (mem_closedBall_iff_norm.2
    ((pi_norm_le_iff_of_nonneg hδ.le).2 fun v => (h1 v).trans (min_le_right _ _)))
  have a2 : toFiniteAdelesAway F S0 q ∈ W := hT _ (fun v hv => (h2 v hv).trans (min_le_left _ _)) h3
  exact ⟨_, h (Set.mk_mem_prod a1 a2), q, rfl⟩
theorem dense_toFiniteAdelesAway : DenseRange (toFiniteAdelesAway F S0) :=
  (Prod.snd_surjective.denseRange.comp (dense_fin (F := F) (S0 := S0)) continuous_snd :)
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section loc
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {R : Type} [NormedRing R]
theorem mnorm_nonneg' (A : Matrix ι κ R) : 0 ≤ matrixEntrySupNorm A := norm_nonneg _
theorem le_mnorm (A : Matrix ι κ R) (i j) : ‖A i j‖ ≤ matrixEntrySupNorm A :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (fun i j => A i j : ι → κ → R) i)
theorem mnorm_le_iff {A : Matrix ι κ R} {r : ℝ} (hr : 0 ≤ r) : matrixEntrySupNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).trans (forall_congr' fun _ => pi_norm_le_iff_of_nonneg hr)
theorem mnorm_cont : Continuous (matrixEntrySupNorm : Matrix ι κ R → ℝ) :=
  continuous_norm (E := ι → κ → R)
theorem mnorm_mul_le (A : Matrix ι κ R) (B : Matrix κ μ R) :
    matrixEntrySupNorm (A * B) ≤ Fintype.card κ * (matrixEntrySupNorm A * matrixEntrySupNorm B) := by
  have := mnorm_nonneg' A
  have := mnorm_nonneg' B
  refine (mnorm_le_iff (by positivity)).2 fun i j => ?_
  rw [mul_apply, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul_le _ _).trans
    (mul_le_mul (le_mnorm _ _ _) (le_mnorm _ _ _) (norm_nonneg _) (mnorm_nonneg' A)))
theorem mnorm_one [DecidableEq ι] [Nonempty ι] [NormOneClass R] : matrixEntrySupNorm (1 : Matrix ι ι R) = 1 := by
  refine le_antisymm ((mnorm_le_iff zero_le_one).2 fun i j => ?_) ?_
  · rw [one_apply]; split_ifs <;> simp
  · obtain ⟨i⟩ := ‹Nonempty ι›
    simpa using le_mnorm (1 : Matrix ι ι R) i i
theorem mnorm_symplectic_inv {n : ℕ} {A : Type} [NormedCommRing A] (g : Sp n A) :
    matrixEntrySupNorm (g⁻¹).val = matrixEntrySupNorm g.val := by
  have h (g : Sp n A) : matrixEntrySupNorm (g⁻¹).val ≤ matrixEntrySupNorm g.val := by
    refine (mnorm_le_iff (mnorm_nonneg' _)).2 fun i j => ?_
    rw [SymplecticGroup.coe_inv]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [J, mul_apply, Fintype.sum_sum_type, one_apply, le_mnorm]
  exact le_antisymm (h g) (by simpa using h g⁻¹)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem mnorm_mul_le_nonarchimedean [DecidableEq ι] (A : Matrix ι κ (Fv F v)) (B : Matrix κ μ (Fv F v)) :
    matrixEntrySupNorm (A * B) ≤ matrixEntrySupNorm A * matrixEntrySupNorm B :=
  (mnorm_le_iff (mul_nonneg (mnorm_nonneg' A) (mnorm_nonneg' B))).2
    (norm_mul_entry_le_nonarchimedean (mnorm_nonneg' A) (mnorm_nonneg' B) (le_mnorm A) (le_mnorm B))
theorem integralMatrix_iff_mnorm_le_one {A : Matrix ι κ (Fv F v)} : IsIntegralMatrix₃ v A ↔ matrixEntrySupNorm A ≤ 1 := (mnorm_le_iff zero_le_one).symm
variable [DecidableEq ι] {R : Type} [NormedCommRing R]
def hl (g : GL ι R) : ℝ := max (matrixEntrySupNorm g.val) (matrixEntrySupNorm (g⁻¹).val)
theorem glHeight_nonneg (g : GL ι R) : 0 ≤ hl g := le_max_of_le_left (mnorm_nonneg' _)
theorem glHeight_inv (g : GL ι R) : hl g⁻¹ = hl g := max_comm _ _
theorem glHeight_mul_le_card_mul (g h : GL ι R) : hl (g * h) ≤ Fintype.card ι * (hl g * hl h) := by
  refine max_le ((mnorm_mul_le g.val h.val).trans ?_) ((mnorm_mul_le (h⁻¹).val (g⁻¹).val).trans ?_)
  · gcongr
    exacts [mnorm_nonneg' _, glHeight_nonneg _, le_max_left _ _, le_max_left _ _]
  · rw [mul_comm (hl g)]; gcongr
    exacts [mnorm_nonneg' _, glHeight_nonneg _, le_max_right _ _, le_max_right _ _]
theorem glHeight_mul_le_nonarchimedean (g h : GL ι (Fv F v)) : hl (g * h) ≤ hl g * hl h := by
  refine max_le ((mnorm_mul_le_nonarchimedean g.val h.val).trans ?_) ((mnorm_mul_le_nonarchimedean (h⁻¹).val (g⁻¹).val).trans ?_)
  · gcongr
    exacts [mnorm_nonneg' _, glHeight_nonneg _, le_max_left _ _, le_max_left _ _]
  · rw [mul_comm (hl g)]; gcongr
    exacts [mnorm_nonneg' _, glHeight_nonneg _, le_max_right _ _, le_max_right _ _]
theorem glHeight_le_one_iff {g : GL ι (Fv F v)} : hl g ≤ 1 ↔ g ∈ IntegralGLSubgroup v ι := by
  rw [hl, max_le_iff, mem_integralGLSubgroup, integralMatrix_iff_mnorm_le_one, integralMatrix_iff_mnorm_le_one]
variable [Nonempty ι]
theorem glHeight_one [NormOneClass R] : hl (1 : GL ι R) = 1 := by simp [hl, mnorm_one]
theorem one_le_localHeightGL (g : GL ι (Fv F v)) : 1 ≤ hl g := by
  have := glHeight_mul_le_nonarchimedean g g⁻¹
  rw [mul_inv_cancel, glHeight_one, glHeight_inv] at this
  nlinarith [glHeight_nonneg g]
theorem glHeight_eq_one_iff {g : GL ι (Fv F v)} : hl g = 1 ↔ g ∈ IntegralGLSubgroup v ι :=
  ⟨fun h => glHeight_le_one_iff.1 h.le, fun h => le_antisymm (glHeight_le_one_iff.2 h) (one_le_localHeightGL g)⟩
theorem glHeight_mul_of_mem_integralGL (g : GL ι (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v ι) : hl (g * k) = hl g := by
  refine le_antisymm (by simpa [glHeight_eq_one_iff.2 hk] using glHeight_mul_le_nonarchimedean g k) ?_
  simpa [glHeight_eq_one_iff.2 (inv_mem hk)] using glHeight_mul_le_nonarchimedean (g * k) k⁻¹
theorem inv_card_le_glHeight [NormOneClass R] (g : GL ι R) : (Fintype.card ι : ℝ)⁻¹ ≤ hl g := by
  have h := glHeight_mul_le_card_mul g g⁻¹
  rw [mul_inv_cancel, glHeight_one, glHeight_inv] at h
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  by_contra h2
  have h0 := glHeight_nonneg g
  have : hl g < 1 := by nlinarith
  nlinarith
end loc
theorem continuous_glHeight {ι R : Type} [Fintype ι] [DecidableEq ι] [NormedCommRing R] :
    Continuous (hl : GL ι R → ℝ) :=
  (mnorm_cont.comp Units.continuous_val).max (mnorm_cont.comp Units.continuous_coe_inv)
def symplecticToGL {n : ℕ} {A : Type} [CommRing A] : Sp n A →* GL (Fin n ⊕ Fin n) A :=
  (Sp n A).subtype.toHomUnits
theorem glHeight_symplecticToGL {n : ℕ} {A : Type} [NormedCommRing A] (g : Sp n A) : hl (symplecticToGL g) = matrixEntrySupNorm g.val := by
  show max (matrixEntrySupNorm g.val) (matrixEntrySupNorm (g⁻¹).val) = _
  rw [mnorm_symplectic_inv, max_self]
theorem symplecticToGL_cont {n : ℕ} {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (symplecticToGL : Sp n A → _) :=
  cont_gl continuous_symplectic_entry fun i j => (continuous_symplectic_entry i j).comp continuous_inv
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def htf (g : GL ι (Af F S0)) : ℝ := ∏ᶠ v, hl (R := Fv F v.1) (GeneralLinearGroup.map (finiteAdeleEval v) g)
def prW (w : InfinitePlace F) : RR F S0 →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
def prS (v : S0) : RR F S0 →+* Fv F v.1 :=
  (Pi.evalRingHom (fun v : S0 => Fv F v.1) v).comp (RingHom.snd _ _)
theorem adelicHeightGL_eq_prod (a : AdelicGL F S0 ι) : adelicHeightGL a = (∏ w, hl (R := ℝ) (GeneralLinearGroup.map (prW w) a.1)) *
    (∏ v, hl (R := Fv F v.1) (GeneralLinearGroup.map (prS v) a.1)) * htf a.2 := rfl
theorem htA_eq (g : GA F S0 n) : htA g = (∏ w, hl (symplecticToGL (g.1.1 w))) * (∏ v, hl (symplecticToGL (g.1.2 v))) *
    htf (symplecticToGL g.2) := by
  simp only [glHeight_symplecticToGL, htA, htf]
  congr 1
  exact finprod_congr fun v => (glHeight_symplecticToGL (spMap (finiteAdeleEval v) g.2)).symm.trans (congrArg hl (Units.ext rfl))
theorem finiteHeightGL_inv (g : GL ι (Af F S0)) : htf g⁻¹ = htf g := by simp only [htf, map_inv, glHeight_inv]
theorem adelicHeightGL_inv (a : AdelicGL F S0 ι) : adelicHeightGL a⁻¹ = adelicHeightGL a := by
  simp only [adelicHeightGL_eq_prod, Prod.fst_inv, Prod.snd_inv, map_inv, glHeight_inv, finiteHeightGL_inv]
theorem htA_inv (a : GA F S0 n) : htA a⁻¹ = htA a := by
  simp only [htA_eq, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, map_inv, glHeight_inv, finiteHeightGL_inv]
variable [Nonempty ι]
theorem finite_mulSupport_localHeightGL (g : GL ι (Af F S0)) :
    (fun v => hl (R := Fv F v.1) (GeneralLinearGroup.map (finiteAdeleEval v) g)).HasFiniteMulSupport :=
  (eventually_cofinite.1 (eventually_integralGL_of_isCompact isCompact_singleton)).subset fun _ hv h =>
    hv (glHeight_eq_one_iff.2 (h g rfl))
theorem one_le_finiteHeightGL (g : GL ι (Af F S0)) : 1 ≤ htf g := one_le_finprod fun _ => one_le_localHeightGL _
theorem finiteHeightGL_mul_le (g h : GL ι (Af F S0)) : htf (g * h) ≤ htf g * htf h := by
  rw [htf, htf, htf, ← finprod_mul_distrib (finite_mulSupport_localHeightGL g) (finite_mulSupport_localHeightGL h)]
  exact finprod_le_finprod₀ (finite_mulSupport_localHeightGL _) (fun _ => glHeight_nonneg _) ((finite_mulSupport_localHeightGL g).mul (finite_mulSupport_localHeightGL h))
    fun v => by simp only [map_mul]; exact glHeight_mul_le_nonarchimedean _ _
theorem finiteHeightGL_mul_integral (g : GL ι (Af F S0)) {k} (hk : k ∈ KfL S0 ι 0) : htf (g * k) = htf g :=
  finprod_congr fun v => by rw [map_mul, glHeight_mul_of_mem_integralGL _ (mem_adelicCongruenceGL_zero_iff.1 hk v)]
theorem isLocallyConstant_finiteHeightGL : IsLocallyConstant (htf : GL ι (Af F S0) → ℝ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [((isOpen_adelicCongruenceGL (ι := ι) (S0 := S0) (m := 0) (.of_forall fun _ => rfl)).preimage
    (continuous_const_mul a⁻¹)).mem_nhds (x := a) (by simp)] with b hb
  rw [← finiteHeightGL_mul_integral a hb, mul_inv_cancel_left]
theorem ht_aux_mul (x x' : InfinitePlace F → GL ι ℝ) (y y' : (v : S0) → GL ι (Fv F v.1))
    (z z' : GL ι (Af F S0)) : (∏ w, hl (x w * x' w)) * (∏ v, hl (y v * y' v)) * htf (z * z') ≤
    (Fintype.card ι : ℝ) ^ Fintype.card (InfinitePlace F) * (((∏ w, hl (x w)) * (∏ v, hl (y v)) * htf z) *
      ((∏ w, hl (x' w)) * (∏ v, hl (y' v)) * htf z')) := by
  have h1 : ∏ w, hl (x w * x' w) ≤ ∏ w, (Fintype.card ι * (hl (x w) * hl (x' w))) :=
    Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun _ _ => glHeight_mul_le_card_mul _ _
  have h2 : ∏ v, hl (y v * y' v) ≤ ∏ v, (hl (y v) * hl (y' v)) :=
    Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun _ _ => glHeight_mul_le_nonarchimedean _ _
  have p1 : 0 ≤ ∏ w, hl (x w * x' w) := Finset.prod_nonneg fun _ _ => glHeight_nonneg _
  have p2 : 0 ≤ ∏ v, hl (y v * y' v) := Finset.prod_nonneg fun _ _ => glHeight_nonneg _
  refine (mul_le_mul (mul_le_mul h1 h2 p2 (p1.trans h1)) (finiteHeightGL_mul_le z z')
    (zero_le_one.trans (one_le_finiteHeightGL _)) (mul_nonneg (p1.trans h1) (p2.trans h2))).trans_eq ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
theorem ht_aux_low (x : InfinitePlace F → GL ι ℝ) (y : (v : S0) → GL ι (Fv F v.1))
    (z : GL ι (Af F S0)) : ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card (InfinitePlace F) ≤
    (∏ w, hl (x w)) * (∏ v, hl (y v)) * htf z := by
  have h1 : ∏ _w : InfinitePlace F, (Fintype.card ι : ℝ)⁻¹ ≤ ∏ w, hl (x w) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => inv_card_le_glHeight _
  have h2 : ∏ _v : S0, (1 : ℝ) ≤ ∏ v, hl (y v) :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => one_le_localHeightGL _
  rw [Finset.prod_const, Finset.card_univ] at h1
  rw [Finset.prod_const_one] at h2
  have p1 : 0 ≤ ∏ w, hl (x w) := Finset.prod_nonneg fun _ _ => glHeight_nonneg _
  rw [mul_assoc]
  exact h1.trans (le_mul_of_one_le_right p1 (one_le_mul_of_one_le_of_one_le h2 (one_le_finiteHeightGL z)))
theorem adelicHeightGL_mul_le (a b : AdelicGL F S0 ι) : adelicHeightGL (a * b) ≤
    (Fintype.card ι : ℝ) ^ Fintype.card (InfinitePlace F) * (adelicHeightGL a * adelicHeightGL b) := by
  simp only [adelicHeightGL_eq_prod, Prod.fst_mul, Prod.snd_mul, map_mul]; exact ht_aux_mul _ _ _ _ _ _
theorem inv_card_pow_le_adelicHeightGL (a : AdelicGL F S0 ι) :
    ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card (InfinitePlace F) ≤ adelicHeightGL a := by
  rw [adelicHeightGL_eq_prod]; exact ht_aux_low _ _ _
theorem adelicHeightGL_pos (a : AdelicGL F S0 ι) : 0 < adelicHeightGL a :=
  lt_of_lt_of_le (pow_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) _) (inv_card_pow_le_adelicHeightGL a)
theorem continuous_adelicHeightGL : Continuous (adelicHeightGL : AdelicGL F S0 ι → ℝ) := by
  rw [funext adelicHeightGL_eq_prod]
  exact ((continuous_finsetProd _ fun w _ => continuous_glHeight.comp ((glMap_cont
    ((continuous_apply w).comp continuous_fst)).comp continuous_fst)).mul
    (continuous_finsetProd _ fun w _ => continuous_glHeight.comp ((glMap_cont
    ((continuous_apply w).comp continuous_snd)).comp continuous_fst))).mul
    (isLocallyConstant_finiteHeightGL.continuous.comp continuous_snd)
theorem adelicHeightGL_bounded_of_isCompact {K : Set (AdelicGL F S0 ι)} (hK : IsCompact K) : ∃ C, ∀ a ∈ K, adelicHeightGL a ≤ C :=
  let ⟨C, h⟩ := (hK.image continuous_adelicHeightGL).bddAbove; ⟨C, fun a ha => h ⟨a, ha, rfl⟩⟩
variable [NeZero n]
theorem htA_mul (a b : GA F S0 n) : htA (a * b) ≤
    (2 * n : ℝ) ^ Fintype.card (InfinitePlace F) * (htA a * htA b) := by
  simp only [htA_eq, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
  rw [show (2 * n : ℝ) = Fintype.card (Fin n ⊕ Fin n) by simp [two_mul]]
  exact ht_aux_mul _ _ _ _ _ _
theorem htA_lower (a : GA F S0 n) : ((2 * n : ℝ)⁻¹) ^ Fintype.card (InfinitePlace F) ≤ htA a := by
  rw [htA_eq, show (2 * n : ℝ) = Fintype.card (Fin n ⊕ Fin n) by simp [two_mul]]
  exact ht_aux_low _ _ _
theorem htA_pos (a : GA F S0 n) : 0 < htA a :=
  lt_of_lt_of_le (pow_pos (inv_pos.2 (mul_pos two_pos (by exact_mod_cast NeZero.pos n))) _) (htA_lower a)
theorem htA_cont : Continuous (htA : GA F S0 n → ℝ) := by
  rw [funext htA_eq]
  exact ((continuous_finsetProd _ fun w _ => continuous_glHeight.comp (symplecticToGL_cont.comp (by fun_prop))).mul
    (continuous_finsetProd _ fun w _ => continuous_glHeight.comp (symplecticToGL_cont.comp (by fun_prop)))).mul
    (isLocallyConstant_finiteHeightGL.continuous.comp (symplecticToGL_cont.comp continuous_snd))
theorem htA_bdd {K : Set (GA F S0 n)} (hK : IsCompact K) : ∃ C, ∀ a ∈ K, htA a ≤ C :=
  let ⟨C, h⟩ := (hK.image htA_cont).bddAbove; ⟨C, fun a ha => h ⟨a, ha, rfl⟩⟩
end SymplecticTransfer
end
end
section
end
