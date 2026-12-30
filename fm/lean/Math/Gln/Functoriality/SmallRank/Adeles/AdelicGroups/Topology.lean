import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
instance countF : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
instance countPl : Countable (Pl F) := by
  have h := (summable_residueCard_rpow_neg₂ (F := F) one_lt_two).countable_support
  rw [← Set.countable_univ_iff]
  exact h.mono fun v _ => (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne'
theorem int_coe (v : Pl F) : (v.adicCompletionIntegers F : Set (Fv F v)) = {x | ‖x‖ ≤ 1} :=
  Set.ext mem_int_iff
theorem exists_small (v : Pl F) (B : ℝ) : ∃ d : 𝓞 F, d ≠ 0 ∧ ‖toV v (d : F)‖ * B ≤ 1 := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have h1 := (norm_toCompletion_lt_one_iff₂ (v := v) a).2 ha
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const B
  rw [zero_mul] at this
  obtain ⟨k, hk⟩ := (this.eventually (ge_mem_nhds one_pos)).exists
  exact ⟨a ^ k, pow_ne_zero _ h0, by simpa using hk⟩
theorem finite_bdd (P : Finset (Pl F)) (B : ℝ) : {x : F | (∀ w : InfinitePlace F, w x ≤ B) ∧
    (∀ v ∈ P, ‖toV v x‖ ≤ B) ∧ ∀ v ∉ P, ‖toV v x‖ ≤ 1}.Finite := by
  classical
  choose d hd0 hd using fun v : Pl F => exists_small v B
  set D : 𝓞 F := ∏ v ∈ P, d v with hD
  have D0 : (D : F) ≠ 0 := by
    have : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hd0 v
    exact_mod_cast this
  obtain ⟨C, hC⟩ := (Set.finite_range fun w : InfinitePlace F => w (D : F) * B).bddAbove
  refine Set.Finite.of_finite_image (f := fun x => (D : F) * x)
    ((Embeddings.finite_of_norm_le F ℂ C).subset ?_) (mul_right_injective₀ D0).injOn
  rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
  constructor
  · have : (D : F) * x ∈ (algebraMap (𝓞 F) F).range := by
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one F _ fun v => ?_
      have : ‖toV v ((D : F) * x)‖ ≤ 1 := by
        rw [map_mul, norm_mul]
        by_cases hv : v ∈ P
        · have e : (D : F) = ((∏ u ∈ P.erase v, d u : 𝓞 F) : F) * (d v : F) := by
            rw [hD, ← Finset.prod_erase_mul P d hv]; rfl
          rw [e, map_mul, norm_mul, mul_assoc]
          exact mul_le_one₀ (norm_toCompletion_integer_le_one _) (by positivity)
            ((mul_le_mul_of_nonneg_left (h2 v hv) (norm_nonneg _)).trans (hd v))
        · exact mul_le_one₀ (norm_toCompletion_integer_le_one _) (norm_nonneg _) (h3 v hv)
      rw [← mem_int_iff, HeightOneSpectrum.mem_adicCompletionIntegers] at this
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact this
    obtain ⟨a, ha⟩ := this
    show IsIntegral ℤ ((D : F) * x)
    rw [← ha]; exact a.isIntegral_coe
  · intro φ
    show ‖φ ((D : F) * x)‖ ≤ C
    rw [← InfinitePlace.apply, map_mul]
    exact (mul_le_mul_of_nonneg_left (h1 _) (apply_nonneg _ _)).trans (hC ⟨_, rfl⟩)
variable [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem int_open' (v : Pf F S0) : IsOpen (v.1.adicCompletionIntegers F : Set (Fv F v.1)) :=
  Valued.isOpen_valuationSubring _
instance isTopologicalRing_finiteAdeles : IsTopologicalRing (Af F S0) :=
  haveI : Fact (∀ v : Pf F S0, IsOpen (v.1.adicCompletionIntegers F : Set (Fv F v.1))) := ⟨int_open'⟩
  RestrictedProduct.isTopologicalRing (fun v : Pf F S0 => Fv F v.1)
instance instT2SpaceFiniteAdeles : T2Space (Af F S0) := inferInstanceAs <|
  T2Space (Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F])
instance finiteAdelesLocallyCompact : LocallyCompactSpace (Af F S0) :=
  haveI : Fact (∀ v : Pf F S0, IsOpen (v.1.adicCompletionIntegers F : Set (Fv F v.1))) := ⟨int_open'⟩
  RestrictedProduct.locallyCompactSpace_of_addGroup (fun v : Pf F S0 => Fv F v.1)
    (B := fun v => v.1.adicCompletionIntegers F)
    (.of_forall fun v => by rw [int_coe]; exact isCompact_int v.1)
theorem cof_le (T : Finset (Pf F S0)) : cofinite ≤ 𝓟 ((T : Set (Pf F S0))ᶜ) :=
  le_principal_iff.2 T.finite_toSet.compl_mem_cofinite
def AfT (T : Finset (Pf F S0)) : Set (Af F S0) := {x | ∀ v ∉ T, ‖finiteAdeleEval v x‖ ≤ 1}
theorem isOpen_adelesIntegralOutside (T : Finset (Pf F S0)) : IsOpen (AfT T) := by
  have := RestrictedProduct.isOpen_forall_imp_mem (R := fun v : Pf F S0 => Fv F v.1) int_open'
    (p := fun v => v ∉ T)
  have e : AfT T = {f : Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F] | ∀ v, v ∉ T →
      f.1 v ∈ (v.1.adicCompletionIntegers F : Set (Fv F v.1))} :=
    Set.ext fun x => forall₂_congr fun v _ => (mem_int_iff _).symm
  rw [e]; exact this
theorem exists_mem_adelesIntegralOutside (x : Af F S0) : ∃ T, x ∈ AfT T :=
  ⟨(eventually_norm_finiteAdeleEval_le_one x).toFinset, fun v hv => by simpa using hv⟩
theorem exists_subset_adelesIntegralOutside_of_isCompact {K : Set (Af F S0)} (hK : IsCompact K) : ∃ T, K ⊆ AfT T := by
  classical
  refine hK.elim_directed_cover AfT isOpen_adelesIntegralOutside (fun x _ => Set.mem_iUnion.2 (exists_mem_adelesIntegralOutside x)) ?_
  exact directed_of_isDirected_le fun T T' h x hx v hv => hx v fun h' => hv (Finset.mem_of_subset h h')
instance finiteAdelesSecondCountable : SecondCountableTopology (Af F S0) := by
  have (T : Finset (Pf F S0)) : SecondCountableTopology (AfT T) := by
    have h1 := (RestrictedProduct.isEmbedding_coe_of_principal (R := fun v : Pf F S0 => Fv F v.1)
      (A := fun v => v.1.adicCompletionIntegers F)
      (S := (T : Set (Pf F S0))ᶜ)).secondCountableTopology
    have h2 := (RestrictedProduct.isEmbedding_inclusion_principal (R := fun v : Pf F S0 => Fv F v.1)
      (A := fun v => v.1.adicCompletionIntegers F) (cof_le T)).toHomeomorph.symm.secondCountableTopology
    rw [RestrictedProduct.range_inclusion] at h2
    have e : AfT T = {x : Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F] |
        ∀ᶠ v in 𝓟 ((T : Set (Pf F S0))ᶜ), x v ∈ (v.1.adicCompletionIntegers F : Set (Fv F v.1))} := by
      ext x; exact forall₂_congr fun v _ => (mem_int_iff _).symm
    rw [e]; exact h2
  exact TopologicalSpace.secondCountableTopology_of_countable_cover isOpen_adelesIntegralOutside
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_mem_adelesIntegralOutside x))
theorem continuous_finiteAdeleEval (v : Pf F S0) : Continuous (finiteAdeleEval v) := RestrictedProduct.continuous_eval v
def Af.mk' (x : (v : Pf F S0) → Fv F v.1) (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) : Af F S0 :=
  ⟨x, h.mono fun v hv => (mem_int_iff (x v)).2 hv⟩
@[simp] theorem finiteAdeleEval_mk (x : (v : Pf F S0) → Fv F v.1) (h) (v) : finiteAdeleEval v (Af.mk' x h) = x v := rfl
variable (F S0) in
def IntegralFiniteAdeles₃ : Subring (Af F S0) where
  carrier := {x | ∀ v, ‖finiteAdeleEval v x‖ ≤ 1}
  mul_mem' ha hb v := by rw [map_mul, norm_mul]; exact mul_le_one₀ (ha v) (norm_nonneg _) (hb v)
  one_mem' v := by simp
  add_mem' ha hb v := by rw [map_add]; exact norm_add_le_of_le_local (ha v) (hb v)
  zero_mem' v := by simp
  neg_mem' ha v := by rw [map_neg, norm_neg]; exact ha v
theorem mem_integralFiniteAdeles_iff {x : Af F S0} : x ∈ IntegralFiniteAdeles₃ F S0 ↔ ∀ v, ‖finiteAdeleEval v x‖ ≤ 1 := Iff.rfl
theorem isOpen_integralFiniteAdeles₃ : IsOpen (IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) := by
  convert isOpen_adelesIntegralOutside (S0 := S0) ∅ using 1
  ext x; simp [AfT, mem_integralFiniteAdeles_iff]
theorem isCompact_integralFiniteAdeles₃ : IsCompact (IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) := by
  have (v : Pf F S0) : CompactSpace (v.1.adicCompletionIntegers F : Set (Fv F v.1)) :=
    isCompact_iff_compactSpace.1 (by rw [int_coe]; exact isCompact_int v.1)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Pf F S0 => Fv F v.1) (A := fun v => v.1.adicCompletionIntegers F)
    (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  have e : (IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) = {f : Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F] |
      ∀ v, f.1 v ∈ (v.1.adicCompletionIntegers F : Set (Fv F v.1))} :=
    Set.ext fun x => forall_congr' fun v => (mem_int_iff _).symm
  rw [e]; exact h
theorem continuous_finiteAdeles_of_components₂ {X : Type*} [TopologicalSpace X] {f : X → Af F S0} (T : Finset (Pf F S0))
    (hT : ∀ x, ∀ v ∉ T, ‖finiteAdeleEval v (f x)‖ ≤ 1) (h : ∀ v, Continuous fun x => finiteAdeleEval v (f x)) :
    Continuous f := by
  let g : X → Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F]_[𝓟 ((T : Set (Pf F S0))ᶜ)] :=
    fun x => ⟨(f x).1, fun v hv => (mem_int_iff _).2 (hT x v hv)⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal_iff_forall.2 h
  exact (RestrictedProduct.continuous_inclusion (cof_le T)).comp hg
theorem finiteAdelicAbs_eq_one {a : (Af F S0)ˣ} (h : a.val ∈ IntegralFiniteAdeles₃ F S0) (h' : (a⁻¹).val ∈ IntegralFiniteAdeles₃ F S0) :
    finiteAdelicAbs F S0 a.val = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun v => le_antisymm (h v) ?_
  have : ‖finiteAdeleEval v a.val‖ * ‖finiteAdeleEval v (a⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [h v, h' v, norm_nonneg (finiteAdeleEval v a.val), norm_nonneg (finiteAdeleEval v (a⁻¹).val)]
theorem finiteAdelicAbs_locConst : IsLocallyConstant fun a : (Af F S0)ˣ => finiteAdelicAbs F S0 a.val := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have ho : IsOpen {b : (Af F S0)ˣ | (a⁻¹ * b).val ∈ IntegralFiniteAdeles₃ F S0 ∧ ((a⁻¹ * b)⁻¹).val ∈ IntegralFiniteAdeles₃ F S0} :=
    (isOpen_integralFiniteAdeles₃.preimage (Units.continuous_val.comp (by fun_prop))).inter
      (isOpen_integralFiniteAdeles₃.preimage (Units.continuous_coe_inv.comp (by fun_prop)))
  filter_upwards [ho.mem_nhds (by simp [one_mem])] with b hb
  have : b = a * (a⁻¹ * b) := by simp
  rw [this, Units.val_mul, finiteAdelicAbs_mul a.isUnit (Units.isUnit _), finiteAdelicAbs_eq_one hb.1 hb.2, mul_one]
theorem finiteAdelicAbs_cont : Continuous fun a : (Af F S0)ˣ => finiteAdelicAbs F S0 a.val := finiteAdelicAbs_locConst.continuous
theorem semilocalAbs_cont : Continuous (semilocalAbs F S0) := by unfold semilocalAbs; fun_prop
theorem F_discrete {K : Set (RR F S0 × Af F S0)} (hK : IsCompact K) :
    {x : F | (toSemilocalRing F S0 x, toFiniteAdelesAway F S0 x) ∈ K}.Finite := by
  classical
  obtain ⟨T, hT⟩ := exists_subset_adelesIntegralOutside_of_isCompact (hK.image continuous_snd)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => (x.1, fun v : T => finiteAdeleEval v.1 x.2))
    (continuous_fst.prodMk (continuous_pi fun v => (continuous_finiteAdeleEval v.1).comp continuous_snd)).continuousOn
  refine (finite_bdd (S0 ∪ T.image Subtype.val) B).subset fun x hx => ?_
  have h := hB _ hx
  simp only [Prod.norm_def, max_le_iff] at h
  refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w)]
    exact (norm_le_pi_norm _ w).trans h.1.1
  · rcases Finset.mem_union.1 hv with hv | hv
    · exact (norm_le_pi_norm _ (⟨v, hv⟩ : S0)).trans h.1.2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact (norm_le_pi_norm _ (⟨u, hu⟩ : T)).trans h.2
  · rw [Finset.mem_union, not_or] at hv
    exact hT ⟨_, hx, rfl⟩ ⟨v, hv.1⟩ fun h' => hv.2 (Finset.mem_image.2 ⟨_, h', rfl⟩)
example : IsTopologicalRing (RR F S0) := inferInstance
example : T2Space (RR F S0) := inferInstance
example : LocallyCompactSpace (RR F S0) := inferInstance
example : SecondCountableTopology (RR F S0) := inferInstance
example : BorelSpace (RR F S0) := inferInstance
example (v : Pl F) : IsTopologicalRing (Fv F v) := inferInstance
example (v : Pl F) : SecondCountableTopology (Fv F v) := inferInstance
example (v : Pl F) (n : ℕ) : BorelSpace (Fin n → Fv F v) := inferInstance
example : Countable (Pf F S0) := inferInstance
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
section gen
variable {A : Type} [CommRing A] [TopologicalSpace A] {n : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
instance matrixSecondCountable [Fintype κ] [SecondCountableTopology A] : SecondCountableTopology (Matrix ι κ A) :=
  inferInstanceAs (SecondCountableTopology (ι → κ → A))
instance locallyCompactSpace_matrix [Fintype κ] [LocallyCompactSpace A] : LocallyCompactSpace (Matrix ι κ A) :=
  inferInstanceAs (LocallyCompactSpace (ι → κ → A))
instance borelSpace_symplectic : BorelSpace (Sp n A) := ⟨rfl⟩
instance glBorel : BorelSpace (GL ι A) := ⟨rfl⟩
instance secondCountable_symplectic [SecondCountableTopology A] : SecondCountableTopology (Sp n A) :=
  IsEmbedding.subtypeVal.secondCountableTopology
instance glSecondCountable [SecondCountableTopology A] : SecondCountableTopology (GL ι A) :=
  haveI : SecondCountableTopology (Matrix ι ι A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
instance secondCountable_symmetricMatrix [SecondCountableTopology A] : SecondCountableTopology (Sym n A) :=
  IsEmbedding.subtypeVal.secondCountableTopology
instance secondCountable_subgroup {G : Type} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
instance borelSpace_subgroup {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) : BorelSpace H := Subtype.borelSpace (H : Set G)
theorem locallyCompactSpace_closed_subgroup {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    {H : Subgroup G} (h : IsClosed (H : Set G)) : LocallyCompactSpace H := h.locallyCompactSpace
theorem continuous_symplectic_entry (i j) : Continuous fun g : Sp n A => g.val i j := (continuous_subtype_val (p := fun g => g ∈ Sp n A)).matrix_elem i j
theorem gl_entry_cont (i j) : Continuous fun g : GL ι A => g.val i j := Units.continuous_val.matrix_elem i j
theorem gl_inv_entry_cont (i j) : Continuous fun g : GL ι A => (g⁻¹).val i j := Units.continuous_coe_inv.matrix_elem i j
theorem continuous_symplectic_of_entries {X : Type*} [TopologicalSpace X] {f : X → Sp n A}
    (h : ∀ i j, Continuous fun x => (f x).val i j) : Continuous f := (continuous_matrix h).subtype_mk _
theorem cont_gl {X : Type*} [TopologicalSpace X] {f : X → GL ι A}
    (h : ∀ i j, Continuous fun x => (f x).val i j)
    (h' : ∀ i j, Continuous fun x => ((f x)⁻¹).val i j) : Continuous f := Units.continuous_iff.2 ⟨continuous_matrix h, continuous_matrix h'⟩
theorem spMap_cont {B : Type} [CommRing B] [TopologicalSpace B] {f : A →+* B} (hf : Continuous f) :
    Continuous (spMap (n := n) f) := continuous_symplectic_of_entries fun i j => hf.comp (continuous_symplectic_entry i j)
theorem glMap_cont {B : Type} [CommRing B] [TopologicalSpace B] {f : A →+* B} (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := ι) f) :=
  cont_gl (fun i j => hf.comp (gl_entry_cont i j)) fun i j => hf.comp (gl_inv_entry_cont i j)
theorem continuous_siegelLevi₂ : Continuous (mS : GL (Fin n) A → Sp n A) := continuous_symplectic_of_entries fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [gl_entry_cont i j, continuous_const, continuous_const, gl_inv_entry_cont j i]
theorem continuous_siegelUnipotent : Continuous (nS : Sym n A → Sp n A) := continuous_symplectic_of_entries fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [continuous_const, continuous_subtype_val.matrix_elem i j, continuous_const, continuous_const]
theorem continuous_diagonalGL₂ : Continuous (dg : (Fin n → Aˣ) → GL (Fin n) A) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_diagonal
    (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)),
    Continuous.matrix_diagonal
    (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))⟩
theorem starGL_cont : Continuous (starGL : GL (Fin n) A → GL (Fin n) A) :=
  cont_gl (fun i j => gl_inv_entry_cont j.rev i.rev) fun i j => gl_entry_cont j.rev i.rev
variable [IsTopologicalRing A]
instance isTopologicalGroup_symplectic : IsTopologicalGroup (Sp n A) :=
  { continuous_mul := continuous_mul
    continuous_inv := Continuous.subtype_mk
      ((continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
        continuous_const) _ }
example : IsTopologicalGroup (GL ι A) := inferInstance
example : IsTopologicalAddGroup (Sym n A) := inferInstance
theorem gl_det_cont : Continuous fun g : GL ι A => g.val.det := Units.continuous_val.matrix_det
theorem continuous_generalLinearGroup_det : Continuous (GeneralLinearGroup.det : GL ι A → Aˣ) :=
  Units.continuous_iff.2 ⟨gl_det_cont, Units.continuous_coe_inv.matrix_det⟩
theorem continuous_superdiagonalSum [LinearOrder κ] [Fintype κ] : Continuous (supA : Matrix κ κ A → A) := by
  unfold supA
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  exacts [continuous_id.matrix_elem i j, continuous_const]
theorem continuous_genericCharacterArg (h : A) : Continuous (genericCharacterArg h : Sp n A → A) := by
  unfold genericCharacterArg
  refine (continuous_superdiagonalSum.comp (continuous_matrix fun i j => continuous_symplectic_entry _ _)).add
    (Continuous.mul (Continuous.dotProduct (Continuous.matrix_vecMul continuous_const
      (continuous_matrix fun i j => continuous_symplectic_entry _ _)) continuous_const) continuous_const)
variable [T2Space A]
theorem isClosedEmbedding_symplectic_val : IsClosedEmbedding (Subtype.val : Sp n A → Mat n A) :=
  IsClosed.isClosedEmbedding_subtypeVal (s := {g : Mat n A | g * J (Fin n) A * gᵀ = J (Fin n) A})
    (isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_transpose) continuous_const)
theorem sym_closedEmb : IsClosedEmbedding (Subtype.val : Sym n A → Matrix (Fin n) (Fin n) A) :=
  IsClosed.isClosedEmbedding_subtypeVal (s := {g : Matrix (Fin n) (Fin n) A | gᵀ = g})
    (isClosed_eq continuous_id.matrix_transpose continuous_id)
theorem gl_closedEmb :
    IsClosedEmbedding fun g : GL ι A => ((g.val, (g⁻¹).val) : Matrix ι ι A × Matrix ι ι A) :=
  ((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    Units.isClosedEmbedding_embedProduct
theorem rad_closed (wt : ι → ℤ) : IsClosed {g : Matrix ι ι A | Rad wt g} := by
  simp only [Rad, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.matrix_elem a b) continuous_const
theorem unipotentRadicalSp_closed (wt) : IsClosed (unipotentRadicalSp (n := n) wt A : Set (Sp n A)) := by
  convert (rad_closed wt).preimage (continuous_subtype_val (p := fun g => g ∈ Sp n A)) using 1
  ext g; exact mem_unipotentRadicalSp
theorem isClosed_unipotentRadicalGL (wt : ι → ℤ) : IsClosed (unipotentRadicalGL wt A : Set (GL ι A)) := by
  convert (rad_closed (A := A) wt).preimage Units.continuous_val using 1
  ext g; exact mem_unipotentRadicalGL
example : T2Space (Sp n A) := inferInstance
example : T2Space (GL ι A) := inferInstance
variable [LocallyCompactSpace A]
instance locallyCompactSpace_symplectic : LocallyCompactSpace (Sp n A) := isClosedEmbedding_symplectic_val.locallyCompactSpace
instance locallyCompactSpace_symmetricMatrix : LocallyCompactSpace (Sym n A) := sym_closedEmb.locallyCompactSpace
example : LocallyCompactSpace (GL ι A) := inferInstance
theorem isClosed_unitriangularGroup {ι : Type} [Fintype ι] [LinearOrder ι] : IsClosed (unitriangularSubgroup ι A : Set (GL ι A)) := by
  have : (unitriangularSubgroup ι A : Set (GL ι A)) = ⋂ i, ⋂ j, ⋂ (_ : j ≤ i), {u | u.val i j = (1 : Matrix ι ι A) i j} := by
    ext u; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (gl_entry_cont a b) continuous_const
instance locallyCompactSpace_unipotentGL {ι : Type} [Fintype ι] [LinearOrder ι] : LocallyCompactSpace (unitriangularSubgroup ι A) :=
  locallyCompactSpace_closed_subgroup isClosed_unitriangularGroup
instance locallyCompactSpace_radical_symplectic (wt) : LocallyCompactSpace (unipotentRadicalSp (n := n) wt A) := locallyCompactSpace_closed_subgroup (unipotentRadicalSp_closed wt)
instance locallyCompactSpace_radical_generalLinear (wt : ι → ℤ) : LocallyCompactSpace (unipotentRadicalGL wt A) := locallyCompactSpace_closed_subgroup (isClosed_unipotentRadicalGL wt)
end gen
section glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem isClosed_adelicRadicalSp (wt) : IsClosed (adelicUnipotentRadicalSp (n := n) S0 wt : Set (GA F S0 n)) := by
  have : (adelicUnipotentRadicalSp (n := n) S0 wt : Set (GA F S0 n)) = 
      (⋂ w, (fun g => g.1.1 w) ⁻¹' (unipotentRadicalSp wt ℝ : Set (Sp n ℝ))) ∩
      ((⋂ v : S0, (fun g => g.1.2 v) ⁻¹' (unipotentRadicalSp wt (Fv F v.1) : Set (Sp n (Fv F v.1)))) ∩
        Prod.snd ⁻¹' (unipotentRadicalSp wt (Af F S0) : Set (Sp n (Af F S0)))) := by
    ext g; simp [mem_adelicRadicalSp_iff_unipotentRadicalSp]
  rw [this]
  exact (isClosed_iInter fun w => (unipotentRadicalSp_closed wt).preimage (by fun_prop)).inter
    ((isClosed_iInter fun w => (unipotentRadicalSp_closed wt).preimage (by fun_prop)).inter
      ((unipotentRadicalSp_closed wt).preimage continuous_snd))
theorem isClosed_adelicRadicalGL (wt : ι → ℤ) : IsClosed (adelicUnipotentRadicalGL F S0 ι wt : Set (AdelicGL F S0 ι)) := by
  convert ((isClosed_unipotentRadicalGL (A := RR F S0) wt).prod (isClosed_unipotentRadicalGL (A := Af F S0) wt)) using 1
  ext g; simp [mem_adelicRadicalGL_iff, mem_unipotentRadicalGL]
theorem abDet_cont : Continuous (abDet : AdelicGL F S0 ι → ℝ) := by
  have h1 := (semilocalAbs_cont (F := F) (S0 := S0)).comp (gl_det_cont (ι := ι))
  have h2 : Continuous fun g : GL ι (Af F S0) => finiteAdelicAbs F S0 g.val.det := by
    simpa [Function.comp_def] using (finiteAdelicAbs_cont (F := F) (S0 := S0)).comp (continuous_generalLinearGroup_det (ι := ι))
  exact (h1.comp continuous_fst).mul (h2.comp continuous_snd)
theorem isClosed_normOneAdelicGL : IsClosed (G1 F S0 ι : Set (AdelicGL F S0 ι)) := by
  convert isClosed_eq (abDet_cont (F := F) (S0 := S0) (ι := ι)) (continuous_const (y := 1)) using 1
  ext g; exact mem_normOneAdelicGL_iff
instance locallyCompactSpace_adelic_radical_symplectic (wt) : LocallyCompactSpace (adelicUnipotentRadicalSp (n := n) S0 wt) := locallyCompactSpace_closed_subgroup (isClosed_adelicRadicalSp wt)
instance locallyCompactSpace_adelicRadicalGL (wt : ι → ℤ) : LocallyCompactSpace (adelicUnipotentRadicalGL F S0 ι wt) := locallyCompactSpace_closed_subgroup (isClosed_adelicRadicalGL wt)
instance locallyCompactSpace_normOne_subgroup : LocallyCompactSpace (G1 F S0 ι) := locallyCompactSpace_closed_subgroup isClosed_normOneAdelicGL
instance locallyCompactSpace_radical_subgroupOf_normOne (wt : ι → ℤ) : LocallyCompactSpace ((adelicUnipotentRadicalGL F S0 ι wt).subgroupOf (G1 F S0 ι)) :=
  locallyCompactSpace_closed_subgroup ((isClosed_adelicRadicalGL wt).preimage continuous_subtype_val)
abbrev IsLocallyCompactBorelGroup (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] : Prop :=
  IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧ SecondCountableTopology H ∧ BorelSpace H
example : IsLocallyCompactBorelGroup (GS F S0 n) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example : IsLocallyCompactBorelGroup (SAdicSymplecticGroup F S0 n) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example : IsLocallyCompactBorelGroup (GA F S0 n) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example : IsLocallyCompactBorelGroup (AdelicGL F S0 ι) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example : IsLocallyCompactBorelGroup (G1 F S0 ι) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example (wt) : IsLocallyCompactBorelGroup (adelicUnipotentRadicalSp (n := n) S0 wt) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example (wt : ι → ℤ) : IsLocallyCompactBorelGroup ((adelicUnipotentRadicalGL F S0 ι wt).subgroupOf (G1 F S0 ι)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example (wt) : IsLocallyCompactBorelGroup (unipotentRadicalSp (n := n) wt ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
example (v : Pl F) (wt : ι → ℤ) : IsLocallyCompactBorelGroup (unipotentRadicalGL wt (Fv F v)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
end glob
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
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem isCompact_integralMatrices {κ : Type} [Fintype κ] : IsCompact {g : Matrix ι κ (Fv F v) | IsIntegralMatrix₃ v g} := by
  have := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : κ => isCompact_int v
  have e : {g : Matrix ι κ (Fv F v) | IsIntegralMatrix₃ v g} =
      (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => {x : Fv F v | ‖x‖ ≤ 1}) :=
    Set.ext fun g => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [e]; exact this
theorem isOpen_integralMatrices {κ : Type} [Fintype κ] : IsOpen {g : Matrix ι κ (Fv F v) | IsIntegralMatrix₃ v g} := by
  simp only [IsIntegralMatrix₃, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_int v).preimage (continuous_id.matrix_elem i j)
theorem isOpen_Kv : IsOpen (Kv n v : Set (Sp n (Fv F v))) := by
  convert (isOpen_integralMatrices (v := v)).preimage (continuous_subtype_val (p := fun g => g ∈ Sp n (Fv F v))) using 1
  ext g; exact mem_integralSp_iff
theorem isCompact_integralSp : IsCompact (Kv n v : Set (Sp n (Fv F v))) := by
  convert (isClosedEmbedding_symplectic_val (n := n)).isCompact_preimage (isCompact_integralMatrices (v := v)) using 1
  ext g; exact mem_integralSp_iff
theorem integralGLSubgroup_open : IsOpen (IntegralGLSubgroup v ι : Set (GL ι (Fv F v))) := by
  convert ((isOpen_integralMatrices (v := v)).prod isOpen_integralMatrices).preimage (gl_closedEmb (ι := ι)).continuous using 1
  ext g; exact mem_integralGLSubgroup
theorem integralGLSubgroup_compact : IsCompact (IntegralGLSubgroup v ι : Set (GL ι (Fv F v))) := by
  convert (gl_closedEmb (ι := ι)).isCompact_preimage ((isCompact_integralMatrices (v := v)).prod isCompact_integralMatrices) using 1
  ext g; exact mem_integralGLSubgroup
theorem Kre_compact : IsCompact (Kre n : Set (Sp n ℝ)) := by
  have h := (isClosedEmbedding_symplectic_val (n := n) (A := ℝ)).isCompact_preimage
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  refine h.of_isClosed_subset ?_ fun k hk i _ j _ => ?_
  · convert isClosed_eq (continuous_subtype_val.matrix_mul
      (continuous_subtype_val (p := fun g => g ∈ Sp n ℝ)).matrix_transpose)
      (continuous_const (y := 1)) using 1
    ext k; exact mem_Kre
  · have e := congrFun (congrFun (mem_Kre.1 hk) i) i
    rw [mul_apply, one_apply_eq] at e
    have := Finset.single_le_sum (f := fun j => k.val i j * k.valᵀ j i)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [e] at this
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 this)
theorem symInt_open : IsOpen {b : Sym n (Fv F v) | IsIntegralMatrix₃ v b.1} := isOpen_integralMatrices.preimage continuous_subtype_val
theorem symInt_compact : IsCompact {b : Sym n (Fv F v) | IsIntegralMatrix₃ v b.1} :=
  sym_closedEmb.isCompact_preimage isCompact_integralMatrices
instance compactSpace_localIntegralSp : CompactSpace (Kv n v) := isCompact_iff_compactSpace.1 isCompact_integralSp
instance compactSpace_localIntegralGL : CompactSpace (IntegralGLSubgroup v ι) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
instance compactSpace_realMaximalCompact : CompactSpace (Kre n) := isCompact_iff_compactSpace.1 Kre_compact
variable (v) in
def Cong (m : ℕ) (g : Matrix ι ι (Fv F v)) : Prop := ∀ i j, ‖(g - 1) i j‖ ≤ (qv v)⁻¹ ^ m
theorem norm_mul_entry_le_nonarchimedean {κ μ : Type} [Fintype κ] {g : Matrix ι κ (Fv F v)} {h : Matrix κ μ (Fv F v)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ i j, ‖g i j‖ ≤ a) (hh : ∀ i j, ‖h i j‖ ≤ b) (i j) :
    ‖(g * h) i j‖ ≤ a * b := by
  rw [mul_apply]
  exact norm_sum_le_of_le_local _ _ (mul_nonneg ha hb) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hg _ _) (hh _ _) (norm_nonneg _) ha
theorem inv_residueCard_pos₂ (v : Pl F) : 0 < (qv v)⁻¹ := inv_pos.2 (residueCard_pos₃ v)
theorem inv_residueCard_lt_one₂ (v : Pl F) : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
theorem Cong.one (m : ℕ) : Cong v m (1 : Matrix ι ι (Fv F v)) := fun i j => by
  simpa using (pow_pos (inv_residueCard_pos₂ v) m).le
theorem Cong.integralMatrix_of_congruent {m : ℕ} {g : Matrix ι ι (Fv F v)} (h : Cong v m g) : IsIntegralMatrix₃ v g := fun i j => by
  rw [show g i j = (g - 1) i j + (1 : Matrix ι ι (Fv F v)) i j by simp]
  exact norm_add_le_of_le_local ((h i j).trans (pow_le_one₀ (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v).le)) (IsIntegralMatrix₃.one i j)
theorem Cong.mono {m m' : ℕ} {g : Matrix ι ι (Fv F v)} (h : Cong v m' g) (hm : m ≤ m') :
    Cong v m g := fun i j =>
  (h i j).trans (pow_le_pow_of_le_one (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v).le hm)
theorem cong_zero {g : Matrix ι ι (Fv F v)} : Cong v 0 g ↔ IsIntegralMatrix₃ v g :=
  ⟨Cong.integralMatrix_of_congruent, fun h i j => by rw [pow_zero, Matrix.sub_apply]; exact norm_sub_le_of_le_local (h i j) (IsIntegralMatrix₃.one i j)⟩
theorem Cong.mul {m : ℕ} {g h : Matrix ι ι (Fv F v)} (hg : Cong v m g) (hh : Cong v m h) :
    Cong v m (g * h) := fun i j => by
  rw [show g * h - 1 = (g - 1) * h + (h - 1) by noncomm_ring, Matrix.add_apply]
  exact norm_add_le_of_le_local (by simpa using norm_mul_entry_le_nonarchimedean (pow_pos (inv_residueCard_pos₂ v) m).le zero_le_one hg hh.integralMatrix_of_congruent i j) (hh i j)
theorem Cong.conj {m : ℕ} {g k k' : Matrix ι ι (Fv F v)} (hg : Cong v m g) (hk : IsIntegralMatrix₃ v k)
    (hk' : IsIntegralMatrix₃ v k') (e : k * k' = 1) : Cong v m (k * g * k') := fun i j => by
  rw [show k * g * k' - 1 = k * (g - 1) * k' by rw [mul_sub, sub_mul, mul_one, e]]
  have h0 := (pow_pos (inv_residueCard_pos₂ v) m).le
  simpa using norm_mul_entry_le_nonarchimedean (by simpa using h0) zero_le_one (norm_mul_entry_le_nonarchimedean zero_le_one h0 hk hg) hk' i j
theorem Cong.inv {m : ℕ} {g g' : Matrix ι ι (Fv F v)} (hg : Cong v m g) (hg' : IsIntegralMatrix₃ v g')
    (e : g' * g = 1) : Cong v m g' := fun i j => by
  rw [show g' - 1 = -(g' * (g - 1)) by rw [Matrix.mul_sub, e]; simp, Matrix.neg_apply, norm_neg]
  simpa using norm_mul_entry_le_nonarchimedean zero_le_one (pow_pos (inv_residueCard_pos₂ v) m).le hg' hg i j
theorem Cong.vec {g : Matrix ι ι (Fv F v)} (hg : Cong v 1 g) {x : ι → Fv F v} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, ‖(x ᵥ* g) j‖ ≤ r) : ‖x‖ ≤ r := by
  have h1 : ‖x‖ ≤ max r (‖x‖ * (qv v)⁻¹) := by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left hr)).2 fun j => ?_
    rw [show x j = (x ᵥ* g) j - (x ᵥ* (g - 1)) j by simp [vecMul_sub]]
    refine norm_sub_le_of_le_local (le_max_of_le_left (h j)) (le_max_of_le_right ?_)
    refine norm_sum_le_of_le_local _ _ (mul_nonneg (norm_nonneg _) (inv_residueCard_pos₂ v).le) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x k) (by simpa using hg k j) (norm_nonneg _) (norm_nonneg _)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · nlinarith [inv_residueCard_lt_one₂ v, norm_nonneg x]
theorem cong_clopen (m : ℕ) : IsClopen {g : Matrix ι ι (Fv F v) | Cong v m g} := by
  simp only [Cong, Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (isClopen_ball v _ (pow_pos (inv_residueCard_pos₂ v) m).ne').preimage
      ((continuous_id.sub continuous_const).matrix_elem i j)
theorem cong_basis :
    (𝓝 (1 : Matrix ι ι (Fv F v))).HasBasis (fun _ : ℕ => True) fun m => {g | Cong v m g} := by
  have := Metric.nhds_basis_closedBall_pow (α := ι → ι → Fv F v) (inv_residueCard_pos₂ v) (inv_residueCard_lt_one₂ v)
    (x := (1 : Matrix ι ι (Fv F v)))
  refine this.congr (fun _ => Iff.rfl) fun m _ => Set.ext fun g => ?_
  have h0 := (pow_pos (inv_residueCard_pos₂ v) m).le
  exact Metric.mem_closedBall.trans <| (dist_pi_le_iff h0).trans <| forall_congr' fun i =>
    (dist_pi_le_iff h0).trans (forall_congr' fun j => by rw [dist_eq_norm]; rfl)
variable (n v) in
def Kvc (m : ℕ) : Subgroup (Sp n (Fv F v)) where
  carrier := {g | Cong v m g.val}
  mul_mem' := Cong.mul
  one_mem' := Cong.one m
  inv_mem' {g} h := h.inv (mem_integralSp_iff.1 (inv_mem (mem_integralSp_iff.2 h.integralMatrix_of_congruent))) (congrArg Subtype.val (inv_mul_cancel g))
variable (v ι) in
def PrincipalCongruenceSubgroupGL (m : ℕ) : Subgroup (GL ι (Fv F v)) where
  carrier := {g | Cong v m g.val ∧ Cong v m (g⁻¹).val}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, by rw [_root_.mul_inv_rev]; exact hb.2.mul ha.2⟩
  one_mem' := ⟨Cong.one m, Cong.one m⟩
  inv_mem' h := ⟨h.2, h.1⟩
theorem mem_Kvc {m : ℕ} {g : Sp n (Fv F v)} : g ∈ Kvc n v m ↔ Cong v m g.val := Iff.rfl
theorem mem_principalCongruenceSubgroupGL {m : ℕ} {g : GL ι (Fv F v)} :
    g ∈ PrincipalCongruenceSubgroupGL v ι m ↔ Cong v m g.val ∧ Cong v m (g⁻¹).val := Iff.rfl
theorem mem_principalCongruenceSubgroupGL_iff {m : ℕ} {g : GL ι (Fv F v)} :
    g ∈ PrincipalCongruenceSubgroupGL v ι m ↔ g ∈ IntegralGLSubgroup v ι ∧ Cong v m g.val :=
  ⟨fun h => ⟨mem_integralGLSubgroup.2 ⟨h.1.integralMatrix_of_congruent, h.2.integralMatrix_of_congruent⟩, h.1⟩,
    fun h => ⟨h.2, h.2.inv (mem_integralGLSubgroup.1 h.1).2 g.inv_mul⟩⟩
theorem mem_principalCongruenceSubgroupGL_pos {m : ℕ} (hm : 0 < m) {g : GL ι (Fv F v)} :
    g ∈ PrincipalCongruenceSubgroupGL v ι m ↔ Cong v m g.val :=
  ⟨fun h => h.1, fun h => ⟨h, h.inv (fun i j => (norm_le_pi_norm _ j).trans
    ((h.mono hm).vec (x := (g⁻¹).val i) zero_le_one fun j' => by
      rw [← mul_apply_eq_vecMul, g.inv_mul]; exact IsIntegralMatrix₃.one i j')) g.inv_mul⟩⟩
theorem Cong.exists_gl {m : ℕ} (hm : 0 < m) {g : Matrix ι ι (Fv F v)} (h : Cong v m g) :
    ∃ k ∈ PrincipalCongruenceSubgroupGL v ι m, k.val = g := by
  have : IsUnit g := by
    rw [← vecMul_injective_iff_isUnit]
    intro x y e
    have := (h.mono hm).vec (x := x - y) le_rfl fun j => by simp only at e; simp [sub_vecMul, e]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  obtain ⟨k, rfl⟩ := this
  exact ⟨k, (mem_principalCongruenceSubgroupGL_pos hm).2 h, rfl⟩
theorem Kvc_zero : Kvc n v 0 = Kv n v := Subgroup.ext fun _ => cong_zero.trans mem_integralSp_iff.symm
theorem principalCongruenceSubgroupGL_zero : PrincipalCongruenceSubgroupGL v ι 0 = IntegralGLSubgroup v ι :=
  Subgroup.ext fun _ => (and_congr cong_zero cong_zero).trans mem_integralGLSubgroup.symm
theorem Kvc_anti : Antitone (Kvc n v) := fun _ _ h _ hg => Cong.mono hg h
theorem principalCongruenceSubgroupGL_anti : Antitone (PrincipalCongruenceSubgroupGL v ι) := fun _ _ h _ hg => ⟨hg.1.mono h, hg.2.mono h⟩
theorem Kvc_le (m : ℕ) : Kvc n v m ≤ Kv n v := Kvc_zero (n := n) (v := v) ▸ Kvc_anti (Nat.zero_le m)
theorem principalCongruenceSubgroupGL_le₄ (m : ℕ) : PrincipalCongruenceSubgroupGL v ι m ≤ IntegralGLSubgroup v ι :=
  principalCongruenceSubgroupGL_zero (ι := ι) (v := v) ▸ principalCongruenceSubgroupGL_anti (Nat.zero_le m)
theorem Kvc_open (m : ℕ) : IsOpen (Kvc n v m : Set (Sp n (Fv F v))) :=
  (cong_clopen m).isOpen.preimage continuous_subtype_val
theorem principalCongruenceSubgroupGL_open (m : ℕ) : IsOpen (PrincipalCongruenceSubgroupGL v ι m : Set (GL ι (Fv F v))) :=
  ((cong_clopen m).isOpen.prod (cong_clopen m).isOpen).preimage gl_closedEmb.continuous
theorem Kvc_compact (m : ℕ) : IsCompact (Kvc n v m : Set (Sp n (Fv F v))) :=
  isCompact_integralSp.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (Kvc_open m)) (Kvc_le m)
theorem principalCongruenceSubgroupGL_compact (m : ℕ) : IsCompact (PrincipalCongruenceSubgroupGL v ι m : Set (GL ι (Fv F v))) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (principalCongruenceSubgroupGL_open m)) (principalCongruenceSubgroupGL_le₄ m)
theorem Kvc_conj {m : ℕ} {k g : Sp n (Fv F v)} (hk : k ∈ Kv n v) (hg : g ∈ Kvc n v m) :
    k * g * k⁻¹ ∈ Kvc n v m :=
  Cong.conj hg (mem_integralSp_iff.1 hk) (mem_integralSp_iff.1 (inv_mem hk)) (congrArg Subtype.val (mul_inv_cancel k))
theorem principalCongruenceSubgroupGL_conj {m : ℕ} {k g : GL ι (Fv F v)} (hk : k ∈ IntegralGLSubgroup v ι) (hg : g ∈ PrincipalCongruenceSubgroupGL v ι m) :
    k * g * k⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι m :=
  mem_principalCongruenceSubgroupGL_iff.2 ⟨mul_mem (mul_mem hk (principalCongruenceSubgroupGL_le₄ m hg)) (inv_mem hk),
    hg.1.conj (mem_integralGLSubgroup.1 hk).1 (mem_integralGLSubgroup.1 hk).2 k.mul_inv⟩
instance Kvc_normal (m : ℕ) : ((Kvc n v m).subgroupOf (Kv n v)).Normal :=
  ⟨fun _ hg k => Kvc_conj k.2 hg⟩
instance PrincipalCongruenceSubgroupGL_normal (m : ℕ) : ((PrincipalCongruenceSubgroupGL v ι m).subgroupOf (IntegralGLSubgroup v ι)).Normal :=
  ⟨fun _ hg k => principalCongruenceSubgroupGL_conj k.2 hg⟩
instance Kvc_finIdx (m : ℕ) : ((Kvc n v m).subgroupOf (Kv n v)).FiniteIndex :=
  haveI := Subgroup.quotient_finite_of_isOpen ((Kvc n v m).subgroupOf (Kv n v))
    ((Kvc_open m).preimage continuous_subtype_val)
  Subgroup.finiteIndex_of_finite_quotient
instance PrincipalCongruenceSubgroupGL_finIdx (m : ℕ) : ((PrincipalCongruenceSubgroupGL v ι m).subgroupOf (IntegralGLSubgroup v ι)).FiniteIndex :=
  haveI := Subgroup.quotient_finite_of_isOpen ((PrincipalCongruenceSubgroupGL v ι m).subgroupOf (IntegralGLSubgroup v ι))
    ((principalCongruenceSubgroupGL_open m).preimage continuous_subtype_val)
  Subgroup.finiteIndex_of_finite_quotient
theorem Kvc_basis : (𝓝 (1 : Sp n (Fv F v))).HasBasis (fun _ : ℕ => True) fun m => Kvc n v m := by
  rw [nhds_subtype]; exact cong_basis.comap _
theorem principalCongruenceSubgroupGL_basis : (𝓝 (1 : GL ι (Fv F v))).HasBasis (fun _ : ℕ => True) fun m => PrincipalCongruenceSubgroupGL v ι m := by
  rw [gl_closedEmb.isInducing.nhds_eq_comap, nhds_prod_eq]
  exact (cong_basis.prod_same_index cong_basis fun {i j} _ _ => ⟨max i j, trivial,
    fun _ h => Cong.mono h (le_max_left _ _), fun _ h => Cong.mono h (le_max_right _ _)⟩).comap _
theorem exists_Kvc {U : Set (Sp n (Fv F v))} (hU : U ∈ 𝓝 1) : ∃ m, ∀ k ∈ Kvc n v m, k ∈ U :=
  let ⟨m, _, h⟩ := Kvc_basis.mem_iff.1 hU; ⟨m, h⟩
theorem exists_principalCongruenceSubgroupGL {U : Set (GL ι (Fv F v))} (hU : U ∈ 𝓝 1) : ∃ m, ∀ k ∈ PrincipalCongruenceSubgroupGL v ι m, k ∈ U :=
  let ⟨m, _, h⟩ := principalCongruenceSubgroupGL_basis.mem_iff.1 hU; ⟨m, h⟩
theorem cover_cosets {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) {K : Set G} (hK : IsCompact K) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ K) ∧ ∀ k ∈ K, ∃ t ∈ T, t⁻¹ * k ∈ J := by
  obtain ⟨T, h1, h2⟩ := hK.elim_nhds_subcover (fun t => {k | t⁻¹ * k ∈ J}) fun t _ =>
    (hJ.preimage (continuous_const_mul t⁻¹)).mem_nhds (by simp)
  exact ⟨T, h1, fun k hk => by simpa using h2 hk⟩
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
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem finiteAdelicMatrix_ext {κ μ : Type} {g h : Matrix κ μ (Af F S0)} (e : ∀ v, g.map (finiteAdeleEval v) = h.map (finiteAdeleEval v)) :
    g = h := Matrix.ext fun i j => finiteAdelesAway_ext fun v => congrFun (congrFun (e v) i) j
theorem finiteAdelicGL_eq_of_forall_map_eq {g h : GL ι (Af F S0)}
    (e : ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g = GeneralLinearGroup.map (finiteAdeleEval v) h) : g = h :=
  Units.ext (finiteAdelicMatrix_ext fun v => congrArg Units.val (e v))
theorem exists_finiteAdelicMatrix_map_eq {κ μ : Type} (x : (v : Pf F S0) → Matrix κ μ (Fv F v.1))
    (h : ∀ᶠ v in cofinite, IsIntegralMatrix₃ v.1 (x v)) : ∃ g : Matrix κ μ (Af F S0), ∀ v, g.map (finiteAdeleEval v) = x v :=
  ⟨fun i j => Af.mk' (fun v => x v i j) (h.mono fun _ hv => hv i j), fun _ => rfl⟩
theorem isCompact_integralAdelicMatrices {κ μ : Type} :
    IsCompact {g : Matrix κ μ (Af F S0) | ∀ v, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v))} := by
  have e : {g : Matrix κ μ (Af F S0) | ∀ v, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v))} =
      (Set.univ.pi fun _ : κ => Set.univ.pi fun _ : μ => (IntegralFiniteAdeles₃ F S0 : Set (Af F S0))) :=
    Set.ext fun g => ⟨fun h i _ j _ v => h v i j, fun h v i j => h i trivial j trivial v⟩
  rw [e]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₃
theorem isOpen_integralAdelicMatrices {κ μ : Type} [Finite κ] [Finite μ] :
    IsOpen {g : Matrix κ μ (Af F S0) | ∀ v, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v))} := by
  have e : {g : Matrix κ μ (Af F S0) | ∀ v, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v))} =
      ⋂ i, ⋂ j, (fun g => g i j) ⁻¹' (IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) := by
    ext g; simp only [Set.mem_iInter]; exact ⟨fun h i j v => h v i j, fun h v i j => h i j v⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_integralFiniteAdeles₃.preimage (continuous_id.matrix_elem i j)
theorem eventually_integralMatrix_of_isCompact {κ μ : Type} [Finite κ] [Finite μ] {K : Set (Matrix κ μ (Af F S0))}
    (hK : IsCompact K) : ∀ᶠ v in cofinite, ∀ g ∈ K, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v)) := by
  have (i : κ) (j : μ) : ∀ᶠ v in cofinite, ∀ g ∈ K, ‖finiteAdeleEval v (g i j)‖ ≤ 1 := by
    obtain ⟨T, hT⟩ := exists_subset_adelesIntegralOutside_of_isCompact (hK.image (continuous_id.matrix_elem i j))
    exact Filter.Eventually.mono (le_principal_iff.1 (cof_le T) : ∀ᶠ v in cofinite, v ∉ T)
      fun v hv g hg => hT ⟨g, hg, rfl⟩ v hv
  exact (eventually_all.2 fun i => eventually_all.2 (this i)).mono fun v h g hg i j => h i j g hg
theorem exists_finiteAdelicSp_map_eq (x : (v : Pf F S0) → Sp n (Fv F v.1)) (h : ∀ᶠ v in cofinite, x v ∈ Kv n v.1) :
    ∃ g : FiniteAdelicSymplecticGroup F S0 n, ∀ v, spMap (finiteAdeleEval v) g = x v := by
  obtain ⟨g, hg⟩ := exists_finiteAdelicMatrix_map_eq (fun v => (x v).val) (h.mono fun _ => mem_integralSp_iff.1)
  refine ⟨⟨g, ?_⟩, fun v => Subtype.ext (hg v)⟩
  rw [SymplecticGroup.mem_iff]
  refine finiteAdelicMatrix_ext fun v => ?_
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hg, map_J]
  exact (x v).2
theorem exists_finiteAdelicGL_map_eq (x : (v : Pf F S0) → GL ι (Fv F v.1)) (h : ∀ᶠ v in cofinite, x v ∈ IntegralGLSubgroup v.1 ι) :
    ∃ g : GL ι (Af F S0), ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g = x v := by
  obtain ⟨g, hg⟩ := exists_finiteAdelicMatrix_map_eq (fun v => (x v).val) (h.mono fun _ h => (mem_integralGLSubgroup.1 h).1)
  obtain ⟨g', hg'⟩ := exists_finiteAdelicMatrix_map_eq (fun v => ((x v)⁻¹).val) (h.mono fun _ h => (mem_integralGLSubgroup.1 h).2)
  refine ⟨⟨g, g', finiteAdelicMatrix_ext fun v => ?_, finiteAdelicMatrix_ext fun v => ?_⟩, fun v => Units.ext (hg v)⟩ <;>
    rw [Matrix.map_mul, hg, hg', Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [(x v).mul_inv, (x v).inv_mul]
theorem continuous_finiteAdelicSp_of_components {X : Type*} [TopologicalSpace X] {f : X → FiniteAdelicSymplecticGroup F S0 n} (T : Finset (Pf F S0))
    (hT : ∀ x, ∀ v ∉ T, spMap (finiteAdeleEval v) (f x) ∈ Kv n v.1)
    (h : ∀ v, Continuous fun x => spMap (finiteAdeleEval v) (f x)) : Continuous f :=
  continuous_symplectic_of_entries fun i j => continuous_finiteAdeles_of_components₂ T (fun x v hv => mem_integralSp_iff.1 (hT x v hv) i j)
    fun v => (continuous_symplectic_entry i j).comp (h v)
theorem continuous_finiteAdelicGL_of_components {X : Type*} [TopologicalSpace X] {f : X → GL ι (Af F S0)} (T : Finset (Pf F S0))
    (hT : ∀ x, ∀ v ∉ T, GeneralLinearGroup.map (finiteAdeleEval v) (f x) ∈ IntegralGLSubgroup v.1 ι)
    (h : ∀ v, Continuous fun x => GeneralLinearGroup.map (finiteAdeleEval v) (f x)) : Continuous f :=
  cont_gl (fun i j => continuous_finiteAdeles_of_components₂ T (fun x v hv => (mem_integralGLSubgroup.1 (hT x v hv)).1 i j)
    fun v => (gl_entry_cont i j).comp (h v))
    fun i j => continuous_finiteAdeles_of_components₂ T (fun x v hv => (mem_integralGLSubgroup.1 (hT x v hv)).2 i j)
      fun v => (gl_inv_entry_cont i j).comp (h v)
variable (S0 n) in
def KfG (m : Pf F S0 → ℕ) : Subgroup (FiniteAdelicSymplecticGroup F S0 n) where
  carrier := {g | ∀ v, spMap (finiteAdeleEval v) g ∈ Kvc n v.1 (m v)}
  mul_mem' ha hb v := by rw [spMap_mul]; exact mul_mem (ha v) (hb v)
  one_mem' v := by rw [spMap_one]; exact one_mem _
  inv_mem' ha v := by rw [spMap_inv]; exact inv_mem (ha v)
variable (S0 ι) in
def KfL (m : Pf F S0 → ℕ) : Subgroup (GL ι (Af F S0)) where
  carrier := {g | ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ PrincipalCongruenceSubgroupGL v.1 ι (m v)}
  mul_mem' ha hb v := by rw [map_mul]; exact mul_mem (ha v) (hb v)
  one_mem' v := by rw [map_one]; exact one_mem _
  inv_mem' ha v := by rw [map_inv]; exact inv_mem (ha v)
theorem mem_adelicCongruenceSp_iff {m} {g : FiniteAdelicSymplecticGroup F S0 n} :
    g ∈ KfG S0 n m ↔ ∀ v, spMap (finiteAdeleEval v) g ∈ Kvc n v.1 (m v) := Iff.rfl
theorem mem_adelicCongruenceGL_iff {m} {g : GL ι (Af F S0)} :
    g ∈ KfL S0 ι m ↔ ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ PrincipalCongruenceSubgroupGL v.1 ι (m v) := Iff.rfl
theorem mem_adelicCongruenceSp_zero_iff {g : FiniteAdelicSymplecticGroup F S0 n} : g ∈ KfG S0 n 0 ↔ ∀ v, spMap (finiteAdeleEval v) g ∈ Kv n v.1 := by
  simp [mem_adelicCongruenceSp_iff, Kvc_zero]
theorem mem_adelicCongruenceGL_zero_iff {g : GL ι (Af F S0)} :
    g ∈ KfL S0 ι 0 ↔ ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ IntegralGLSubgroup v.1 ι := by
  simp [mem_adelicCongruenceGL_iff, principalCongruenceSubgroupGL_zero]
theorem antitone_adelicCongruenceSp : Antitone (KfG (F := F) S0 n) := fun _ _ h _ hg v => Kvc_anti (h v) (hg v)
theorem antitone_adelicCongruenceGL : Antitone (KfL (F := F) S0 ι) := fun _ _ h _ hg v => principalCongruenceSubgroupGL_anti (h v) (hg v)
theorem isCompact_adelicCongruenceSp (m) : IsCompact (KfG S0 n m : Set (FiniteAdelicSymplecticGroup F S0 n)) := by
  refine ((isClosedEmbedding_symplectic_val (n := n)).isCompact_preimage (isCompact_integralAdelicMatrices (F := F) (S0 := S0))).of_isClosed_subset
    ?_ fun g hg v => (hg v).integralMatrix_of_congruent
  have e : (KfG S0 n m : Set _) = ⋂ v, spMap (finiteAdeleEval v) ⁻¹' (Kvc n v.1 (m v) : Set (Sp n (Fv F v.1))) := by
    ext g; simp only [Set.mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun v => (Kvc_compact _).isClosed.preimage (spMap_cont (continuous_finiteAdeleEval v))
theorem isCompact_adelicCongruenceGL (m) : IsCompact (KfL S0 ι m : Set (GL ι (Af F S0))) := by
  refine ((gl_closedEmb (ι := ι)).isCompact_preimage
    ((isCompact_integralAdelicMatrices (F := F) (S0 := S0)).prod isCompact_integralAdelicMatrices)).of_isClosed_subset
    ?_ fun g hg => ⟨fun v => (hg v).1.integralMatrix_of_congruent, fun v => (hg v).2.integralMatrix_of_congruent⟩
  have e : (KfL S0 ι m : Set _) =
      ⋂ v, GeneralLinearGroup.map (finiteAdeleEval v) ⁻¹' (PrincipalCongruenceSubgroupGL v.1 ι (m v) : Set (GL ι (Fv F v.1))) := by
    ext g; simp only [Set.mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun v => (principalCongruenceSubgroupGL_compact _).isClosed.preimage (glMap_cont (continuous_finiteAdeleEval v))
theorem isOpen_adelicCongruenceSp {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0) :
    IsOpen (KfG S0 n m : Set (FiniteAdelicSymplecticGroup F S0 n)) := by
  have e : (KfG S0 n m : Set _) = (KfG S0 n 0 : Set _) ∩
      ⋂ v ∈ {v | ¬ m v = 0}, spMap (finiteAdeleEval v) ⁻¹' (Kvc n v.1 (m v) : Set (Sp n (Fv F v.1))) := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h => ⟨antitone_adelicCongruenceSp (zero_le) h, fun v _ => h v⟩, fun h v => ?_⟩
    by_cases hv : m v = 0
    · rw [hv]; exact h.1 v
    · exact h.2 v hv
  rw [e]
  refine IsOpen.inter ?_ (Set.Finite.isOpen_biInter hm fun v _ =>
    (Kvc_open _).preimage (spMap_cont (continuous_finiteAdeleEval v)))
  convert (isOpen_integralAdelicMatrices (F := F) (S0 := S0)).preimage (isClosedEmbedding_symplectic_val (n := n)).continuous using 1
  ext g; exact mem_adelicCongruenceSp_zero_iff.trans (forall_congr' fun v => mem_integralSp_iff)
theorem isOpen_adelicCongruenceGL {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0) :
    IsOpen (KfL S0 ι m : Set (GL ι (Af F S0))) := by
  have e : (KfL S0 ι m : Set _) = (KfL S0 ι 0 : Set _) ∩
      ⋂ v ∈ {v | ¬ m v = 0}, GeneralLinearGroup.map (finiteAdeleEval v) ⁻¹' (PrincipalCongruenceSubgroupGL v.1 ι (m v) : Set (GL ι (Fv F v.1))) := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h => ⟨antitone_adelicCongruenceGL (zero_le) h, fun v _ => h v⟩, fun h v => ?_⟩
    by_cases hv : m v = 0
    · rw [hv]; exact h.1 v
    · exact h.2 v hv
  rw [e]
  refine IsOpen.inter ?_ (Set.Finite.isOpen_biInter hm fun v _ =>
    (principalCongruenceSubgroupGL_open _).preimage (glMap_cont (continuous_finiteAdeleEval v)))
  convert ((isOpen_integralAdelicMatrices (F := F) (S0 := S0)).prod isOpen_integralAdelicMatrices).preimage
    (gl_closedEmb (ι := ι)).continuous using 1
  ext g; exact mem_adelicCongruenceGL_zero_iff.trans ((forall_congr' fun v => mem_integralGLSubgroup).trans forall_and)
theorem exists_adelicCongruenceSp_subset_of_nhds_one {U : Set (FiniteAdelicSymplecticGroup F S0 n)} (hU : U ∈ 𝓝 1) :
    ∃ m : Pf F S0 → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ KfG S0 n m, k ∈ U := by
  obtain ⟨m, hm⟩ := exists_subset_nhds_of_isCompact
    (V := fun m : Pf F S0 →₀ ℕ => (KfG S0 n m : Set _))
    (directed_of_isDirected_le fun _ _ h => antitone_adelicCongruenceSp h) (fun m => isCompact_adelicCongruenceSp m) (U := U) <|
    mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain rfl : x = 1 := finiteAdelicSp_ext fun v => by
        rw [spMap_one]
        refine Specializes.eq ?_
        rw [specializes_iff_pure, Kvc_basis.ge_iff]
        intro k _
        simpa using Set.mem_iInter.1 hx (Finsupp.single v k) v
      exact hU
  exact ⟨m, m.hasFiniteSupport, hm⟩
theorem exists_adelicCongruenceGL_subset_of_nhds_one {U : Set (GL ι (Af F S0))} (hU : U ∈ 𝓝 1) :
    ∃ m : Pf F S0 → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ KfL S0 ι m, k ∈ U := by
  obtain ⟨m, hm⟩ := exists_subset_nhds_of_isCompact
    (V := fun m : Pf F S0 →₀ ℕ => (KfL S0 ι m : Set _))
    (directed_of_isDirected_le fun _ _ h => antitone_adelicCongruenceGL h) (fun m => isCompact_adelicCongruenceGL m) (U := U) <|
    mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain rfl : x = 1 := finiteAdelicGL_eq_of_forall_map_eq fun v => by
        rw [map_one]
        refine Specializes.eq ?_
        rw [specializes_iff_pure, principalCongruenceSubgroupGL_basis.ge_iff]
        intro k _
        simpa using Set.mem_iInter.1 hx (Finsupp.single v k) v
      exact hU
  exact ⟨m, m.hasFiniteSupport, hm⟩
theorem eventually_integralSp_of_isCompact {K : Set (FiniteAdelicSymplecticGroup F S0 n)} (hK : IsCompact K) :
    ∀ᶠ v in cofinite, ∀ g ∈ K, spMap (finiteAdeleEval v) g ∈ Kv n v.1 :=
  (eventually_integralMatrix_of_isCompact (hK.image continuous_subtype_val)).mono fun _ h g hg => mem_integralSp_iff.2 (h _ ⟨g, hg, rfl⟩)
theorem eventually_integralGL_of_isCompact {K : Set (GL ι (Af F S0))} (hK : IsCompact K) :
    ∀ᶠ v in cofinite, ∀ g ∈ K, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ IntegralGLSubgroup v.1 ι :=
  ((eventually_integralMatrix_of_isCompact (hK.image Units.continuous_val)).and
    (eventually_integralMatrix_of_isCompact (hK.image Units.continuous_coe_inv))).mono fun _ h g hg =>
    mem_integralGLSubgroup.2 ⟨h.1 _ ⟨g, hg, rfl⟩, h.2 _ ⟨g, hg, rfl⟩⟩
theorem ev_ne (v : Pf F S0) : ∀ᶠ v' in cofinite, v' ≠ v := (Set.finite_singleton v).compl_mem_cofinite
open Classical in
theorem exists_finiteAdelicSp_eq_mulSingle (v : Pf F S0) (g : Sp n (Fv F v.1)) : ∃ h : FiniteAdelicSymplecticGroup F S0 n, ∀ v',
    spMap (finiteAdeleEval v') h = Pi.mulSingle (M := fun v : Pf F S0 => Sp n (Fv F v.1)) v g v' :=
  exists_finiteAdelicSp_map_eq _ ((ev_ne v).mono fun v' h => by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
def finitePlaceEmbeddingSp (v : Pf F S0) : Sp n (Fv F v.1) →* FiniteAdelicSymplecticGroup F S0 n where
  toFun g := (exists_finiteAdelicSp_eq_mulSingle v g).choose
  map_one' := finiteAdelicSp_ext fun v' => by rw [(exists_finiteAdelicSp_eq_mulSingle v 1).choose_spec]; simp
  map_mul' g h := finiteAdelicSp_ext fun v' => by
    classical
    rw [spMap_mul, (exists_finiteAdelicSp_eq_mulSingle v _).choose_spec, (exists_finiteAdelicSp_eq_mulSingle v _).choose_spec,
      (exists_finiteAdelicSp_eq_mulSingle v _).choose_spec, Pi.mulSingle_mul, Pi.mul_apply]
theorem eval_finitePlaceEmbeddingSp_self (v : Pf F S0) (g : Sp n (Fv F v.1)) : spMap (finiteAdeleEval v) (finitePlaceEmbeddingSp v g) = g :=
  ((exists_finiteAdelicSp_eq_mulSingle v g).choose_spec v).trans (by simp)
theorem eval_finitePlaceEmbeddingSp_of_ne {v v' : Pf F S0} (h : v' ≠ v) (g : Sp n (Fv F v.1)) :
    spMap (finiteAdeleEval v') (finitePlaceEmbeddingSp v g) = 1 :=
  ((exists_finiteAdelicSp_eq_mulSingle v g).choose_spec v').trans (by simp [h])
theorem continuous_finitePlaceEmbeddingSp (v : Pf F S0) : Continuous (finitePlaceEmbeddingSp (n := n) v) :=
  continuous_finiteAdelicSp_of_components {v} (fun x v' h => by rw [eval_finitePlaceEmbeddingSp_of_ne (by simpa using h)]; exact one_mem _) fun v' => by
    by_cases h : v' = v
    · subst h; simp only [eval_finitePlaceEmbeddingSp_self]; exact continuous_id
    · simp only [eval_finitePlaceEmbeddingSp_of_ne h]; exact continuous_const
variable [LinearOrder ι]
theorem finitePlaceEmbeddingGL_spec (v : Pf F S0) (g : GL ι (Fv F v.1)) : EmbAt v g (localToFiniteAdelicGL₂ v g) := by
  classical
  refine Classical.epsilon_spec ?_
  obtain ⟨h, hh⟩ := exists_finiteAdelicGL_map_eq (Pi.mulSingle (M := fun v : Pf F S0 => GL ι (Fv F v.1)) v g)
    ((ev_ne v).mono fun v' h => by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  exact ⟨h, by simp [hh], fun v' h' => by rw [hh, Pi.mulSingle_eq_of_ne h']⟩
theorem EmbAt.eq {v : Pf F S0} {g : GL ι (Fv F v.1)} {h} (e : EmbAt v g h) : h = localToFiniteAdelicGL₂ v g :=
  e.unique (finitePlaceEmbeddingGL_spec v g)
theorem finitePlaceEmbeddingGL_one (v : Pf F S0) : localToFiniteAdelicGL₂ v (1 : GL ι (Fv F v.1)) = 1 :=
  (EmbAt.eq ⟨map_one _, fun _ _ => map_one _⟩).symm
theorem finitePlaceEmbeddingGL_mul (v : Pf F S0) (g h : GL ι (Fv F v.1)) : localToFiniteAdelicGL₂ v (g * h) = localToFiniteAdelicGL₂ v g * localToFiniteAdelicGL₂ v h :=
  ((finitePlaceEmbeddingGL_spec v g).mul (finitePlaceEmbeddingGL_spec v h)).eq.symm
def embL (v : Pf F S0) : GL ι (Fv F v.1) →* GL ι (Af F S0) := ⟨⟨localToFiniteAdelicGL₂ v, finitePlaceEmbeddingGL_one v⟩, finitePlaceEmbeddingGL_mul v⟩
theorem continuous_finitePlaceEmbeddingGL (v : Pf F S0) : Continuous (localToFiniteAdelicGL₂ (ι := ι) v) :=
  continuous_finiteAdelicGL_of_components {v} (fun x v' h => by rw [(finitePlaceEmbeddingGL_spec v x).2 v' (by simpa using h)]; exact one_mem _) fun v' => by
    by_cases h : v' = v
    · subst h; simp only [(finitePlaceEmbeddingGL_spec _ _).1]; exact continuous_id
    · simp only [(finitePlaceEmbeddingGL_spec _ _).2 v' h]; exact continuous_const
theorem commute_finitePlaceEmbeddingGL {v v' : Pf F S0} (h : v ≠ v') (g : GL ι (Fv F v.1)) (g' : GL ι (Fv F v'.1)) :
    Commute (localToFiniteAdelicGL₂ v g) (localToFiniteAdelicGL₂ v' g') := finiteAdelicGL_ext fun u => by
  rw [map_mul, map_mul]
  by_cases hu : u = v
  · rw [(finitePlaceEmbeddingGL_spec v' g').2 u (hu ▸ h)]; simp
  · rw [(finitePlaceEmbeddingGL_spec v g).2 u hu]; simp
instance countable_symplectic : Countable (Sp n F) :=
  haveI : Countable (Mat n F) := inferInstanceAs (Countable (_ → _ → F))
  Subtype.countable
instance countGL : Countable (GL ι F) :=
  haveI : Countable (Matrix ι ι F) := inferInstanceAs (Countable (_ → _ → F))
  Units.val_injective.countable
instance countΓG : Countable (ΓG (F := F) S0 n) := by
  rw [ΓG_eq]; exact (Set.countable_range _).to_subtype
instance countΓL : Countable (ΓL F S0 ι) := by
  rw [ΓL_eq]; exact (Set.countable_range _).to_subtype
instance countSubOf {G : Type} [Group G] (Γ U : Subgroup G) [Countable Γ] :
    Countable (Γ.subgroupOf U) :=
  Function.Injective.countable (f := fun x => (⟨x.1.1, x.2⟩ : Γ))
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
theorem ΓG_finite {K : Set (GA F S0 n)} (hK : IsCompact K) :
    {γ : Sp n F | (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ) ∈ K}.Finite := by
  have h (i j) := F_discrete (hK.image (f := fun g : GA F S0 n =>
      ((((fun w => (g.1.1 w).val i j), fun v => (g.1.2 v).val i j), g.2.val i j) : RR F S0 × Af F S0))
    (((continuous_pi fun w => (continuous_symplectic_entry i j).comp (by fun_prop)).prodMk
      (continuous_pi fun w => (continuous_symplectic_entry i j).comp (by fun_prop))).prodMk
      ((continuous_symplectic_entry i j).comp continuous_snd)))
  refine Set.Finite.of_finite_image (f := Subtype.val) ((Set.Finite.pi' fun i => Set.Finite.pi' (h i)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨γ, hγ, rfl⟩ i j
  exact ⟨_, hγ, rfl⟩
theorem ΓL_finite {K : Set (AdelicGL F S0 ι)} (hK : IsCompact K) : {γ : GL ι F | rationalToAdelicGL₃ γ ∈ K}.Finite := by
  have h (i j) := F_discrete (hK.image (f := fun g : AdelicGL F S0 ι =>
      ((g.1.val i j, g.2.val i j) : RR F S0 × Af F S0))
    (((gl_entry_cont i j).comp continuous_fst).prodMk ((gl_entry_cont i j).comp continuous_snd)))
  refine Set.Finite.of_finite_image (f := Units.val) ((Set.Finite.pi' fun i => Set.Finite.pi' (h i)).subset ?_)
    Units.val_injective.injOn
  rintro _ ⟨γ, hγ, rfl⟩ i j
  exact ⟨_, hγ, rfl⟩
theorem ΓG_inter {K : Set (GA F S0 n)} (hK : IsCompact K) : (K ∩ ΓG S0 n).Finite := by
  refine ((ΓG_finite hK).image (ιGH S0)).subset fun x hx => ?_
  obtain ⟨γ, rfl⟩ : x ∈ (ιGH S0).range := ΓG_eq (F := F) (S0 := S0) (n := n) ▸ hx.2
  exact ⟨γ, hx.1, rfl⟩
theorem ΓL_inter {K : Set (AdelicGL F S0 ι)} (hK : IsCompact K) : (K ∩ ΓL F S0 ι).Finite := by
  refine ((ΓL_finite hK).image rationalToAdelicGL₃).subset fun x hx => ?_
  obtain ⟨γ, rfl⟩ := mem_ΓL.1 hx.2
  exact ⟨γ, hx.1, rfl⟩
theorem disc_of_inter {X : Type} [TopologicalSpace X] [T1Space X] [WeaklyLocallyCompactSpace X]
    {S : Set X} (h : ∀ K, IsCompact K → (K ∩ S).Finite) : DiscreteTopology S :=
  continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.2 fun K hK =>
      ((h K hK).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨hx, x.2⟩)
instance discΓG : DiscreteTopology (ΓG (F := F) S0 n) := disc_of_inter fun _ => ΓG_inter
instance discΓL : DiscreteTopology (ΓL F S0 ι) := disc_of_inter fun _ => ΓL_inter
theorem ΓG_closed : IsClosed (ΓG S0 n : Set (GA F S0 n)) := Subgroup.isClosed_of_discrete
theorem ΓL_closed : IsClosed (ΓL F S0 ι : Set (AdelicGL F S0 ι)) := Subgroup.isClosed_of_discrete
end SymplecticTransfer
end
end
