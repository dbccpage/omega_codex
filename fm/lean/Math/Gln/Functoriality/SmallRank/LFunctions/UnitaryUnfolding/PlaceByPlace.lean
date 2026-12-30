import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ParabolicDoubleCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
open UnitaryWhittaker.Pl (localMatrixEmbedding localMatrixEmbedding_map_complexEval jMv_self jMv_ne localMatrixEmbeddingHom mat_ext map_one' adele_ext_components₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
theorem emb_inj : Function.Injective (emb : EvenUnitaryGroup n A → GG n A) := fun g h e => Subtype.ext (Units.ext (by
  have e1 : fromBlocks (UnitaryLift.mat g) 0 0 1 = fromBlocks (UnitaryLift.mat h) 0 0 1 := congrArg (fun x : GG n A => UnitaryLift.mat x) e
  exact (fromBlocks_inj.1 e1).1))
theorem map_emb (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (h : EvenUnitaryGroup n A) :
    oddUnitaryMap f hf (emb h) = emb (mapH f hf h) := Subtype.ext (Units.ext (by
  show (fromBlocks (UnitaryLift.mat h) 0 0 1).map f = fromBlocks ((UnitaryLift.mat h).map f) 0 0 1
  rw [fromBlocks_map]; simp))
end gen
theorem pV_emb_eq_emb_evenFinitePlaceProjection (v : V E) (h : AdelicUnitaryNN E n) : pV v (emb h) = emb (evenFinitePlaceProjection v h) := map_emb _ _ h
def jH (v : V E) : LocalEvenUnitary n v →* AdelicUnitaryNN E n :=
  ((Units.map (localMatrixEmbeddingHom v)).comp (UG _).subtype).codRestrict _ fun g => by
    show localMatrixEmbedding v (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (localMatrixEmbedding v (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v' => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), localMatrixEmbedding_map_complexEval]; simp [evenFormMatrix_map]
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v'), evenFormMatrix_map]
      by_cases h : v' = v
      · subst h; rw [jMv_self]; exact g.2
      · rw [jMv_ne h]; simp
theorem evenFinitePlaceProjection_jH (v : V E) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v (jH v g) = g := Subtype.ext (Units.ext (jMv_self v (UnitaryLift.mat g)))
theorem evenFinitePlaceProjection_jH_of_ne {v v' : V E} (h : v' ≠ v) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v' (jH v g) = 1 :=
  Subtype.ext (Units.ext (jMv_ne h (UnitaryLift.mat g)))
def mI (M : Matrix ι ι (AdeleRingProduct E)) : Matrix ι ι (AdeleRingProduct E) := of fun a b => ((M a b).1, (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b)
def mF (M : Matrix ι ι (AdeleRingProduct E)) : Matrix ι ι (AdeleRingProduct E) := of fun a b => ((1 : Matrix ι ι (ArchimedeanCompletionProduct E)) a b, (M a b).2)
theorem mI_map_eC (M : Matrix ι ι (AdeleRingProduct E)) (w) : (mI M).map (eC w) = M.map (eC w) := by ext a b; simp [mI, eC]
theorem map_prA_finitePart (M : Matrix ι ι (AdeleRingProduct E)) (v : V E) : (mF M).map (prA v) = M.map (prA v) := by
  ext a b; simp [mF, prA]
theorem map_prA_infinitePart_eq_one (M : Matrix ι ι (AdeleRingProduct E)) (v : V E) : (mI M).map (prA v) = 1 := by
  ext a b : 2
  funext w
  show AutomorphicRepresentationsGL.ev w.1 ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) = (1 : Matrix ι ι (SemilocalCompletion v)) a b w
  by_cases e : a = b <;> simp [e, one_apply] <;> rfl
theorem map_eC_finitePart_eq_one (M : Matrix ι ι (AdeleRingProduct E)) (w) : (mF M).map (eC w) = 1 := by
  ext a b; by_cases e : a = b <;> simp [mF, e, eC, one_apply]
def matrixInfinitePartHom : Matrix ι ι (AdeleRingProduct E) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := mI
  map_one' := mat_ext (fun w => by rw [mI_map_eC]) fun v => by rw [map_prA_infinitePart_eq_one, map_one']
  map_mul' M N := mat_ext (fun w => by simp only [Matrix.map_mul, mI_map_eC]) fun v => by
    simp only [Matrix.map_mul, map_prA_infinitePart_eq_one, one_mul]
def matrixFinitePartHom : Matrix ι ι (AdeleRingProduct E) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := mF
  map_one' := mat_ext (fun w => by rw [map_eC_finitePart_eq_one, map_one']) fun v => by rw [map_prA_finitePart]
  map_mul' M N := mat_ext (fun w => by simp only [Matrix.map_mul, map_eC_finitePart_eq_one, one_mul]) fun v => by
    simp only [Matrix.map_mul, map_prA_finitePart]
def hI : AdelicUnitaryNN E n →* AdelicUnitaryNN E n := ((Units.map (matrixInfinitePartHom (E := E) (ι := EvenUnitaryIndex n))).comp (UG _).subtype).codRestrict _ fun g => by
  have h : UnitaryLift.mat g * EvenFormMatrix n (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = EvenFormMatrix n (AdeleRingProduct E) := g.2
  show mI (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (mI (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
  refine mat_ext (fun w => ?_) fun v => ?_
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), mI_map_eC, ← conjTranspose_map _ (eC_map_star w),
      ← Matrix.map_mul, ← Matrix.map_mul, h]
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), map_prA_infinitePart_eq_one]; simp
def hF : AdelicUnitaryNN E n →* AdelicUnitaryNN E n := ((Units.map (matrixFinitePartHom (E := E) (ι := EvenUnitaryIndex n))).comp (UG _).subtype).codRestrict _ fun g => by
  have h : UnitaryLift.mat g * EvenFormMatrix n (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = EvenFormMatrix n (AdeleRingProduct E) := g.2
  show mF (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (mF (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
  refine mat_ext (fun w => ?_) fun v => ?_
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), map_eC_finitePart_eq_one]; simp
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), map_prA_finitePart, ← conjTranspose_map _ (adeleProjection_star v),
      ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem mat_hI (g : AdelicUnitaryNN E n) : UnitaryLift.mat (hI g) = mI (UnitaryLift.mat g) := rfl
theorem mat_hF (g : AdelicUnitaryNN E n) : UnitaryLift.mat (hF g) = mF (UnitaryLift.mat g) := rfl
def pCH (w : AutomorphicRepresentationsGL.CP E) : AdelicUnitaryNN E n →* EvenUnitaryGroup n ℂ := mapH (eC w) (eC_map_star w)
theorem pC_emb_eq_emb_pCH (w : AutomorphicRepresentationsGL.CP E) (h : AdelicUnitaryNN E n) : archimedeanProjection w (emb h) = emb (pCH w h) := map_emb _ _ h
theorem adelicUnitaryNN_ext₂ {g g' : AdelicUnitaryNN E n} (h1 : ∀ w, pCH w g = pCH w g') (h2 : ∀ v, evenFinitePlaceProjection v g = evenFinitePlaceProjection v g') : g = g' :=
  Subtype.ext (Units.ext (mat_ext (fun w => congrArg (fun x => UnitaryLift.mat x) (h1 w))
    fun v => congrArg (fun x => UnitaryLift.mat x) (h2 v)))
theorem evenFinitePlaceProjection_hI (v : V E) (g : AdelicUnitaryNN E n) : evenFinitePlaceProjection v (hI g) = 1 := Subtype.ext (Units.ext (map_prA_infinitePart_eq_one _ v))
theorem evenFinitePlaceProjection_hF (v : V E) (g : AdelicUnitaryNN E n) : evenFinitePlaceProjection v (hF g) = evenFinitePlaceProjection v g := Subtype.ext (Units.ext (map_prA_finitePart _ v))
theorem pCH_hI_eq (w) (g : AdelicUnitaryNN E n) : pCH w (hI g) = pCH w g := Subtype.ext (Units.ext (mI_map_eC _ w))
theorem pCH_hF_eq_one (w) (g : AdelicUnitaryNN E n) : pCH w (hF g) = 1 := Subtype.ext (Units.ext (map_eC_finitePart_eq_one _ w))
theorem hI_hF (g : AdelicUnitaryNN E n) : hI g * hF g = g := adelicUnitaryNN_ext₂ (fun w => by rw [map_mul, pCH_hI_eq, pCH_hF_eq_one, mul_one])
  fun v => by rw [map_mul, evenFinitePlaceProjection_hI, evenFinitePlaceProjection_hF, one_mul]
theorem mem_archimedeanPartUnitaryNN₂ {y : AdelicUnitaryNN E n} : y ∈ ArchimedeanPartUnitaryNN E n ↔ ∀ v, evenFinitePlaceProjection v y = 1 := by
  simp only [ArchimedeanPartUnitaryNN, Subgroup.mem_comap, UnitaryWhittaker.Pl.mem_archimedeanSubgroup_iff₂, pV_emb_eq_emb_evenFinitePlaceProjection]
  exact forall_congr' fun v => ⟨fun h => emb_inj (by rw [h, map_one]), fun h => by rw [h, map_one]⟩
theorem mem_finitePartUnitaryNN₂ {x : AdelicUnitaryNN E n} : x ∈ FinitePartUnitaryNN E n ↔ ∀ w, pCH w x = 1 := by
  simp only [FinitePartUnitaryNN, Subgroup.mem_comap, UnitaryWhittaker.Pl.mem_finiteAdelicSubgroup, pC_emb_eq_emb_pCH]
  exact forall_congr' fun v => ⟨fun h => emb_inj (h.trans (map_one emb).symm), fun h => (congrArg emb h).trans (map_one _)⟩
theorem hI_mem (g : AdelicUnitaryNN E n) : hI g ∈ ArchimedeanPartUnitaryNN E n := mem_archimedeanPartUnitaryNN₂.2 fun v => evenFinitePlaceProjection_hI v g
theorem hF_mem (g : AdelicUnitaryNN E n) : hF g ∈ FinitePartUnitaryNN E n := mem_finitePartUnitaryNN₂.2 fun w => pCH_hF_eq_one w g
theorem hI_inf {y : AdelicUnitaryNN E n} (h : y ∈ ArchimedeanPartUnitaryNN E n) : hI y = y := adelicUnitaryNN_ext₂ (fun w => pCH_hI_eq w y)
  fun v => by rw [evenFinitePlaceProjection_hI, mem_archimedeanPartUnitaryNN₂.1 h]
theorem hI_fin {x : AdelicUnitaryNN E n} (h : x ∈ FinitePartUnitaryNN E n) : hI x = 1 := adelicUnitaryNN_ext₂ (fun w => by
  rw [pCH_hI_eq, mem_finitePartUnitaryNN₂.1 h, map_one]) fun v => by rw [evenFinitePlaceProjection_hI, map_one]
theorem jH_mem_Hfin (v : V E) (g : LocalEvenUnitary n v) : jH v g ∈ FinitePartUnitaryNN E n := mem_finitePartUnitaryNN₂.2 fun w => Subtype.ext (Units.ext (localMatrixEmbedding_map_complexEval v _ w))
theorem exists_T (T : Finset (V E)) (x : ∀ v, LocalEvenUnitary n v) : ∃ g ∈ FinitePartUnitaryNN E n, (∀ v ∈ T, evenFinitePlaceProjection v g = x v) ∧ ∀ v ∉ T, evenFinitePlaceProjection v g = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, fun _ _ => map_one _⟩
  | insert u T hu ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    refine ⟨g * jH u (x u), mul_mem h1 (jH_mem_Hfin _ _), fun v hv => ?_, fun v hv => ?_⟩
    · rw [map_mul]
      rcases Finset.mem_insert.1 hv with rfl | h
      · rw [h3 _ hu, evenFinitePlaceProjection_jH, one_mul]
      · rw [h2 v h, evenFinitePlaceProjection_jH_of_ne (fun e => hu (by rw [← e]; exact h)), mul_one]
    · have : v ≠ u := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      rw [map_mul, h3 v fun h => hv (Finset.mem_insert_of_mem h), evenFinitePlaceProjection_jH_of_ne this, one_mul]
theorem ae_K (x : AdelicUnitaryNN E n) : ∀ᶠ v : V E in cofinite, evenFinitePlaceProjection v x ∈ EvenUnitaryIntegralPoints n v := by
  classical
  obtain ⟨T, hT⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (UnitaryWhittaker.AdelicUnitaryHeight.fM (UnitaryLift.mat x))
  obtain ⟨T', hT'⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (UnitaryWhittaker.AdelicUnitaryHeight.fM (UnitaryLift.mat x⁻¹))
  have : ∀ᶠ v : V E in cofinite, v ∉ (T ∪ T').image orb := Finset.eventually_cofinite_notMem _
  refine this.mono fun v hv => ?_
  have nT : ∀ w : Ov v, w.1 ∉ T ∧ w.1 ∉ T' := fun w => by
    have e : orb w.1 = v := orb_val w
    exact ⟨fun h => hv (Finset.mem_image.2 ⟨_, Finset.mem_union_left _ h, e⟩),
      fun h => hv (Finset.mem_image.2 ⟨_, Finset.mem_union_right _ h, e⟩)⟩
  refine Subgroup.mem_subgroupOf.2 (mem_KA'.2 ⟨fun i j => semilocalCompletion_norm_le_iff.2 fun w => hT i j w.1 (nT w).1,
    fun i j => semilocalCompletion_norm_le_iff.2 fun w => ?_⟩)
  exact hT' i j w.1 (nT w).2
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA qV)
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
  {f g : AdelicUnitaryNN E n → ℂ} {ψ : UnramifiedTraceCharacter E}
theorem adL_eq_one_of_mem_G1 (a : AutomorphicRepresentationsGL.G1 E (Fin n)) : adL a.1 = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2
theorem adL_ratG_eq_one (γ : GL (Fin n) E) : adL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.rat_mem γ)
theorem stA_ratG (γ : GL (Fin n) E) : stA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (stU γ) := by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  rw [stA, jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  refine Units.ext (Matrix.ext fun i j => ?_)
  show star (((GeneralLinearGroup.map (φK E) γ)⁻¹).val j.rev i.rev) = φK E (star ((γ⁻¹).val j.rev i.rev))
  rw [φK_star, ← map_inv]; rfl
theorem stA_one : stA (1 : LA E n) = 1 := by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  rw [stA, jG_tG_eq_self, map_one]
  refine Units.ext (Matrix.ext fun i j => ?_)
  show star (((1 : GL (Fin n) (AdeleRingProduct E))⁻¹).val j.rev i.rev) = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) i j
  by_cases e : i = j <;> simp [one_apply, e, Fin.rev_inj, eq_comm]
theorem siegelHeight_levi_mul (hs : SiegelHeightProperties E n) (a : LA E n) (z : AdelicUnitaryNN E n) : hH (mA a * z) = adL a * hH z := by
  simpa using hs.2.2.2.1 a 1 (one_mem _) z
theorem sec_rat (hf : Sec π du f) (γ : GL (Fin n) E) (y : AdelicUnitaryNN E n) : f (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) * y) = f y := by
  obtain ⟨φ, hφ, h⟩ := hf.2.2.2 y
  have h1 := h 1
  have h2 := h (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)
  have e : mA (1 : LA E n) = 1 := map_one _
  rw [e, one_mul] at h1
  rw [h1, h2, adL_ratG_eq_one, UnitaryHeckeSmoothing.absDet_one₂]
  congr 1
  cases du
  · simpa using π.rat hφ γ 1
  · have e1 : stA (1 : LA E n) = 1 := stA_one
    simp only [if_true, stA_ratG, e1]
    simpa using π.rat hφ (stU γ) 1
theorem sec_zero : Sec π du 0 := by
  refine ⟨continuous_const, ?_, fun _ _ _ => rfl, fun x => ⟨0, zero_mem _, fun a => by simp⟩⟩
  refine .span_of_finite _ ((Set.finite_singleton 0).subset ?_)
  rintro _ ⟨k, -, rfl⟩; rfl
theorem finU_add {H : Type} [Group H] {S : Set H} {a b : H → ℂ} (ha : AutomorphicRepresentationsGL.IsRightTranslationFinite S a) (hb : AutomorphicRepresentationsGL.IsRightTranslationFinite S b) :
    AutomorphicRepresentationsGL.IsRightTranslationFinite S (a + b) := by
  have := ha; have := hb
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k a) '' S) ⊔
    Submodule.span ℂ ((fun k => SymplecticTransfer.rt k b) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
theorem finU_smul {H : Type} [Group H] {S : Set H} {a : H → ℂ} (c : ℂ) (ha : AutomorphicRepresentationsGL.IsRightTranslationFinite S a) : AutomorphicRepresentationsGL.IsRightTranslationFinite S (c • a) := by
  have := ha
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k a) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem sec_add (hf : Sec π du f) (hg : Sec π du g) : Sec π du (f + g) := by
  refine ⟨hf.1.add hg.1, finU_add hf.2.1 hg.2.1, fun u hu x => ?_, fun x => ?_⟩
  · simp only [Pi.add_apply, hf.2.2.1 u hu x, hg.2.2.1 u hu x]
  · obtain ⟨φ, h1, h2⟩ := hf.2.2.2 x
    obtain ⟨φ', h3, h4⟩ := hg.2.2.2 x
    exact ⟨φ + φ', add_mem h1 h3, fun a => by simp only [Pi.add_apply, h2, h4]; ring⟩
theorem sec_smul (c : ℂ) (hf : Sec π du f) : Sec π du (c • f) := by
  refine ⟨hf.1.const_smul c, finU_smul c hf.2.1, fun u hu x => ?_, fun x => ?_⟩
  · simp only [Pi.smul_apply, hf.2.2.1 u hu x]
  · obtain ⟨φ, h1, h2⟩ := hf.2.2.2 x
    exact ⟨c • φ, Submodule.smul_mem _ c h1, fun a => by simp only [Pi.smul_apply, h2, smul_eq_mul]; ring⟩
theorem sec_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) {F : ι → AdelicUnitaryNN E n → ℂ} (h : ∀ j, Sec π du (F j)) :
    Sec π du (∑ j ∈ s, c j • F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sec_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact sec_add (sec_smul _ (h a)) ih
theorem sec_rightTranslate_of_mem_maximalCompact (hf : Sec π du f) {κ : AdelicUnitaryNN E n} (hκ : κ ∈ AdelicMaximalCompactH E n) : Sec π du (SymplecticTransfer.rt κ f) := by
  have := hf.2.1
  refine ⟨hf.1.comp (continuous_mul_const κ), ?_, fun u hu x => ?_, fun x => ?_⟩
  · unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at *
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))))
      (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨k * κ, mul_mem hk hκ, funext fun y => ?_⟩
    simp only [SymplecticTransfer.rt, mul_assoc]
  · simp only [SymplecticTransfer.rt, mul_assoc, hf.2.2.1 u hu]
  · obtain ⟨φ, h1, h2⟩ := hf.2.2.2 (x * κ)
    exact ⟨φ, h1, fun a => by simp only [SymplecticTransfer.rt, mul_assoc] at h2 ⊢; exact h2 a⟩
theorem sectionWhittakerValue_eq_integral (ψ : UnramifiedTraceCharacter E) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) :
    SectionWhittakerValue₂ ψ f x = ∫ u in ColumnRadicalFundamentalDomain n E 1, f (mA u.1.1 * x) * conj (ψ.χ (sA u.1)) ∂νV n E 1 := by
  simp only [SectionWhittakerValue₂, RankinSelbergTheory.PartialWhittakerCoefficient, mul_one]
theorem sectionWhittakerValue_rightTranslate (κ x : AdelicUnitaryNN E n) : SectionWhittakerValue₂ ψ (SymplecticTransfer.rt κ f) x = SectionWhittakerValue₂ ψ f (x * κ) := by
  simp only [sectionWhittakerValue_eq_integral, SymplecticTransfer.rt, mul_assoc]
theorem continuous_whittaker_integrand₂ (hf : Continuous f) (x : AdelicUnitaryNN E n) :
    Continuous fun u : AdelicColumnRadical n E 1 => f (mA u.1.1 * x) * conj (ψ.χ (sA u.1)) :=
  (hf.comp ((continuous_adelicSiegelLevi₂.comp (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)).mul
    (Complex.continuous_conj.comp (ψ.ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
theorem integrableOn_whittaker_integrand₃ (hf : Continuous f) (x : AdelicUnitaryNN E n) :
    IntegrableOn (fun u : AdelicColumnRadical n E 1 => f (mA u.1.1 * x) * conj (ψ.χ (sA u.1))) (ColumnRadicalFundamentalDomain n E 1) (νV n E 1) :=
  (qV 1).integrableOn (continuous_whittaker_integrand₂ hf x)
theorem sectionWhittakerValue_fl (hs : SiegelHeightProperties E n) (s : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) :
    SectionWhittakerValue₂ ψ (fl s f) x = (hH x : ℂ) ^ s * SectionWhittakerValue₂ ψ f x := by
  simp only [sectionWhittakerValue_eq_integral, ← integral_const_mul]
  congr 1; ext u
  rw [fl, siegelHeight_levi_mul hs, adL_eq_one_of_mem_G1, one_mul]; ring
theorem whittaker_sum_smul {ι : Type} (t : Finset ι) (c : ι → ℂ) {F : ι → AdelicUnitaryNN E n → ℂ} (h : ∀ j, Continuous (F j)) (x : AdelicUnitaryNN E n) :
    SectionWhittakerValue₂ ψ (∑ j ∈ t, c j • F j) x = ∑ j ∈ t, c j * SectionWhittakerValue₂ ψ (F j) x := by
  simp only [sectionWhittakerValue_eq_integral, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (integrableOn_whittaker_integrand₃ (h j) x).const_mul _]
  congr 1; ext u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
def SecBd (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) : Prop := ∀ du f, Sec π du f → ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.SiegelBruhatDecomposition (iH mem_ΓH rationalEmbedding_mem_siegelParabolic_iff siegelParabolicOverRing_levi_decomposition mem_PΓ iH_w0 w0_triv SiegelParabolicOverRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H} [LocallyCompactSpace U] [Countable Γ]
  {ν : Measure U} {F : Set U}
theorem lint_eq (q : IsQ Γ U ν F) {h : U → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ u, h u ∂ν = ∫⁻ e in F, ∑' δ : Γ.subgroupOf U, h (δ • e) ∂ν := by
  have := q.1
  rw [q.2.1.lintegral_eq_tsum'']
  exact (lintegral_tsum fun δ => (hm.comp (measurable_const_smul δ)).aemeasurable).symm
end abs
theorem iH_mH_eq_mA_ratG (a : GL (Fin n) E) : iH (UnitaryLift.mH a) = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a) := by
  refine Subtype.ext (Units.ext ?_)
  show (fromBlocks a.val 0 0 (a⁻¹).valᴴ).map (φK E) = fromBlocks (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a)).val 0 0 ((jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a))⁻¹).valᴴ
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, fromBlocks_map, ← map_inv]
  simp only [Matrix.map_zero _ (map_zero _)]
  congr 1
  exact conjTranspose_map (φK E) φK_star
theorem iH_rad {u : EvenUnitaryGroup n E} (h : u ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n)) : iH u ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  have h' : Rad (maximalParabolicWeight n n) (UnitaryLift.mat u) := UnitaryWhittaker.SiegelBruhatDecomposition.mem_unipotentRadical_iff_rad.1 h
  refine UnitaryWhittaker.SiegelBruhatDecomposition.mem_unipotentRadical_iff_rad.2 fun a b hab => ?_
  rw [UnitaryWhittaker.SiegelBruhatDecomposition.mat_iH, Matrix.map_apply, h' a b hab]
  by_cases e : a = b <;> simp [e, one_apply]
theorem siegelHeight_mul_of_mem_rational_of_mem_parabolic (hs : SiegelHeightProperties E n) {p : AdelicUnitaryNN E n} (hp : p ∈ ΓH E n) (hk : p ∈ SiegelParabolicOverRing n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) : hH (p * g) = hH g := by
  obtain ⟨h, rfl⟩ := mem_ΓH.1 hp
  obtain ⟨a, -, ha⟩ := siegelParabolicOverRing_levi_decomposition (rationalEmbedding_mem_siegelParabolic_iff.1 hk)
  have e : iH h = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a) * iH ((UnitaryLift.mH a)⁻¹ * h) := by
    rw [map_mul, map_inv, iH_mH_eq_mA_ratG]; simp
  rw [e, hs.2.2.2.1 _ _ (iH_rad ha), adL_ratG_eq_one, one_mul]
theorem siegelHeight_rationalParabolic_mul (hs : SiegelHeightProperties E n) {p : ΓH E n} (hp : p ∈ PΓ E n) (g : AdelicUnitaryNN E n) : hH (p.1 * g) = hH g :=
  siegelHeight_mul_of_mem_rational_of_mem_parabolic hs p.2 (mem_PΓ.1 hp) g
theorem siegelHeight_pos₃ (hs : SiegelHeightProperties E n) (g : AdelicUnitaryNN E n) : 0 < hH g := hs.2.1 g
theorem w0_Γ : (w0 n (AdeleRingProduct E))⁻¹ ∈ ΓH E n := inv_mem (iH_w0 (E := E) (n := n) ▸ UnitaryWhittaker.SiegelBruhatDecomposition.iH_mem _)
def qd (δ : (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))) : RationalSiegelCosets E n :=
  Quotient.mk'' (⟨(w0 n (AdeleRingProduct E))⁻¹ * δ.1.1, mul_mem w0_Γ (Subgroup.mem_subgroupOf.1 δ.2)⟩ : ΓH E n)
theorem qd_injective : Function.Injective (qd (E := E) (n := n)) := fun δ δ' h => by
  have h1 := Quotient.eq''.1 h
  have h2 : ((⟨(w0 n (AdeleRingProduct E))⁻¹ * δ'.1.1, mul_mem w0_Γ (Subgroup.mem_subgroupOf.1 δ'.2)⟩ : ΓH E n) *
      (⟨(w0 n (AdeleRingProduct E))⁻¹ * δ.1.1, mul_mem w0_Γ (Subgroup.mem_subgroupOf.1 δ.2)⟩ : ΓH E n)⁻¹) ∈ PΓ E n :=
    QuotientGroup.rightRel_apply.1 h1
  have h3 := mem_PΓ.1 h2
  obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 (mul_mem δ'.1.2 (inv_mem δ.1.2))
  have h4 : (w0 n (AdeleRingProduct E))⁻¹ * UnitaryLift.nH b * w0 n (AdeleRingProduct E) ∈ SiegelParabolicOverRing n (AdeleRingProduct E) := by
    rw [hb]; convert h3 using 1; simp [mul_assoc]
  have h5 := w0_triv h4
  rw [hb] at h5
  exact Subtype.ext (Subtype.ext (mul_inv_eq_one.1 h5).symm)
theorem hH_qd_out_mul (hs : SiegelHeightProperties E n) (δ : (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))) (g : AdelicUnitaryNN E n) :
    hH ((qd δ).out.1 * g) = hH ((w0 n (AdeleRingProduct E))⁻¹ * δ.1.1 * g) := by
  have h1 : (Quotient.mk'' (qd δ).out : RationalSiegelCosets E n) = Quotient.mk'' (⟨(w0 n (AdeleRingProduct E))⁻¹ * δ.1.1, mul_mem w0_Γ (Subgroup.mem_subgroupOf.1 δ.2)⟩ : ΓH E n) :=
    Quotient.out_eq _
  have h2 := QuotientGroup.rightRel_apply.1 (Quotient.eq''.1 h1)
  have h3 := siegelHeight_rationalParabolic_mul hs h2 ((qd δ).out.1 * g)
  have e : ∀ (a o y : AdelicUnitaryNN E n), a * o⁻¹ * (o * y) = a * y := fun a o y => by group
  exact h3.symm.trans (congrArg hH (e _ _ _))
theorem godement_bound_bigCell (hs : SiegelHeightProperties E n) {σ : ℝ} (hσ : (n : ℝ) < σ) : ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n,
    ∑' δ : (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E)), ENNReal.ofReal (hH ((w0 n (AdeleRingProduct E))⁻¹ * δ.1.1 * g) ^ σ) ≤
      ENNReal.ofReal (B * ht g.1 ^ r) := by
  obtain ⟨B, r, hB⟩ := hs.2.2.2.2.2.2.1 σ hσ
  refine ⟨B, r, fun g => ?_⟩
  simp only [← hH_qd_out_mul hs]
  refine (ENNReal.tsum_comp_le_tsum_of_injective qd_injective
    (fun q : RationalSiegelCosets E n => ENNReal.ofReal (hH (q.out.1 * g) ^ σ))).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => Real.rpow_nonneg (hs.2.1 _).le _]
  exact ENNReal.ofReal_le_ofReal (hB g t)
theorem integrable_siegelHeight_weyl_unipotent_rpow (hs : SiegelHeightProperties E n) {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {σ : ℝ}
    (hσ : (n : ℝ) < σ) (x : AdelicUnitaryNN E n) : Integrable (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ σ) ν := by
  obtain ⟨B, r, hB⟩ := godement_bound_bigCell hs hσ
  have hc : Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ σ :=
    (hs.1.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).rpow_const fun _ => .inl (hs.2.1 _).ne'
  have hp : ∀ u : SiegelUnipotentRadical n (AdeleRingProduct E), 0 ≤ hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ σ := fun _ => Real.rpow_nonneg (hs.2.1 _).le _
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall hp), lint_eq hq hc.measurable.ennreal_ofReal]
  have hb : Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => B * ht (u.1 * x).1 ^ r :=
    continuous_const.mul ((UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp (continuous_subtype_val.comp (continuous_subtype_val.mul continuous_const))).rpow_const
      fun _ => .inl (lt_of_lt_of_le one_pos (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht _)).ne')
  refine lt_of_le_of_lt (lintegral_mono fun e => le_trans (le_of_eq (tsum_congr fun δ => ?_)) (hB (e.1 * x)))
    (hq.integrableOn hb).lintegral_lt_top
  change ENNReal.ofReal (hH ((w0 n (AdeleRingProduct E))⁻¹ * (δ.1.1 * e.1) * x) ^ σ) = _
  simp only [mul_assoc]
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
