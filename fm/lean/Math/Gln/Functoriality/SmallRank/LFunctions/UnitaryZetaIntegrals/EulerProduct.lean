import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance vCount : Countable (V E) := inferInstanceAs (Countable {O : Finset (AdelicSymplecticBasics.Pl E) // _})
theorem rad_comp (wt : ι → ℤ) (X : Matrix ι ι (AdeleRingProduct E)) :
    Rad wt X ↔ (∀ w, Rad wt (X.map (eC w))) ∧ ∀ v : V E, Rad wt (X.map (prA v)) := by
  constructor
  · intro h
    refine ⟨fun w a b hab => ?_, fun v a b hab => ?_⟩
    · rw [Matrix.map_apply, h a b hab]; by_cases e : a = b <;> simp [Matrix.one_apply, e]
    · rw [Matrix.map_apply, h a b hab]; by_cases e : a = b <;> simp [Matrix.one_apply, e]
  · rintro ⟨h1, h2⟩ a b hab
    refine Pl.adele_ext_components₂ (fun w => ?_) fun v => ?_
    · have := h1 w a b hab; rw [Matrix.map_apply] at this; rw [this]
      by_cases e : a = b <;> simp [Matrix.one_apply, e]
    · have := h2 v a b hab; rw [Matrix.map_apply] at this; rw [this]
      by_cases e : a = b <;> simp [Matrix.one_apply, e]
theorem mem_adelicUnipotent_iff_local {g : AdelicOddUnitary E n} : g ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) ↔ (∀ w, Rad (wG (wtB n)) (UnitaryLift.mat (archimedeanProjection w g))) ∧
    ∀ v, pV v g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [mem_unipotentRadical_iff, rad_comp]
  exact and_congr Iff.rfl (forall_congr' fun v => (show pV v g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) ↔ Rad (wG (wtB n)) (pV v g).1.val from
    Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL).symm)
theorem hNe_G (y : ArchimedeanUnitarySubgroup E n) (z : FiniteAdelicSubgroup E n) : y.1 * z.1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) ↔ y.1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) ∧ z.1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  have hy := Pl.mem_archimedeanSubgroup_iff₂.1 y.2
  have hz := Pl.mem_finiteAdelicSubgroup.1 z.2
  simp only [mem_adelicUnipotent_iff_local, map_mul, hy, hz, mul_one, one_mul]
  have h1 : ∀ v : V E, (1 : LocalOddUnitary n v) ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := fun v => one_mem _
  have h2 : ∀ w : AutomorphicRepresentationsGL.CP E, Rad (wG (wtB n)) (UnitaryLift.mat (1 : RealOddUnitary n)) := fun w _ _ _ => rfl
  simp only [h1, implies_true, and_true]
  exact ⟨fun h => ⟨h.1, h2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
theorem hNf_G (z : FiniteAdelicSubgroup E n) : z.1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) ↔ z ∈ ComponentwiseUnipotent (Pl.rpG E n) fun v => OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [mem_componentwiseUnipotent, mem_adelicUnipotent_iff_local]
  simp only [Pl.unitaryRestrictedProduct_ev, Pl.mem_finiteAdelicSubgroup.1 z.2]
  exact ⟨fun h => h.2, fun h => ⟨fun w _ _ _ => rfl, h⟩⟩
theorem hNv_G (v : V E) : IsClosed (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) := UnitaryLift.isClosed_unitaryUnipotentRadical _
theorem ΓN_count : Countable (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E) : Subgroup (AdelicOddUnitary E n)) := by
  have : Countable (ΓG E n) := by rw [Pl.ΓG_eq]; infer_instance
  exact (Subgroup.inclusion_injective (inf_le_left : ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E) ≤ ΓG E n)).countable
theorem subOf_eq : (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E)) = (ΓU (OddFormMatrix n (AdeleRingProduct E))).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E)) := by
  ext x; simp [Subgroup.mem_subgroupOf, Pl.ΓG_eq]
theorem eulerG (hB : Base) (hU : Unr E) : EulerG E n := by
  classical
  intro μ DN β hμ hDN hβc hβ
  obtain ⟨-, -, -, -, hrad⟩ := hB.2.2.2.1 E (OddUnitaryIndex n) (OddFormMatrix n (AdeleRingProduct E)) (unitaryDatumG E n) hU
  obtain ⟨⟨νq, E0, hq⟩, hNR⟩ := hrad (wG (wtB n)) (unitaryDatumG E n).neg fun i j h => h
  have := hq.1
  have := ΓN_count (E := E) (n := n)
  obtain ⟨c, hc, H⟩ := absEuler Pl.eProd (fun _ => rfl) (Pl.rpG E n) (fun v => OddUnitaryBorelRadical n (SemilocalCompletion v)) (fun v => hNv_G v) (OddUnitaryBorelRadical n (AdeleRingProduct E))
    (UnitaryWhittaker.isClosed_unipotentRadical _) hNe_G (fun z => hNf_G z) hNR (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) inf_le_right νq E0 (subOf_eq (E := E) (n := n) ▸ hq.2.1) hq.2.2.1
    μ DN hDN β hβc hβ
  refine ⟨c, hc, fun Φ f F hf hfN hF hFN hsph hΦ => ?_⟩
  have hsph' : ∀ᶠ v in cofinite, LocalHarmonicAnalysis.Sph ((Pl.rpG E n).Kc v 0) (F v) := hsph.mono fun v h => by
    show F v 1 = 1 ∧ ∀ k ∈ (Pl.rpG E n).Kc v 0, SymplecticTransfer.rt k (F v) = F v
    rw [Pl.unitaryRestrictedProduct_congruenceSubgroup_zero]; exact h
  have := H Φ f F hf hfN hF hFN hsph' fun y x => hΦ y.1 y.2 x.1 x.2
  simpa only [Pl.unitaryRestrictedProduct_congruenceSubgroup_zero] using this
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
open UnitaryWhittaker.Pl (localMatrixEmbedding localMatrixEmbedding_map_complexEval jMv_self jMv_ne localMatrixEmbeddingHom mat_ext map_one' adele_ext_components₂ jMi infiniteMatrixEmbedding_map_complexEval infiniteMatrixEmbedding_map_adeleProjection complexPlacesMatrixHom continuous_complexEval continuous_adeleProjection
  updateOver_cont KAc mem_semilocalCongruenceSubgroup semilocalCongruenceSubgroup_zero isOpen_semilocalCongruenceSubgroup isCompact_semilocalCongruenceSubgroup exists_semilocalCongruenceSubgroup_subset isClosed_localUnitaryGroup cof_orb ae_V sG continuous_sG finiteAdelicMatrixEmbedding_map_complexEval congruenceBoxGL isCompact_congruenceBoxGL
  isOpen_congruenceBoxGL exists_congruenceBoxGL_subset)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
theorem emb_inj' : Function.Injective (emb : EvenUnitaryGroup n A → GG n A) := fun g h e => Subtype.ext (Units.ext (by
  have e1 : fromBlocks (UnitaryLift.mat g) 0 0 1 = fromBlocks (UnitaryLift.mat h) 0 0 1 := congrArg (fun x : GG n A => UnitaryLift.mat x) e
  exact (fromBlocks_inj.1 e1).1))
theorem map_emb' (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (h : EvenUnitaryGroup n A) :
    oddUnitaryMap f hf (emb h) = emb (mapH f hf h) := Subtype.ext (Units.ext (by
  show (fromBlocks (UnitaryLift.mat h) 0 0 1).map f = fromBlocks ((UnitaryLift.mat h).map f) 0 0 1
  rw [fromBlocks_map]; simp))
end gen
def pCH (w : AutomorphicRepresentationsGL.CP E) : AdelicUnitaryNN E n →* EvenUnitaryGroup n ℂ := mapH (eC w) (eC_map_star w)
theorem mat_complexPlaceProjection (w : AutomorphicRepresentationsGL.CP E) (g : AdelicUnitaryNN E n) : UnitaryLift.mat (pCH w g) = (UnitaryLift.mat g).map (eC w) := rfl
theorem mat_evenFinitePlaceProjection (v : V E) (g : AdelicUnitaryNN E n) : UnitaryLift.mat (evenFinitePlaceProjection v g) = (UnitaryLift.mat g).map (prA v) := rfl
theorem adelicUnitaryNN_ext {g g' : AdelicUnitaryNN E n} (h1 : ∀ w, pCH w g = pCH w g') (h2 : ∀ v, evenFinitePlaceProjection v g = evenFinitePlaceProjection v g') : g = g' :=
  Subtype.ext (Units.ext (mat_ext (fun w => by rw [← mat_complexPlaceProjection, ← mat_complexPlaceProjection, h1 w])
    fun v => by rw [← mat_evenFinitePlaceProjection, ← mat_evenFinitePlaceProjection, h2 v]))
theorem mem_archimedeanPartUnitaryNN {y : AdelicUnitaryNN E n} : y ∈ ArchimedeanPartUnitaryNN E n ↔ ∀ v, evenFinitePlaceProjection v y = 1 := by
  show emb y ∈ ArchimedeanUnitarySubgroup E n ↔ _
  rw [Pl.mem_archimedeanSubgroup_iff₂]
  refine forall_congr' fun v => ?_
  rw [show pV v (emb y) = emb (evenFinitePlaceProjection v y) from map_emb' _ _ y, ← map_one emb]
  exact emb_inj'.eq_iff
theorem mem_finitePartUnitaryNN {x : AdelicUnitaryNN E n} : x ∈ FinitePartUnitaryNN E n ↔ ∀ w, pCH w x = 1 := by
  show emb x ∈ FiniteAdelicSubgroup E n ↔ _
  rw [Pl.mem_finiteAdelicSubgroup]
  refine forall_congr' fun w => ⟨fun h => emb_inj' (Subtype.ext ?_), fun h => Subtype.ext ?_⟩
  · show (emb (pCH w x)).1 = (emb (1 : EvenUnitaryGroup n ℂ)).1
    rw [map_one]
    exact (congrArg Subtype.val (map_emb' (eC w) (eC_map_star w) x)).symm.trans (congrArg Subtype.val h)
  · show (archimedeanProjection w (emb x)).1 = (1 : RealOddUnitary n).1
    exact (congrArg Subtype.val (map_emb' (eC w) (eC_map_star w) x)).trans (by
      rw [show mapH (eC w) (eC_map_star w) x = 1 from h, map_one]; rfl)
theorem continuous_complexPlaceProjection (w : AutomorphicRepresentationsGL.CP E) : Continuous (pCH (E := E) (n := n) w) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_complexEval w)).comp continuous_subtype_val)
theorem continuous_evenFinitePlaceProjection (v : V E) : Continuous (evenFinitePlaceProjection (E := E) (n := n) v) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_adeleProjection v)).comp continuous_subtype_val)
def jIH : (AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ) →* AdelicUnitaryNN E n :=
  ((Units.map complexPlacesMatrixHom).comp (MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (UG (EvenFormMatrix n ℂ)).subtype.comp (Pi.evalMonoidHom _ w)))).codRestrict _ fun x => by
    show jMi (fun w => (x w).1.val) * EvenFormMatrix n (AdeleRingProduct E) * (jMi fun w => (x w).1.val)ᴴ = EvenFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), infiniteMatrixEmbedding_map_complexEval, evenFormMatrix_map]; exact (x w).2
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), infiniteMatrixEmbedding_map_adeleProjection, evenFormMatrix_map]; simp
theorem complexPlaceProjection_archimedeanInclusion (x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ) (w) : pCH w (jIH x) = x w := Subtype.ext (Units.ext (infiniteMatrixEmbedding_map_complexEval _ w))
theorem evenFinitePlaceProjection_archimedeanInclusion (x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ) (v : V E) : evenFinitePlaceProjection v (jIH x) = 1 := Subtype.ext (Units.ext (infiniteMatrixEmbedding_map_adeleProjection _ v))
theorem continuous_archimedeanInclusion : Continuous (jIH (E := E) (n := n)) := by
  refine continuous_unitaryGroup_of_continuous_mat SH_mul_self ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ => jMi fun w => (x w).1.val
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ => (((fun _ => (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) ℝ) a b, fun w => (x w).1.val a b),
    (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (continuous_pi fun w =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply w))).matrix_elem a b))).prodMk
      continuous_const
theorem archimedeanInclusion_mem (x : AutomorphicRepresentationsGL.CP E → EvenUnitaryGroup n ℂ) : jIH x ∈ ArchimedeanPartUnitaryNN E n := mem_archimedeanPartUnitaryNN.2 fun v => evenFinitePlaceProjection_archimedeanInclusion x v
theorem mul_comm_of_mem_Hinf_of_mem_Hfin {a b : AdelicUnitaryNN E n} (ha : a ∈ ArchimedeanPartUnitaryNN E n) (hb : b ∈ FinitePartUnitaryNN E n) : a * b = b * a :=
  adelicUnitaryNN_ext (fun w => by rw [map_mul, map_mul, mem_finitePartUnitaryNN.1 hb w, one_mul, mul_one])
    fun v => by rw [map_mul, map_mul, mem_archimedeanPartUnitaryNN.1 ha v, one_mul, mul_one]
def archimedeanProjectionH (g : AdelicUnitaryNN E n) : AdelicUnitaryNN E n := jIH fun w => pCH w g
theorem continuous_archimedeanProjectionH : Continuous (archimedeanProjectionH (E := E) (n := n)) := continuous_archimedeanInclusion.comp (continuous_pi fun w => continuous_complexPlaceProjection w)
theorem archimedeanProjectionH_inv_mul_mem (g : AdelicUnitaryNN E n) : (archimedeanProjectionH g)⁻¹ * g ∈ FinitePartUnitaryNN E n :=
  mem_finitePartUnitaryNN.2 fun w => by rw [map_mul, map_inv, archimedeanProjectionH, complexPlaceProjection_archimedeanInclusion, inv_mul_cancel]
def eProdH : ArchimedeanPartUnitaryNN E n × FinitePartUnitaryNN E n ≃ₜ* AdelicUnitaryNN E n where
  toFun x := x.1.1 * x.2.1
  invFun g := (⟨archimedeanProjectionH g, archimedeanInclusion_mem _⟩, ⟨(archimedeanProjectionH g)⁻¹ * g, archimedeanProjectionH_inv_mul_mem g⟩)
  left_inv x := by
    have e : archimedeanProjectionH (x.1.1 * x.2.1) = x.1.1 := adelicUnitaryNN_ext (fun w => by
        rw [archimedeanProjectionH, complexPlaceProjection_archimedeanInclusion, map_mul, mem_finitePartUnitaryNN.1 x.2.2 w, mul_one])
      fun v => by rw [archimedeanProjectionH, evenFinitePlaceProjection_archimedeanInclusion, mem_archimedeanPartUnitaryNN.1 x.1.2 v]
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by simp only [e, inv_mul_cancel_left]))
  right_inv g := mul_inv_cancel_left _ _
  map_mul' x y := by
    show x.1.1 * y.1.1 * (x.2.1 * y.2.1) = x.1.1 * x.2.1 * (y.1.1 * y.2.1)
    rw [mul_assoc, mul_assoc, ← mul_assoc y.1.1, mul_comm_of_mem_Hinf_of_mem_Hfin y.1.2 x.2.2]; simp only [mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (continuous_archimedeanProjectionH.subtype_mk _).prodMk ((continuous_archimedeanProjectionH.inv.mul continuous_id).subtype_mk _)
theorem eProdH_apply (x : ArchimedeanPartUnitaryNN E n × FinitePartUnitaryNN E n) : eProdH x = x.1.1 * x.2.1 := rfl
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
open UnitaryWhittaker.Pl (localMatrixEmbedding localMatrixEmbedding_map_complexEval jMv_self jMv_ne localMatrixEmbeddingHom mat_ext map_one' adele_ext_components₂ updateOver_cont KAc mem_semilocalCongruenceSubgroup semilocalCongruenceSubgroup_zero isOpen_semilocalCongruenceSubgroup
  isCompact_semilocalCongruenceSubgroup exists_semilocalCongruenceSubgroup_subset isClosed_localUnitaryGroup cof_orb ae_V sG continuous_sG finiteAdelicMatrixEmbedding_map_complexEval congruenceBoxGL isCompact_congruenceBoxGL isOpen_congruenceBoxGL exists_congruenceBoxGL_subset orb_eq mem_orb)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def localToAdelicH (v : V E) : LocalEvenUnitary n v →* AdelicUnitaryNN E n :=
  ((Units.map (localMatrixEmbeddingHom v)).comp (UG _).subtype).codRestrict _ fun g => by
    show localMatrixEmbedding v (UnitaryLift.mat g) * EvenFormMatrix n (AdeleRingProduct E) * (localMatrixEmbedding v (UnitaryLift.mat g))ᴴ = EvenFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v' => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), localMatrixEmbedding_map_complexEval]; simp [evenFormMatrix_map]
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v'), evenFormMatrix_map]
      by_cases h : v' = v
      · subst h; rw [jMv_self]; exact g.2
      · rw [jMv_ne h]; simp
theorem pVH_localToAdelicH (v : V E) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v (localToAdelicH v g) = g := Subtype.ext (Units.ext (jMv_self v (UnitaryLift.mat g)))
theorem pVH_localToAdelicH_ne {v v' : V E} (h : v' ≠ v) (g : LocalEvenUnitary n v) : evenFinitePlaceProjection v' (localToAdelicH v g) = 1 :=
  Subtype.ext (Units.ext (jMv_ne h (UnitaryLift.mat g)))
theorem pCH_localToAdelicH (v : V E) (w : AutomorphicRepresentationsGL.CP E) (g : LocalEvenUnitary n v) : pCH w (localToAdelicH v g) = 1 :=
  Subtype.ext (Units.ext (localMatrixEmbedding_map_complexEval v (UnitaryLift.mat g) w))
theorem localToAdelicH_cont (v : V E) : Continuous (localToAdelicH (E := E) (n := n) v) := by
  refine continuous_unitaryGroup_of_continuous_mat SH_mul_self ?_
  show Continuous fun g : LocalEvenUnitary n v => localMatrixEmbedding v (UnitaryLift.mat g)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun g : LocalEvenUnitary n v => (((fun _ => (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) ℝ) a b, fun _ => (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) ℂ) a b),
    Pl.updateOver v ((1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) (UnitaryLift.mat g a b)) : AdeleRingProduct E)
  refine continuous_const.prodMk ((updateOver_cont v _ fun w => ?_).comp
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem a b))
  rw [one_apply]; split_ifs <;> simp
def KcH (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalEvenUnitary n v) := (KAc v (EvenUnitaryIndex n) m).subgroupOf _
theorem mem_unitaryCongruenceSubgroup {v : V E} {m : ℕ} {g : LocalEvenUnitary n v} : g ∈ KcH n v m ↔ ∀ w, gw w g.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (EvenUnitaryIndex n) m :=
  Subgroup.mem_subgroupOf.trans mem_semilocalCongruenceSubgroup
theorem unitaryCongruenceSubgroup_zero (v : V E) : KcH n v 0 = EvenUnitaryIntegralPoints n v := by rw [KcH, semilocalCongruenceSubgroup_zero]; rfl
theorem isOpen_unitaryCongruenceSubgroup (v : V E) (m : ℕ) : IsOpen (KcH n v m : Set (LocalEvenUnitary n v)) :=
  (isOpen_semilocalCongruenceSubgroup v m).preimage continuous_subtype_val
theorem isCompact_unitaryCongruenceSubgroup (v : V E) (m : ℕ) : IsCompact (KcH n v m : Set (LocalEvenUnitary n v)) :=
  (isClosed_localUnitaryGroup v (EvenFormMatrix n (SemilocalCompletion v))).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_semilocalCongruenceSubgroup v m)
theorem unitaryCongruenceSubgroup_subset_of_mem_nhds (v : V E) (U : Set (LocalEvenUnitary n v)) (hU : U ∈ 𝓝 (1 : LocalEvenUnitary n v)) : ∃ m, ∀ k ∈ KcH n v m, k ∈ U := by
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨u, hu, hsub⟩ := hU
  obtain ⟨m, hm⟩ := exists_semilocalCongruenceSubgroup_subset v hu
  exact ⟨m, fun k hk => hsub (hm (Subgroup.mem_subgroupOf.1 hk))⟩
def FpH (h : FinitePartUnitaryNN E n) : GL (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h.1.1
theorem continuous_finitePartToGL : Continuous (FpH (E := E) (n := n)) :=
  (SymplecticTransfer.glMap_cont continuous_snd).comp (continuous_subtype_val.comp continuous_subtype_val)
theorem cp_FpH_eq_gw_pVH (h : FinitePartUnitaryNN E n) {v : V E} (w : Ov v) : AutomorphicRepresentationsGL.Loc.cp w.1 (FpH h) = gw w (evenFinitePlaceProjection v h.1).1 := rfl
theorem sG_FpH_eq_self (h : FinitePartUnitaryNN E n) : sG (FpH h) = h.1.1 := Units.ext (mat_ext (fun w => by
    show (Pl.finiteAdelicMatrixEmbedding (FpH h).val).map (eC w) = (UnitaryLift.mat h.1).map (eC w)
    have := congrArg UnitaryLift.mat (mem_finitePartUnitaryNN.1 h.2 w)
    rw [mat_complexPlaceProjection] at this; rw [this, finiteAdelicMatrixEmbedding_map_complexEval]; rfl) fun v => rfl)
theorem finitePartToGL_injective : Function.Injective (FpH (E := E) (n := n)) := fun a b e =>
  Subtype.ext (Subtype.ext (by rw [← sG_FpH_eq_self, ← sG_FpH_eq_self, e]))
theorem isClosedEmbedding_finitePartToGL : IsClosedEmbedding (FpH (E := E) (n := n)) := by
  have hi : IsInducing (FpH (E := E) (n := n)) := by
    refine IsInducing.of_comp continuous_finitePartToGL continuous_sG ?_
    have e : sG ∘ FpH (E := E) (n := n) = fun h => h.1.1 := funext sG_FpH_eq_self
    rw [e]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hr : Set.range (FpH (E := E) (n := n)) = sG ⁻¹' (UnitaryLift.UG (EvenFormMatrix n (AdeleRingProduct E)) : Set (GL (EvenUnitaryIndex n) (AdeleRingProduct E))) := by
    ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨h, rfl⟩
      show sG (FpH h) ∈ (UnitaryLift.UG (EvenFormMatrix n (AdeleRingProduct E)) : Set (GL (EvenUnitaryIndex n) (AdeleRingProduct E)))
      rw [sG_FpH_eq_self]; exact h.1.2
    · refine ⟨⟨⟨sG b, hb⟩, mem_finitePartUnitaryNN.2 fun w => Subtype.ext (Units.ext (finiteAdelicMatrixEmbedding_map_complexEval b.val w))⟩, Units.ext ?_⟩
      ext i j; rfl
  exact ⟨⟨hi, finitePartToGL_injective⟩, hr ▸ (isClosed_unitaryGroup _).preimage continuous_sG⟩
theorem congruenceBox_eq_preimage (m : V E → ℕ) :
    {h : FinitePartUnitaryNN E n | ∀ v, evenFinitePlaceProjection v h.1 ∈ KcH n v (m v)} = FpH ⁻¹' congruenceBoxGL fun w => m (orb w) := by
  ext h
  refine ⟨fun hh w => ?_, fun hh v => mem_unitaryCongruenceSubgroup.2 fun w => ?_⟩
  · rw [cp_FpH_eq_gw_pVH h (v := orb w) ⟨w, mem_orb w⟩]; exact mem_unitaryCongruenceSubgroup.1 (hh (orb w)) _
  · have this : AutomorphicRepresentationsGL.Loc.cp w.1 (FpH h) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (EvenUnitaryIndex n) (m (orb w.1)) := hh w.1
    rw [cp_FpH_eq_gw_pVH h w] at this
    rwa [show m (orb w.1) = m v from congrArg m (orb_eq w.2)] at this
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
open UnitaryWhittaker.Pl (cof_orb ae_V congruenceBoxGL isCompact_congruenceBoxGL isOpen_congruenceBoxGL exists_congruenceBoxGL_subset orb_eq mem_orb)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (E n) in
def rpH : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalEvenUnitary n v) (FinitePartUnitaryNN E n) where
  Kc v m := KcH n v m
  CompactOpenSubgroupIsOpen v m := isOpen_unitaryCongruenceSubgroup v m
  CompactOpenSubgroupIsCompact v m := isCompact_unitaryCongruenceSubgroup v m
  CompactOpenSubgroupBasis v := unitaryCongruenceSubgroup_subset_of_mem_nhds v
  ev v := (evenFinitePlaceProjection v).comp (FinitePartUnitaryNN E n).subtype
  ev_cont v := (continuous_evenFinitePlaceProjection v).comp continuous_subtype_val
  emb v := (localToAdelicH v).codRestrict (FinitePartUnitaryNN E n) fun g => mem_finitePartUnitaryNN.2 fun w => pCH_localToAdelicH v w g
  emb_cont v := (localToAdelicH_cont v).subtype_mk _
  ev_emb v g := pVH_localToAdelicH v g
  ev_ne v v' g h := pVH_localToAdelicH_ne h g
  ext h h' e := Subtype.ext (adelicUnitaryNN_ext (fun w => (mem_finitePartUnitaryNN.1 h.2 w).trans (mem_finitePartUnitaryNN.1 h'.2 w).symm) e)
  ae h := by
    filter_upwards [ae_V (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ (FpH h))] with v hv
    show evenFinitePlaceProjection v h.1 ∈ KcH n v 0
    exact mem_unitaryCongruenceSubgroup.2 fun w => by rw [← cp_FpH_eq_gw_pVH h w, SymplecticTransfer.principalCongruenceSubgroupGL_zero]; exact hv w
  box_cpt m := by
    show IsCompact {h : FinitePartUnitaryNN E n | ∀ v, evenFinitePlaceProjection v h.1 ∈ KcH n v (m v)}
    rw [congruenceBox_eq_preimage]; exact isClosedEmbedding_finitePartToGL.isCompact_preimage (isCompact_congruenceBoxGL _)
  box_open m hm := by
    show IsOpen {h : FinitePartUnitaryNN E n | ∀ v, evenFinitePlaceProjection v h.1 ∈ KcH n v (m v)}
    rw [congruenceBox_eq_preimage]; exact (isOpen_congruenceBoxGL _ (cof_orb hm)).preimage continuous_finitePartToGL
  basis U hU := by
    rw [isClosedEmbedding_finitePartToGL.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
    obtain ⟨t, ht, hts⟩ := hU
    rw [show FpH (1 : FinitePartUnitaryNN E n) = 1 from map_one _] at ht
    obtain ⟨m', hm'⟩ := exists_congruenceBoxGL_subset ht
    refine ⟨fun v => Finset.univ.sup fun w : Ov v => m' w.1, ?_, fun h hh => hts (hm' fun w => ?_)⟩
    · rw [Filter.eventually_cofinite]
      refine ((m'.hasFiniteSupport).image orb).subset fun v hv => ?_
      have : ∃ w : Ov v, m' w.1 ≠ 0 := by
        by_contra hc; push Not at hc
        exact hv ((Finset.sup_eq_bot_iff _ _).2 fun w _ => hc w)
      obtain ⟨w, hw⟩ := this
      exact ⟨w.1, hw, orb_eq w.2⟩
    · have this : AutomorphicRepresentationsGL.Loc.cp w (FpH h) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (EvenUnitaryIndex n) (Finset.univ.sup fun w' : Ov (orb w) => m' w'.1) :=
        mem_unitaryCongruenceSubgroup.1 (hh (orb w)) ⟨w, mem_orb w⟩
      exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finset.le_sup (f := fun w' : Ov (orb w) => m' w'.1) (Finset.mem_univ ⟨w, mem_orb w⟩)) this
theorem restrictedProduct_ev_eq_projection (v : V E) (h : FinitePartUnitaryNN E n) : (rpH E n).ev v h = evenFinitePlaceProjection v h.1 := rfl
theorem restrictedProduct_level_zero (v : V E) : (rpH E n).Kc v 0 = EvenUnitaryIntegralPoints n v := unitaryCongruenceSubgroup_zero v
theorem mem_evenUnipotent_iff_local {g : AdelicUnitaryNN E n} : g ∈ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) ↔ (∀ w, Rad (wtB n) (UnitaryLift.mat (pCH w g))) ∧
    ∀ v, evenFinitePlaceProjection v g ∈ UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [mem_unipotentRadical_iff, rad_comp]
  exact and_congr Iff.rfl (forall_congr' fun v => (show evenFinitePlaceProjection v g ∈ UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v) ↔ Rad (wtB n) (evenFinitePlaceProjection v g).1.val from
    Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL).symm)
theorem hNe_H (y : ArchimedeanPartUnitaryNN E n) (z : FinitePartUnitaryNN E n) : y.1 * z.1 ∈ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) ↔ y.1 ∈ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) ∧ z.1 ∈ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) := by
  have hy := mem_archimedeanPartUnitaryNN.1 y.2
  have hz := mem_finitePartUnitaryNN.1 z.2
  simp only [mem_evenUnipotent_iff_local, map_mul, hy, hz, mul_one, one_mul]
  have h1 : ∀ v : V E, (1 : LocalEvenUnitary n v) ∈ UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v) := fun v => one_mem _
  have h2 : ∀ w : AutomorphicRepresentationsGL.CP E, Rad (wtB n) (UnitaryLift.mat (1 : EvenUnitaryGroup n ℂ)) := fun w _ _ _ => rfl
  simp only [h1, implies_true, and_true]
  exact ⟨fun h => ⟨h.1, h2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
theorem hNf_H (z : FinitePartUnitaryNN E n) : z.1 ∈ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) ↔ z ∈ ComponentwiseUnipotent (rpH E n) fun v => UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [mem_componentwiseUnipotent, mem_evenUnipotent_iff_local]
  simp only [restrictedProduct_ev_eq_projection, mem_finitePartUnitaryNN.1 z.2]
  exact ⟨fun h => h.2, fun h => ⟨fun w _ _ _ => rfl, h⟩⟩
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
theorem exists_fd_sub {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ Δ : Subgroup H} [Countable Γ] (hle : Δ ≤ Γ) {μ : Measure H}
    [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) :
    ∃ D', IsFundamentalDomain Δ D' μ := by
  have : Countable Δ := (Subgroup.inclusion_injective hle).countable
  let η : Quotient (QuotientGroup.rightRel (Δ.subgroupOf Γ)) → H := fun q => (q.out : Γ).1
  have hr : AbstractUnfolding.RepsOf Γ Δ η := by
    refine ⟨fun q => q.out.2, fun γ hγ => ⟨Quotient.mk _ ⟨γ, hγ⟩, ?_, fun j hj => ?_⟩⟩
    · have := Quotient.mk_out (s := QuotientGroup.rightRel (Δ.subgroupOf Γ)) ⟨γ, hγ⟩
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at this
      exact this
    · rw [← Quotient.out_eq j]
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_subgroupOf.2 hj))
  exact ⟨_, (EisensteinContinuation.L.fd_sub hD hle hr).1⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem exists_bruhatFunction_G (hB : Base) (hU : Unr E) : ∃ β : ArchimedeanUnitarySubgroup E n → NNReal, Continuous β ∧
    ∀ x, ∫⁻ a : (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n), β (a.1 * x) ∂haarAny _ = 1 := by
  classical
  obtain ⟨-, -, -, -, hrad⟩ := hB.2.2.2.1 E (OddUnitaryIndex n) (OddFormMatrix n (AdeleRingProduct E)) (unitaryDatumG E n) hU
  obtain ⟨-, hNR⟩ := hrad (wG (wtB n)) (unitaryDatumG E n).neg fun i j h => h
  obtain ⟨hRi, -, -⟩ := isMulRightInvariant_components Pl.eProd (fun _ => rfl) (OddUnitaryBorelRadical n (AdeleRingProduct E)) hNe_G (Pl.rpG E n) (fun v => OddUnitaryBorelRadical n (SemilocalCompletion v))
    (fun v => hNv_G v) (UnitaryWhittaker.isClosed_unipotentRadical _) hNR (fun z => hNf_G z)
  have := locallyCompactSpace_closed_subgroup (Gi_closed (Pl.eProd (E := E) (n := n)) fun _ => rfl)
  have hc : IsClosed (((OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n) : Subgroup (ArchimedeanUnitarySubgroup E n)) : Set (ArchimedeanUnitarySubgroup E n)) :=
    (UnitaryWhittaker.isClosed_unipotentRadical _).preimage continuous_subtype_val
  have := locallyCompactSpace_closed_subgroup hc
  exact WhittakerFunctionals.inBruhat (ArchimedeanUnitarySubgroup E n) _ hc (haarAny _) inferInstance hRi
theorem exists_bruhatFunction_H (hB : Base) (hU : Unr E) : ∃ β : ArchimedeanPartUnitaryNN E n → NNReal, Continuous β ∧
    ∀ x, ∫⁻ a : ArchimedeanUnipotentNN E n, β (a.1 * x) ∂haarAny _ = 1 := by
  classical
  obtain ⟨-, -, -, -, hrad⟩ := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  obtain ⟨-, hNR⟩ := hrad (wtB n) (unitaryDatumH E n).neg fun i j h => h
  obtain ⟨hRi, -, -⟩ := isMulRightInvariant_components eProdH (fun _ => rfl) (UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)) hNe_H (rpH E n) (fun v => UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v))
    (fun v => UnitaryLift.isClosed_unitaryUnipotentRadical _) (UnitaryWhittaker.isClosed_unipotentRadical _) hNR (fun z => hNf_H z)
  have := locallyCompactSpace_closed_subgroup (Gi_closed (eProdH (E := E) (n := n)) fun _ => rfl)
  have hc : IsClosed ((ArchimedeanUnipotentNN E n : Subgroup (ArchimedeanPartUnitaryNN E n)) : Set (ArchimedeanPartUnitaryNN E n)) :=
    (UnitaryWhittaker.isClosed_unipotentRadical _).preimage continuous_subtype_val
  have := locallyCompactSpace_closed_subgroup hc
  exact WhittakerFunctionals.inBruhat (ArchimedeanPartUnitaryNN E n) _ hc (haarAny _) inferInstance hRi
end UnitaryWhittaker.UnitaryEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace UnitaryEulerProduct
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem countable_rational_inf_unipotent : Countable (ΓH E n ⊓ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) : Subgroup (AdelicUnitaryNN E n)) :=
  (Subgroup.inclusion_injective (inf_le_left : ΓH E n ⊓ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E) ≤ ΓH E n)).countable
theorem rational_inf_unipotent_subgroupOf : (ΓH E n ⊓ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)) =
    (ΓU (EvenFormMatrix n (AdeleRingProduct E))).subgroupOf (UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)) := by
  ext x; simp [Subgroup.mem_subgroupOf]
theorem eulerH (hB : Base) (hU : Unr E) : EulerH E n := by
  classical
  intro μ DN hμ hDN
  obtain ⟨-, -, -, -, hrad⟩ := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  obtain ⟨⟨νq, E0, hq⟩, hNR⟩ := hrad (wtB n) (unitaryDatumH E n).neg fun i j h => h
  have := hq.1
  have := countable_rational_inf_unipotent (E := E) (n := n)
  have hβ := Classical.epsilon_spec (p := fun β : ArchimedeanPartUnitaryNN E n → NNReal => Continuous β ∧
    ∀ x, ∫⁻ a : ArchimedeanUnipotentNN E n, β (a.1 * x) ∂haarAny _ = 1) (exists_bruhatFunction_H hB hU)
  obtain ⟨c, hc, H⟩ := absEuler eProdH (fun _ => rfl) (rpH E n) (fun v => UnitaryLift.EvenUnitaryBorelRadical n (SemilocalCompletion v))
    (fun v => UnitaryLift.isClosed_unitaryUnipotentRadical _) (UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)) (UnitaryWhittaker.isClosed_unipotentRadical _) hNe_H (fun z => hNf_H z) hNR
    (ΓH E n ⊓ UnitaryLift.EvenUnitaryBorelRadical n (AdeleRingProduct E)) inf_le_right νq E0 (rational_inf_unipotent_subgroupOf (E := E) (n := n) ▸ hq.2.1) hq.2.2.1
    μ DN hDN (βI E n) hβ.1 hβ.2
  refine ⟨c, hc, fun Φ f F hf hfN hF hFN hsph hΦ => ?_⟩
  have hsph' : ∀ᶠ v in cofinite, LocalHarmonicAnalysis.Sph ((rpH E n).Kc v 0) (F v) := hsph.mono fun v h => by
    show F v 1 = 1 ∧ ∀ k ∈ (rpH E n).Kc v 0, SymplecticTransfer.rt k (F v) = F v
    rw [restrictedProduct_level_zero]; exact h
  have := (H Φ f F hf hfN hF hFN hsph' fun y x => hΦ y.1 y.2 x.1 x.2).1
  simpa only [restrictedProduct_level_zero] using this
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_fundamentalDomain_of_unramified (hB : Base) (hU : Unr E) : StExFD E n := by
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_, exists_bruhatFunction_G hB hU, Classical.epsilon_spec (p := fun β : ArchimedeanPartUnitaryNN E n → NNReal =>
    Continuous β ∧ ∀ x, ∫⁻ a : ArchimedeanUnipotentNN E n, β (a.1 * x) ∂haarAny _ = 1) (exists_bruhatFunction_H hB hU)⟩
  · obtain ⟨-, -, -, hM, -⟩ := hB.2.2.2.1 E (OddUnitaryIndex n) (OddFormMatrix n (AdeleRingProduct E)) (unitaryDatumG E n) hU
    obtain ⟨-, ⟨D, hD⟩, -⟩ := hM μ hμ
    have : Countable (ΓG E n) := by rw [Pl.ΓG_eq]; infer_instance
    exact exists_fd_sub (Γ := ΓG E n) inf_le_left (by rw [Pl.ΓG_eq]; exact hD)
  · obtain ⟨-, -, -, hM, -⟩ := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
    obtain ⟨-, ⟨D, hD⟩, -⟩ := hM μ hμ
    exact exists_fd_sub (Γ := ΓH E n) inf_le_left hD
end UnitaryEulerProduct
theorem tEuler : TEuler := fun hB E _ _ _ n ψ m hU hn _ =>
  ⟨UnitaryEulerProduct.eulerG hB hU, UnitaryEulerProduct.eulerH hB hU, UnitaryEulerProduct.exists_fundamentalDomain_of_unramified hB hU⟩
end UnitaryWhittaker
end
end
