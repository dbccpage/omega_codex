import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.CharacterProjections
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (C : Subgroup G) [CompactSpace C]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (l : G → L)
def TranslatedKernelAverage (c : G → ℂ) (g : G) (u : L → ℂ) : L → ℂ := fun x => ∫ κ : C, c ((κ : G)⁻¹ * g) * u (x * l κ) ∂hC C
def WeightedCompactAverage (χ : G → ℂ) (u : L → ℂ) : L → ℂ := fun x => ∫ κ : C, χ (κ : G)⁻¹ * u (x * l κ) ∂hC C
variable {l} (hl : Continuous fun κ : C => l κ) (hm : ∀ κ ∈ C, ∀ κ' ∈ C, l (κ * κ') = l κ * l κ')
include hm in
theorem l_inv {κ : G} (hκ : κ ∈ C) : l κ⁻¹ = (l κ)⁻¹ := by
  have h1 : l 1 = 1 := by
    have := hm 1 C.one_mem 1 C.one_mem
    rw [one_mul] at this
    exact left_eq_mul.1 this |>.symm ▸ rfl
  have := hm κ⁻¹ (C.inv_mem hκ) κ hκ
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm
include hl in
theorem ci {c : G → ℂ} (hc : Continuous c) (g : G) {u : L → ℂ} (hu : Continuous u) (x : L) :
    Continuous fun κ : C => c ((κ : G)⁻¹ * g) * u (x * l κ) :=
  (hc.comp (continuous_subtype_val.inv.mul continuous_const)).mul (hu.comp (continuous_const.mul hl))
include hm in
theorem Qi_mul_left_eq_rt (c : G → ℂ) (g : G) (u : L → ℂ) {κ₀ : G} (h₀ : κ₀ ∈ C) :
    TranslatedKernelAverage C l c (κ₀ * g) u = rt (l κ₀) (TranslatedKernelAverage C l c g u) := by
  funext x
  have := hC_left C (fun κ : C => c ((κ : G)⁻¹ * g) * u (x * l κ₀ * l κ)) (⟨κ₀, h₀⟩ : C)⁻¹
  show (∫ κ : C, c ((κ : G)⁻¹ * (κ₀ * g)) * u (x * l κ) ∂hC C) =
    ∫ κ : C, c ((κ : G)⁻¹ * g) * u (x * l κ₀ * l κ) ∂hC C
  rw [← this]
  congr 1; funext κ
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  rw [hm _ (C.inv_mem h₀) _ κ.2, l_inv C hm h₀, mul_assoc x, mul_inv_cancel_left, mul_assoc]
end InducedModule.AveragingAwayFromPlace
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (C : Subgroup G) [CompactSpace C]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] {l : G → L} (hl : Continuous fun κ : C => l κ)
include hl
theorem Qi_eq_sum_smul_Bop {c : G → ℂ} {g : G} {u : L → ℂ} (s : Finset (G × (G → ℂ)))
    (hs : rt g c = ∑ t ∈ s, rt g c t.1 • t.2) (hs2 : ∀ t ∈ s, Continuous t.2) (hu : Continuous u) :
    TranslatedKernelAverage C l c g u = ∑ t ∈ s, c (t.1 * g) • WeightedCompactAverage C l t.2 u := by
  funext x
  have e : ∀ κ : C, c ((κ : G)⁻¹ * g) = ∑ t ∈ s, c (t.1 * g) * t.2 (κ : G)⁻¹ := fun κ => by
    have := congrFun hs (κ : G)⁻¹
    simpa [rt] using this
  simp only [TranslatedKernelAverage, e, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WeightedCompactAverage]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_const_mul]
    congr 1; funext κ; ring
  · intro t ht
    exact hC_int C ((continuous_const.mul ((hs2 t ht).comp continuous_subtype_val.inv)).mul
      (hu.comp (continuous_const.mul hl)))
theorem eq_sum_Qi_of_forall_mem {ι : Type} (S : Finset ι) (cs : ι → G → ℂ) (U : ι → L → ℂ) (hc : ∀ a ∈ S, Continuous (cs a))
    (hU : ∀ a ∈ S, Continuous (U a)) (F : L → ℂ) (g : G)
    (hF : ∀ κ ∈ C, ∀ x, F x = ∑ a ∈ S, cs a (κ⁻¹ * g) * U a (x * l κ)) :
    F = ∑ a ∈ S, TranslatedKernelAverage C l (cs a) g (U a) := by
  funext x
  have := hC_prob C
  have e1 : F x = ∫ _κ : C, F x ∂hC C := by simp
  rw [e1, Finset.sum_apply]
  simp only [TranslatedKernelAverage]
  rw [← integral_finsetSum]
  · congr 1; funext κ
    exact hF κ κ.2 x
  · intro a ha
    exact hC_int C (ci C hl (hc a ha) g (hU a ha) x)
theorem Bop_mem (V : Submodule ℂ (L → ℂ)) (S : Set L) (hS : ∀ κ : C, l κ ∈ S) {u : L → ℂ} (hu : Continuous u)
    (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite S u) (hV : ∀ y ∈ S, rt y u ∈ V) {χ : G → ℂ} (hχ : Continuous χ) :
    WeightedCompactAverage C l χ u ∈ V ∧ ∀ T : (L → ℂ) →ₗ[ℂ] (L → ℂ),
      T (WeightedCompactAverage C l χ u) = fun x => ∫ κ : C, χ (κ : G)⁻¹ * T (rt (l κ) u) x ∂hC C := by
  let W := Submodule.span ℂ ((fun k => rt k u) '' S)
  have : FiniteDimensional ℂ W := hf
  have := hC_prob C
  have h (X' : Type) := LocalHarmonicAnalysis.Lr.P.avg (X' := X') (hC C) W (fun κ : C => χ (κ : G)⁻¹ • rt (l κ) u)
    (fun κ => W.smul_mem _ (Submodule.subset_span ⟨l κ, hS κ, rfl⟩))
    (fun x => by
      show Continuous fun κ : C => χ (κ : G)⁻¹ * u (x * l κ)
      exact (hχ.comp continuous_subtype_val.inv).mul (hu.comp (continuous_const.mul hl)))
  have e : WeightedCompactAverage C l χ u = fun x => ∫ κ : C, (χ (κ : G)⁻¹ • rt (l κ) u) x ∂hC C := rfl
  have hW : W ≤ V := Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hV y hy)
  refine ⟨e ▸ hW (h Unit).1, fun T => ?_⟩
  funext x
  rw [e, (h L).2 T x]
  simp
omit hl in
theorem Bop_add (χ : G → ℂ) (hχ : Continuous χ) (hl : Continuous fun κ : C => l κ) {u u' : L → ℂ}
    (hu : Continuous u) (hu' : Continuous u') : WeightedCompactAverage C l χ (u + u') = WeightedCompactAverage C l χ u + WeightedCompactAverage C l χ u' := by
  funext x
  have c (u : L → ℂ) (hu : Continuous u) : Continuous fun κ : C => χ (κ : G)⁻¹ * u (x * l κ) :=
    (hχ.comp continuous_subtype_val.inv).mul (hu.comp (continuous_const.mul hl))
  simp only [WeightedCompactAverage, Pi.add_apply, mul_add]
  exact integral_add (hC_int C (c u hu)) (hC_int C (c u' hu'))
omit hl in
theorem Bop_smul (χ : G → ℂ) (u : L → ℂ) (z : ℂ) : WeightedCompactAverage C l χ (z • u) = z • WeightedCompactAverage C l χ u := by
  funext x
  simp only [WeightedCompactAverage, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z]
  exact integral_const_mul _ _
end InducedModule.AveragingAwayFromPlace
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {A : Type} [CommRing A] [TopologicalSpace A]
  (J : ∀ n, GL (Fin n) A →* GK K n) (R : ∀ n, GK K n →* GL (Fin n) A)
def CompactLeviSubgroup (hG : Grp) : Subgroup (GK K (∑ i, m i)) where
  carrier := {κ | κ ∈ StandardMaximalCompactAdelic K _ ∧ R _ κ = 1 ∧ ∃ y : AdelicLevi K m, HasAdelicLeviComponent κ y}
  mul_mem' := by
    rintro a b ⟨ha, ha', y, hy⟩ ⟨hb, hb', y', hy'⟩
    exact ⟨(StandardMaximalCompactAdelic K _).mul_mem ha hb, by rw [map_mul, ha', hb', one_mul], y * y',
      (hG K r m).2.2.2.2.2.2.1 _ _ _ _ hy hy'⟩
  one_mem' := ⟨(StandardMaximalCompactAdelic K _).one_mem, map_one _, 1, by
    have := (hG K r m).2.1 1; rwa [(hG K r m).2.2.2.1] at this⟩
  inv_mem' := by
    rintro a ⟨ha, ha', y, hy⟩
    exact ⟨(StandardMaximalCompactAdelic K _).inv_mem ha, by rw [map_inv, ha', inv_one], y⁻¹, ((hG K r m).2.2.2.2.2.2.2.1 _ _ hy).1⟩
theorem Cs_cpt [T2Space A] (hG : Grp) (hR : ∀ n, Continuous (R n)) : IsCompact (((CompactLeviSubgroup (m := m) R hG : Subgroup (GK K (∑ i, m i)))) : Set (GK K (∑ i, m i))) := by
  have e : (((CompactLeviSubgroup (m := m) R hG : Subgroup (GK K (∑ i, m i)))) : Set (GK K (∑ i, m i))) =
      (StandardMaximalCompactAdelic K (∑ i, m i) : Set (GK K (∑ i, m i))) ∩ ({κ | R _ κ = 1} ∩ {p | ∃ y : AdelicLevi K m, HasAdelicLeviComponent p y}) := Set.ext fun _ => Iff.rfl
  rw [e]
  exact ((hG K r m).2.2.2.2.2.2.2.2.2.2.2.2 _).inter_right
    ((isClosed_eq (hR _) continuous_const).inter (hG K r m).2.2.2.2.2.2.2.2.2.2.1)
section lev
variable (hG : Grp) {l : GK K (∑ i, m i) → AdelicLevi K m} (hl1 : ContinuousOn l {p | ∃ y, HasAdelicLeviComponent p y})
  (hl2 : ∀ p y, HasAdelicLeviComponent p y → l p = y)
include hl2
theorem l_lev {κ : GK K _} (h : κ ∈ CompactLeviSubgroup R hG) : HasAdelicLeviComponent κ (l κ) := by
  obtain ⟨y, hy⟩ := h.2.2; rwa [hl2 _ _ hy]
theorem l_mul {κ κ' : GK K _} (h : κ ∈ CompactLeviSubgroup R hG) (h' : κ' ∈ CompactLeviSubgroup R hG) : l (κ * κ') = l κ * l κ' :=
  hl2 _ _ ((hG K r m).2.2.2.2.2.2.1 _ _ _ _ (l_lev R hG hl2 h) (l_lev R hG hl2 h'))
theorem levi_mem_maximalCompact_and_modulus_eq_one {κ : GK K _} (h : κ ∈ CompactLeviSubgroup R hG) : (∀ i, l κ i ∈ StandardMaximalCompactAdelic K _) ∧ dlt (l κ) = 1 :=
  ((hG K r m).2.2.2.2.2.2.2.1 _ _ (l_lev R hG hl2 h)).2.2 h.1
include hl1 in
theorem l_cont : Continuous fun κ : CompactLeviSubgroup (m := m) R hG => l (κ : GK K (∑ i, m i)) :=
  hl1.comp_continuous continuous_subtype_val fun κ => κ.2.2.2
theorem l_R (hP : ∀ p (y : AdelicLevi K m), HasAdelicLeviComponent p y → HasLeviBlocks (R _ p) fun i => R _ (y i)) {κ : GK K _} (h : κ ∈ CompactLeviSubgroup R hG)
    (i : Fin r) : R _ (l κ i) = 1 := by
  have := (hP _ _ (l_lev R hG hl2 h)).2 i
  rw [h.2.1] at this
  refine Units.ext (Matrix.ext fun a b => ?_)
  have := this a b
  simp only [Units.val_one, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq,
    true_and] at this
  rw [← this, Units.val_one, Matrix.one_apply]
end lev
end InducedModule.AveragingAwayFromPlace
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {A : Type} [CommRing A] [TopologicalSpace A]
  (J : ∀ n, GL (Fin n) A →* GK K n) (R : ∀ n, GK K n →* GL (Fin n) A)
  (hG : Grp) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
  {l : GK K (∑ i, m i) → AdelicLevi K m} (hl2 : ∀ p y, HasAdelicLeviComponent p y → l p = y)
include hl2 hI h in
theorem slc_rt_eq_rt_slc_rt_inv_mul {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) (k : GK K _) {κ : GK K _} (hκ : κ ∈ CompactLeviSubgroup R hG) :
    slc (rt k f) = rt (l κ) (slc (rt (κ⁻¹ * k) f)) := by
  funext y
  have hL := l_lev R hG hl2 hκ
  have hy : HasAdelicLeviComponent (adelicBlockDiagonal₂ y * κ) (y * l κ) := (hG K r m).2.2.2.2.2.2.1 _ _ _ _ ((hG K r m).2.1 y) hL
  have e := (hI K r m h π).2.2.1 f hf _ _ hy (κ⁻¹ * k)
  rw [mul_assoc, mul_inv_cancel_left] at e
  have hd := ((hG K r m).2.2.1 y (l κ)).2.1
  have hd1 := (levi_mem_maximalCompact_and_modulus_eq_one R hG hl2 hκ).2
  simp only [slc, LinearMap.coe_mk, AddHom.coe_mk, rt]
  rw [e, hd, hd1, mul_one]
def cf (f : Fa K (∑ i, m i)) (t : GK K (∑ i, m i)) : Fa K (∑ i, m i) := fun g => f (t * (g * (J _ (R _ g))⁻¹))
theorem rightTranslate_sum_smul {ι : Type} (S : Finset ι) (z : ι → ℂ) (φ : ι → Fa K (∑ i, m i)) (g : GK K _) :
    rt g (∑ a ∈ S, z a • φ a) = ∑ a ∈ S, z a • rt g (φ a) := by
  funext x; simp [rt, Finset.sum_apply]
theorem slc_rt_inv_mul_eq_sum (hsec : ∀ a, R (∑ i, m i) (J _ a) = a) (hcom : ∀ a g, R (∑ i, m i) g = 1 → J _ a * g = g * J _ a)
    {f : Fa K (∑ i, m i)} (s : Finset (GK K (∑ i, m i) × Fa K (∑ i, m i)))
    (hs : ∀ k' ∈ StandardMaximalCompactAdelic K (∑ i, m i), rt k' f = ∑ t ∈ s, rt k' f t.1 • t.2) (hJ : ∀ k ∈ StandardMaximalCompactAdelic K (∑ i, m i), J _ (R (∑ i, m i) k) ∈ StandardMaximalCompactAdelic K (∑ i, m i))
    {k : GK K (∑ i, m i)} (hk : k ∈ StandardMaximalCompactAdelic K (∑ i, m i)) {κ : GK K (∑ i, m i)} (hκ : κ ∈ CompactLeviSubgroup R hG) :
    slc (rt (κ⁻¹ * k) f) = ∑ t ∈ s, cf J R f t.1 (κ⁻¹ * k) • slc (rt (J _ (R (∑ i, m i) k)) t.2) := by
  set k' := κ⁻¹ * k * (J _ (R (∑ i, m i) k))⁻¹ with hk'
  have hR : R (∑ i, m i) k' = 1 := by rw [hk', map_mul, map_mul, map_inv, map_inv, hκ.2.1, hsec]; group
  have e1 : κ⁻¹ * k = J _ (R (∑ i, m i) k) * k' := by rw [hcom _ _ hR, hk', inv_mul_cancel_right]
  have hk'K : k' ∈ StandardMaximalCompactAdelic K (∑ i, m i) := (StandardMaximalCompactAdelic K _).mul_mem ((StandardMaximalCompactAdelic K _).mul_mem ((StandardMaximalCompactAdelic K _).inv_mem hκ.1) hk)
    ((StandardMaximalCompactAdelic K _).inv_mem (hJ k hk))
  have e2 : rt (κ⁻¹ * k) f = ∑ t ∈ s, f (t.1 * k') • rt (J _ (R (∑ i, m i) k)) t.2 := by
    rw [e1, ← rightTranslate_mul₅, hs k' hk'K, rightTranslate_sum_smul]; rfl
  have e3 (t : GK K (∑ i, m i)) : cf J R f t (κ⁻¹ * k) = f (t * k') := by
    simp only [cf, hk', map_mul, map_inv, hκ.2.1, inv_one, one_mul, mul_assoc]
  rw [e2, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, e3]
end InducedModule.AveragingAwayFromPlace
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {A : Type} [CommRing A] [TopologicalSpace A]
  (R : ∀ n, GK K n →* GL (Fin n) A) (hG : Grp) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
  {l : GK K (∑ i, m i) → AdelicLevi K m} [CompactSpace (CompactLeviSubgroup (m := m) R hG)]
  (hl : Continuous fun κ : CompactLeviSubgroup (m := m) R hG => l (κ : GK K (∑ i, m i))) {χ : Fa K (∑ i, m i)} (hχ : Continuous χ)
include hl hχ hI h
theorem exists_linear_weightedCompactAverage : ∃ B : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m, ∀ u ∈ finiteVectorTensor π, B u = WeightedCompactAverage (CompactLeviSubgroup R hG) l χ u := by
  let g : finiteVectorTensor π →ₗ[ℂ] AdelicLeviFunction K m :=
    { toFun := fun u => WeightedCompactAverage (CompactLeviSubgroup R hG) l χ u
      map_add' := fun u v => Bop_add _ χ hχ hl ((hI K r m h π).2.2.2.2.2 _ u.2).1 ((hI K r m h π).2.2.2.2.2 _ v.2).1
      map_smul' := fun z u => Bop_smul _ χ (u : AdelicLeviFunction K m) z }
  obtain ⟨B, hB⟩ := LinearMap.exists_extend g
  exact ⟨B, fun u hu => LinearMap.congr_fun hB ⟨u, hu⟩⟩
theorem bic_of_eq_Bop (hP : ∀ p (y : AdelicLevi K m), HasAdelicLeviComponent p y → HasLeviBlocks (R _ p) fun i => R _ (y i))
    (hl2 : ∀ p y, HasAdelicLeviComponent p y → l p = y) {B : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m}
    (hB : ∀ u ∈ finiteVectorTensor π, B u = WeightedCompactAverage (CompactLeviSubgroup R hG) l χ u) : Bic π R B := by
  have hI6 := (hI K r m h π).2.2.2.2.2
  have hS : ∀ κ : CompactLeviSubgroup (m := m) R hG, l κ ∈ {y : AdelicLevi K m | ∀ i, y i ∈ StandardMaximalCompactAdelic K _} := fun κ => (levi_mem_maximalCompact_and_modulus_eq_one R hG hl2 κ.2).1
  have hm (u) (hu : u ∈ finiteVectorTensor π) := Bop_mem (CompactLeviSubgroup R hG) hl (finiteVectorTensor π) _ hS (hI6 u hu).1 (hI6 u hu).2.1
    (fun y hy => (hI6 u hu).2.2 y fun i => Or.inl (hy i)) hχ
  refine ⟨fun u hu => by rw [hB u hu]; exact (hm u hu).1, fun D hD u hu => ?_⟩
  rw [hB _ (hD u hu).1, hB u hu, (hm u hu).2 D]
  funext x
  simp only [WeightedCompactAverage]
  congr 1; funext κ
  rw [(hD u hu).2 (l κ) (fun i => ⟨(levi_mem_maximalCompact_and_modulus_eq_one R hG hl2 κ.2).1 i, l_R R hG hl2 hP κ.2 i⟩)]
  rfl
end InducedModule.AveragingAwayFromPlace
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {A : Type} [CommRing A] [TopologicalSpace A]
  (J : ∀ n, GL (Fin n) A →* GK K n) (R : ∀ n, GK K n →* GL (Fin n) A) (hG : Grp) (hF : SmoothKFiniteClosure₂) (hI : InducedModuleBasicProperties)
  (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
  {l : GK K (∑ i, m i) → AdelicLevi K m} [CompactSpace (CompactLeviSubgroup (m := m) R hG)]
  (hl : Continuous fun κ : CompactLeviSubgroup (m := m) R hG => l (κ : GK K (∑ i, m i))) (hl2 : ∀ p y, HasAdelicLeviComponent p y → l p = y)
include hl hl2 hF hI h
theorem kern_of {c : Fa K (∑ i, m i)} (hc : Fin' c) (hcJ : ∀ g a, c (g * J _ a) = c g)
    (s : Finset (GK K (∑ i, m i) × Fa K (∑ i, m i)))
    (hs : ∀ g ∈ StandardMaximalCompactAdelic K (∑ i, m i), rt g c = ∑ t ∈ s, rt g c t.1 • t.2) (hs2 : ∀ t ∈ s, Continuous t.2)
    (B : GK K (∑ i, m i) × Fa K (∑ i, m i) → (AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m))
    (hB : ∀ t ∈ s, ∀ u ∈ finiteVectorTensor π, B t u = WeightedCompactAverage (CompactLeviSubgroup R hG) l t.2 u) (hBic : ∀ t ∈ s, Bic π R (B t)) :
    Kern π J R (fun g => ∑ t ∈ s, c (t.1 * g) • B t) := by
  have hI6 := (hI K r m h π).2.2.2.2.2
  refine ⟨⟨s.card, fun b g => c ((s.equivFin.symm b).1.1 * g), fun b => B (s.equivFin.symm b).1,
    fun b => ⟨((hF K _).2.2.1 c hc).2.2.1 _, fun g a => by
      show c (_ * (g * _)) = c (_ * g); rw [← mul_assoc]; exact hcJ _ a,
      hBic _ (s.equivFin.symm b).2⟩, fun g => ?_⟩, ?_⟩
  · show ∑ t ∈ s, c (t.1 * g) • B t = ∑ b, c ((s.equivFin.symm b).1.1 * g) • B (s.equivFin.symm b).1
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp s.equivFin.symm]
  · intro κ hκ y hy hR k hk u hu
    have hC : κ ∈ CompactLeviSubgroup R hG := ⟨hκ, hR, y, hy⟩
    have hyl : l κ = y := hl2 _ _ hy
    have e (g) (hg : g ∈ StandardMaximalCompactAdelic K (∑ i, m i)) : (∑ t ∈ s, c (t.1 * g) • B t) u = TranslatedKernelAverage (CompactLeviSubgroup R hG) l c g u := by
      rw [Qi_eq_sum_smul_Bop (CompactLeviSubgroup R hG) hl s (hs g hg) hs2 (hI6 u hu).1, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [LinearMap.smul_apply, hB t ht u hu]
    show (∑ t ∈ s, c (t.1 * (κ * k)) • B t) u = rt y ((∑ t ∈ s, c (t.1 * k) • B t) u)
    rw [e _ ((StandardMaximalCompactAdelic K _).mul_mem hκ hk), e k hk,
      Qi_mul_left_eq_rt (CompactLeviSubgroup R hG) (fun a ha b hb => l_mul R hG hl2 ha hb) c k u hC, hyl]
end InducedModule.AveragingAwayFromPlace
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
theorem proj : Proj := by
  intro H _ _ _ _ C I hC hI f hf
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  obtain ⟨χ, hχ, hk, he⟩ := AveragingAwayFromPlace.exists_chi C (hI f hf).1 (hI f hf).2.1
  obtain ⟨e, he'⟩ := AveragingAwayFromPlace.eX C I (fun φ hφ => (hI φ hφ).1) hχ
  have g := AveragingAwayFromPlace.eGood C I hI hχ hk e he'
  exact ⟨e, by rw [he' f hf, he], g.1, g.2.1, g.2.2⟩
end InducedModule
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
open AveragingAwayFromPlace
theorem averagingImplication_holds : AveragingImplication := by
  intro hG hF hI K _ _ r m h π A _ _ _ J R C hP f hf
  have hI0 := hI K r m h π
  have hfF : Fin' f := ((hI0.1 f).1 hf).1
  obtain ⟨l, hl1, hl2⟩ := (hG K r m).2.2.2.2.2.2.2.2.2.2.2.1
  have : CompactSpace (CompactLeviSubgroup (m := m) R hG) := isCompact_iff_compactSpace.1 (Cs_cpt R hG hP.cR)
  have hl := l_cont R hG hl1 hl2
  have : FiniteDimensional ℂ (Tr (StandardMaximalCompactAdelic K (∑ i, m i)) f) := ((hF K _).2.2.1 f hfF).2.1
  obtain ⟨s, hs1, hs2⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.interp (Tr (StandardMaximalCompactAdelic K (∑ i, m i)) f)
  have hs' : ∀ k' ∈ StandardMaximalCompactAdelic K (∑ i, m i), rt k' f = ∑ t ∈ s, rt k' f t.1 • t.2 := fun k' hk' => hs2 _ (rt_mem_Tr_of_mem _ f hk')
  have hsI : ∀ t ∈ s, t.2 ∈ globalInducedModule π := fun t ht =>
    Tr_le (StandardMaximalCompactAdelic K _) (globalInducedModule π) (fun c hc => (hI0.2.1 f hf c hc).1) (hs1 t ht)
  have hct (t : GK K (∑ i, m i) × Fa K (∑ i, m i)) : Fin' (cf J R f t.1) :=
    hP.fin _ _ (((hF K _).2.2.1 f hfF).2.2.1 t.1)
  have hcc (t : GK K (∑ i, m i) × Fa K (∑ i, m i)) : Continuous (cf J R f t.1) := ((hF K _).2.2.1 _ (hct t)).1
  have hcJ (t : GK K (∑ i, m i) × Fa K (∑ i, m i)) g a : cf J R f t.1 (g * J _ a) = cf J R f t.1 g := by
    simp [cf, map_mul, hP.sec, _root_.mul_inv_rev, mul_assoc]
  have ex : ∀ t : GK K (∑ i, m i) × Fa K (∑ i, m i), ∃ s' : Finset (GK K (∑ i, m i) × Fa K (∑ i, m i)),
      (∀ t' ∈ s', t'.2 ∈ Tr (StandardMaximalCompactAdelic K _) (cf J R f t.1)) ∧ ∀ w ∈ Tr (StandardMaximalCompactAdelic K _) (cf J R f t.1), w = ∑ t' ∈ s', w t'.1 • t'.2 :=
    fun t => by
      have : FiniteDimensional ℂ (Tr (StandardMaximalCompactAdelic K (∑ i, m i)) (cf J R f t.1)) := ((hF K _).2.2.1 _ (hct t)).2.1
      exact AutomorphicRepresentationsGL.BadulescuRenardClassification.interp _
  choose S hS1 hS2 using ex
  have hSc (t) : ∀ t' ∈ S t, Continuous t'.2 := fun t' ht' => Tr_cont _ (hcc t) (hS1 t t' ht')
  have exB : ∀ t' : GK K (∑ i, m i) × Fa K (∑ i, m i), ∃ B : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m,
      Continuous t'.2 → ∀ u ∈ finiteVectorTensor π, B u = WeightedCompactAverage (CompactLeviSubgroup R hG) l t'.2 u := fun t' => by
    by_cases hc : Continuous t'.2
    · obtain ⟨B, hB⟩ := exists_linear_weightedCompactAverage R hG hI h π hl hc
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h' => absurd h' hc⟩
  choose Bx hBx using exB
  have hI6 := hI0.2.2.2.2.2
  have hJ : ∀ k ∈ StandardMaximalCompactAdelic K (∑ i, m i), J _ (R (∑ i, m i) k) ∈ StandardMaximalCompactAdelic K (∑ i, m i) := fun k hk => hP.kJ _ _ (hP.kR _ _ hk)
  refine ⟨s.card, fun a => (s.equivFin.symm a).1.2,
    fun a g => ∑ t' ∈ S (s.equivFin.symm a).1, cf J R f (s.equivFin.symm a).1.1 (t'.1 * g) • Bx t',
    fun a => ⟨hsI _ (s.equivFin.symm a).2, ?_⟩, fun k hk => ?_⟩
  · exact kern_of J R hG hF hI h π hl hl2 (hct _) (hcJ _) (S (s.equivFin.symm a).1)
      (fun g hg => hS2 _ _ (rt_mem_Tr_of_mem _ _ hg)) (hSc _) Bx (fun t' ht' => hBx t' (hSc _ t' ht'))
      (fun t' ht' => bic_of_eq_Bop R hG hI h π hl (hSc _ t' ht') (hP.levR r m) hl2 (hBx t' (hSc _ t' ht')))
  · have hU (t) (ht : t ∈ s) : slc (rt (J _ (R (∑ i, m i) k)) t.2) ∈ finiteVectorTensor π :=
      (hI0.2.1 t.2 (hsI t ht) _ (hJ k hk)).2.1
    have step1 : slc (rt k f) = ∑ t ∈ s, TranslatedKernelAverage (CompactLeviSubgroup R hG) l (cf J R f t.1) k (slc (rt (J _ (R _ k)) t.2)) :=
      eq_sum_Qi_of_forall_mem (CompactLeviSubgroup R hG) hl s (fun t => cf J R f t.1) (fun t => slc (rt (J _ (R _ k)) t.2)) (fun t _ => hcc t)
        (fun t ht => (hI6 _ (hU t ht)).1) _ k (fun κ hκ x => by
          rw [slc_rt_eq_rt_slc_rt_inv_mul R hG hI h π hl2 hf k hκ]
          show slc (rt (κ⁻¹ * k) f) (x * l κ) = _
          rw [slc_rt_inv_mul_eq_sum J R hG (hP.sec _) (hP.commuteOfEqOne₂ _) s hs' hJ hk hκ, Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul])
    rw [step1, ← Finset.sum_coe_sort s, ← Equiv.sum_comp s.equivFin.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Qi_eq_sum_smul_Bop (CompactLeviSubgroup R hG) hl (S (s.equivFin.symm a).1) (hS2 _ _ (rt_mem_Tr_of_mem _ _ hk)) (hSc _)
      (hI6 _ (hU _ (s.equivFin.symm a).2)).1]
    show _ = (∑ t' ∈ S (s.equivFin.symm a).1, cf J R f (s.equivFin.symm a).1.1 (t'.1 * k) • Bx t')
      (slc (rt (J _ (R _ k)) (s.equivFin.symm a).1.2))
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    rw [LinearMap.smul_apply, hBx t' (hSc _ t' ht') _ (hU _ (s.equivFin.symm a).2)]
end InducedModule
end
end
