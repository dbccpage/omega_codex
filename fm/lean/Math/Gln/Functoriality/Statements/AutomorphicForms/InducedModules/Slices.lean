import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InducedModuleSlices
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open AutomorphicRepComparison.FiniteVectorStability (finiteUnder_add finiteUnder_smul finiteUnder_zero)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
section gen
variable {r : ℕ} {H : Fin r → Type}
def functionProductMultilinear (W : ∀ i, Submodule ℂ (H i → ℂ)) : MultilinearMap ℂ (fun i => W i) ((∀ i, H i) → ℂ) :=
  MultilinearMap.pi fun y => (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
    fun i => (LinearMap.proj (y i)).comp (W i).subtype
theorem functionProductMultilinear_apply (W : ∀ i, Submodule ℂ (H i → ℂ)) (w : ∀ i, W i) (y : ∀ i, H i) :
    functionProductMultilinear W w y = ∏ i, (w i : H i → ℂ) (y i) := by
  simp [functionProductMultilinear]
theorem fd_prods (W : ∀ i, Submodule ℂ (H i → ℂ)) (hW : ∀ i, FiniteDimensional ℂ (W i)) :
    FiniteDimensional ℂ (prods fun i => (W i : Set (H i → ℂ))) := by
  have hle : prods (fun i => (W i : Set (H i → ℂ))) ≤ LinearMap.range (PiTensorProduct.lift (functionProductMultilinear W)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨PiTensorProduct.tprod ℂ fun i => (⟨φ i, hφ i⟩ : W i), ?_⟩
    rw [PiTensorProduct.lift.tprod]
    funext y
    rw [functionProductMultilinear_apply]
  exact Submodule.finiteDimensional_of_le hle
theorem prods_cont [∀ i, TopologicalSpace (H i)] {V : ∀ i, Set (H i → ℂ)} (hc : ∀ i, ∀ φ ∈ V i, Continuous φ)
    {Φ : (∀ i, H i) → ℂ} (h : Φ ∈ prods V) : Continuous Φ := by
  unfold prods at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact continuous_finsetProd _ fun i _ => (hc i _ (hφ i)).comp (continuous_apply i)
  | zero => exact continuous_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a
variable [∀ i, Group (H i)]
theorem translate_mem_products {V : ∀ i, Set (H i → ℂ)} (y : ∀ i, H i) (hy : ∀ i, ∀ φ ∈ V i, rt (y i) φ ∈ V i)
    {Φ : (∀ i, H i) → ℂ} (h : Φ ∈ prods V) : rt y Φ ∈ prods V := by
  unfold prods at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => rt (y i) (φ i), fun i => hy i _ (hφ i), rfl⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
theorem finiteTranslates_pi_prod (S : ∀ i, Set (H i)) (φ : ∀ i, H i → ℂ) (hφ : ∀ i, IsRightTranslationFinite (S i) (φ i)) :
    IsRightTranslationFinite {y : ∀ i, H i | ∀ i, y i ∈ S i} fun y => ∏ i, φ i (y i) := by
  let W : ∀ i, Submodule ℂ (H i → ℂ) := fun i => Submodule.span ℂ ((fun k => rt k (φ i)) '' S i)
  have hfd := fd_prods W hφ
  refine Submodule.finiteDimensional_of_le (S₂ := prods fun i => (W i : Set (H i → ℂ))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.subset_span ⟨fun i => rt (k i) (φ i),
    fun i => Submodule.subset_span ⟨k i, hk i, rfl⟩, rfl⟩
theorem finiteTranslates_of_mem_products (S : ∀ i, Set (H i)) {V : ∀ i, Set (H i → ℂ)} (hV : ∀ i, ∀ φ ∈ V i, IsRightTranslationFinite (S i) φ)
    {Φ : (∀ i, H i) → ℂ} (h : Φ ∈ prods V) : IsRightTranslationFinite {y : ∀ i, H i | ∀ i, y i ∈ S i} Φ := by
  unfold prods at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact finiteTranslates_pi_prod S φ fun i => hV i _ (hφ i)
  | zero => exact finiteUnder_zero
  | add a b _ _ ha hb => exact finiteUnder_add ha hb
  | smul c a _ ha => exact finiteUnder_smul c ha
end gen
section fin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fin_fin (π : Cusp K (Fin n)) (hn : 0 < n) {φ : Fa K n} (h : φ ∈ π.fin) : Fin' φ :=
  ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K n hn π).1.2 φ (AutomorphicRepComparison.FiniteVectorStability.mem_fin.2 h)).1.toFin'
theorem translate_mem_cusp_finiteVectors (π : Cusp K (Fin n)) {y : GK K n} (hy : y ∈ StandardMaximalCompactAdelic K n ∨ y.1 = 1) {φ : Fa K n} (h : φ ∈ π.fin) :
    rt y φ ∈ π.fin := by
  have stb := AutomorphicRepComparison.FiniteVectorStability.isAdelicLieCompactSubmodule_finiteVectors π
  have h0 := AutomorphicRepComparison.FiniteVectorStability.mem_fin.2 h
  have h1 : rt ((1, y.2) : GK K n) φ ∈ AutomorphicRepComparison.fin π := (stb φ h0).2.2 y.2
  have hy1 : y.1 ∈ ArchimedeanMaximalCompactGL K n := by
    rcases hy with hy | hy
    · exact (mem_KA'.1 hy).1
    · rw [hy]; exact one_mem _
  have h2 := (stb _ h1).2.1 y.1 hy1
  have e : rt y φ = rt ((y.1, 1) : GK K n) (rt ((1, y.2) : GK K n) φ) := by
    funext g
    show φ (g * y) = φ (g * (y.1, 1) * (1, y.2))
    rw [mul_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [e]
  exact AutomorphicRepComparison.FiniteVectorStability.mem_fin.1 h2
end fin
end InducedModule.InducedModuleSlices
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InducedModuleSlices
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
theorem ind_zero (F : SmoothKFiniteClosure₂) : InIndI π 0 :=
  ⟨(F K _).2.1 0, fun k _ => ⟨0, Submodule.zero_mem _, fun p y _ => by simp⟩⟩
theorem ind_add (F : SmoothKFiniteClosure₂) {f g : Fa K (∑ i, m i)} (a : InIndI π f) (b : InIndI π g) : InIndI π (f + g) := by
  refine ⟨((F K _).1 f g a.1 b.1).1, fun k hk => ?_⟩
  obtain ⟨Φ, hΦ, e⟩ := a.2 k hk
  obtain ⟨Ψ, hΨ, e'⟩ := b.2 k hk
  refine ⟨Φ + Ψ, Submodule.add_mem _ hΦ hΨ, fun p y l => ?_⟩
  show f _ + g _ = _
  rw [e p y l, e' p y l, Pi.add_apply, mul_add]
theorem ind_smul (F : SmoothKFiniteClosure₂) (c : ℂ) {f : Fa K (∑ i, m i)} (a : InIndI π f) : InIndI π (c • f) := by
  have e0 : c • f = (fun _ => c) * f := by
    funext g; simp
  refine ⟨e0 ▸ ((F K _).1 _ f ((F K _).2.1 c) a.1).2, fun k hk => ?_⟩
  obtain ⟨Φ, hΦ, e⟩ := a.2 k hk
  refine ⟨c • Φ, Submodule.smul_mem _ c hΦ, fun p y l => ?_⟩
  show c * f _ = _ * (c * Φ y)
  rw [e p y l, mul_left_comm]
theorem mem_ind (F : SmoothKFiniteClosure₂) {f : Fa K (∑ i, m i)} : f ∈ globalInducedModule π ↔ InIndI π f := by
  constructor
  · intro h
    unfold globalInducedModule at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ind_zero F
    | add x y _ _ hx hy => exact ind_add F hx hy
    | smul a x _ hx => exact ind_smul F a hx
  · exact fun h => Submodule.subset_span h
theorem slc_rt_mem_tenS_and_apply_mul (G : Grp) {f : Fa K (∑ i, m i)} (hf : InIndI π f) {k : GK K _} (hk : k ∈ StandardMaximalCompactAdelic K _) :
    slc (rt k f) ∈ finiteVectorTensor π ∧ ∀ p y, HasAdelicLeviComponent p y → f (p * k) = dlt y * slc (rt k f) y := by
  obtain ⟨gM, gL, gMul, -⟩ := G K r m
  obtain ⟨Φ, hΦ, e⟩ := hf.2 k hk
  have key : slc (rt k f) = Φ := by
    funext y
    show (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y * k) = Φ y
    rw [e _ _ (gL y)]
    exact inv_mul_cancel_left₀ (gMul y y).2.2 _
  rw [key]
  exact ⟨hΦ, e⟩
theorem induced_translate_adelicCompact (F : SmoothKFiniteClosure₂) {f : Fa K (∑ i, m i)} (hf : InIndI π f) {k : GK K _} (hk : k ∈ StandardMaximalCompactAdelic K _) :
    InIndI π (rt k f) := by
  refine ⟨((F K _).2.2.1 f hf.1).2.2.2.1 k hk, fun k' hk' => ?_⟩
  obtain ⟨Φ, hΦ, e⟩ := hf.2 (k' * k) (mul_mem hk' hk)
  refine ⟨Φ, hΦ, fun p y l => ?_⟩
  show f (p * k' * k) = _
  rw [mul_assoc, e p y l]
theorem ind_left (G : Grp) {f : Fa K (∑ i, m i)} (hf : InIndI π f) {p : GK K _} {y : AdelicLevi K m} (l : HasAdelicLeviComponent p y) (g : GK K _) :
    f (p * g) = f (adelicBlockDiagonal₂ y * g) := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, gKA, iw, -⟩ := G K r m
  obtain ⟨p₀, y₀, k, hk, l₀, rfl⟩ := iw g
  obtain ⟨Φ, hΦ, e⟩ := hf.2 k hk
  rw [← mul_assoc, ← mul_assoc, e _ _ (pMul _ _ _ _ l l₀), e _ _ (pMul _ _ _ _ (gL y) l₀)]
theorem ind_eq_zero (G : Grp) {f : Fa K (∑ i, m i)} (hf : InIndI π f) (h : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = 0) : f = 0 := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, gKA, iw, -⟩ := G K r m
  funext g
  obtain ⟨p, y, k, hk, l, rfl⟩ := iw g
  rw [(slc_rt_mem_tenS_and_apply_mul G hf hk).2 p y l, h k hk]
  simp
theorem rt_mem_tenS {y : AdelicLevi K m} (hy : ∀ i, y i ∈ StandardMaximalCompactAdelic K _ ∨ (y i).1 = 1) {u : AdelicLeviFunction K m} (hu : u ∈ finiteVectorTensor π) : rt y u ∈ finiteVectorTensor π :=
  translate_mem_products y (fun i _ h => translate_mem_cusp_finiteVectors (π i) (hy i) h) hu
theorem continuous_and_finite_of_mem_finiteVectorTensor (F : SmoothKFiniteClosure₂) (h : ∀ i, 0 < m i) {u : AdelicLeviFunction K m} (hu : u ∈ finiteVectorTensor π) :
    Continuous u ∧ IsRightTranslationFinite {y : AdelicLevi K m | ∀ i, y i ∈ StandardMaximalCompactAdelic K _} u :=
  ⟨prods_cont (fun i φ hφ => ((F K _).2.2.1 φ (fin_fin (π i) (h i) hφ)).1) hu,
    finiteTranslates_of_mem_products (fun i => (StandardMaximalCompactAdelic K (m i) : Set (GK K (m i)))) (fun i _ hφ => hφ.2) hu⟩
theorem induced_translate_finiteAdelic (G : Grp) (F : SmoothKFiniteClosure₂) {f : Fa K (∑ i, m i)} (hf : InIndI π f) (g) : InIndI π (rt ((1, g) : GK K _) f) := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, gKA, iw, -⟩ := G K r m
  refine ⟨((F K _).2.2.1 f hf.1).2.2.2.2.1 g, fun k hk => ?_⟩
  obtain ⟨p, y, k₀, hk₀, l, e⟩ := iw ((1, k.2 * g) : GK K _)
  have t : ∀ (A : Type) [CommRing A], HasLeviBlocks (1 : GL (Fin (∑ i, m i)) A) (fun i => (1 : GL (Fin (m i)) A)) := fun A _ => by
    have := gM A 1
    rwa [map_one] at this
  let p' : GK K (∑ i, m i) := (1, p.2)
  let y' : AdelicLevi K m := fun i => (1, (y i).2)
  let k' : GK K (∑ i, m i) := (k.1, k₀.2)
  have l' : HasAdelicLeviComponent p' y' := ⟨fun w => t ℝ, fun w => t ℂ, l.2.2⟩
  have hk' : k' ∈ StandardMaximalCompactAdelic K _ := mem_KA'.2 ⟨(mem_KA'.1 hk).1, (mem_KA'.1 hk₀).2⟩
  have e' : k * ((1, g) : GK K _) = p' * k' :=
    Prod.ext (by simp [p', k']) (by simpa [p', k'] using congrArg Prod.snd e)
  obtain ⟨Φ, hΦ, eΦ⟩ := hf.2 k' hk'
  refine ⟨dlt y' • rt y' Φ, Submodule.smul_mem _ _ (rt_mem_tenS (fun i => Or.inr rfl) hΦ), fun q z lz => ?_⟩
  show f (q * k * (1, g)) = _
  rw [mul_assoc, e', ← mul_assoc, eΦ _ _ (pMul _ _ _ _ lz l')]
  show dlt (z * y') * Φ (z * y') = dlt z * (dlt y' * Φ (z * y'))
  rw [(gMul z y').2.1, mul_assoc]
end InducedModule.InducedModuleSlices
namespace InducedModule
open InducedModule.InducedModuleSlices
theorem asI0 : InducedBasicsOfKFiniteClosure := fun G F K _ _ r m h π =>
  ⟨fun _ => mem_ind F,
   fun f hf k hk => have a := (mem_ind F).1 hf
     ⟨(mem_ind F).2 (induced_translate_adelicCompact F a hk), slc_rt_mem_tenS_and_apply_mul G a hk⟩,
   fun f hf p y l g => ind_left G ((mem_ind F).1 hf) l g,
   fun f hf e => ind_eq_zero G ((mem_ind F).1 hf) e,
   fun f hf g => (mem_ind F).2 (induced_translate_finiteAdelic G F ((mem_ind F).1 hf) g),
   fun u hu => ⟨(continuous_and_finite_of_mem_finiteVectorTensor F h hu).1, (continuous_and_finite_of_mem_finiteVectorTensor F h hu).2, fun y hy => rt_mem_tenS hy hu⟩⟩
end InducedModule
end
end
