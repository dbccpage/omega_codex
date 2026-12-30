import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.IsotypicModules
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SmoothRepresentations
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.Jac (Inv sub quo)
open SymplecticTransfer.LB (fx)
section gen
variable {H Y : Type} [Group H] [AddCommGroup Y] [Module ℂ Y]
def rightRegularFunctionRep₂ (H Y : Type) [Group H] [AddCommGroup Y] [Module ℂ Y] : Representation ℂ H (H → Y) where
  toFun g := SymplecticTransfer.rtL g
  map_one' := LinearMap.ext fun f => funext fun x => show f (x * 1) = f x by rw [mul_one]
  map_mul' a b := LinearMap.ext fun f => funext fun x => show f (x * (a * b)) = f (x * a * b) by rw [mul_assoc]
theorem rightRegularFunctionRep_apply (g : H) (f : H → Y) : rightRegularFunctionRep₂ H Y g f = rt g f := rfl
end gen
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {β : SymplecticTransfer.Blocks n}
  {ρ : ∀ i, Rp (GLv (β.B i) v)}
theorem invariant_smoothInduction : Inv (rightRegularFunctionRep₂ (GLv (Fin n) v) _) (ParabolicInducedSpace β ρ 0) := fun g f hf => AutomorphicComparison.rightInvariant_parabolicInducedSpace β ρ 0 g f hf
theorem smoothInduction_le_smoothVectors : ParabolicInducedSpace β ρ 0 ≤ SmV (rightRegularFunctionRep₂ (GLv (Fin n) v) _) := fun f hf =>
  (AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f hf).mem_nhds (show rt 1 f = f from funext fun x => show f (x * 1) = f x by rw [mul_one])
theorem finiteDimensional_fixed_smoothInduction (hg : ∀ i, (ρ i).Good) (U : Subgroup (GLv (Fin n) v)) (hU : IsOpen (U : Set (GLv (Fin n) v))) :
    FiniteDimensional ℂ (fx (sub (rightRegularFunctionRep₂ (GLv (Fin n) v) _) (ParabolicInducedSpace β ρ 0) invariant_smoothInduction) U) := by
  obtain ⟨W, hW, hle⟩ := (AutomorphicRepresentationsGL.Ld.ind_adm (z := 0) hg).2 U hU
  exact Submodule.finiteDimensional_of_le (fun ξ hξ => hle ξ fun j hj => Subtype.ext (congrArg Subtype.val (hξ j hj)))
end InducedModule.IsotypicModuleQuotient
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent)
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.Jac (Inv sub quo)
open SymplecticTransfer.LB (fx)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem smV (hP : PlaceStructureHolds) {V₁ : Submodule ℂ (Fa K n)} (hV : ∀ f ∈ V₁, Fin' f) : V₁ ≤ SmV (localRightTranslationRep (n := n) v) := by
  intro f hf
  obtain ⟨U, hUo, hUf⟩ := (hV f hf).lev
  have hc : Continuous (fun g : GLv (Fin n) v => (finitePlaceEmbeddingGL v g).2) := continuous_snd.comp (((hP K).2 v).cJ n)
  have h1 : {g : GLv (Fin n) v | (finitePlaceEmbeddingGL v g).2 ∈ U} ∈ 𝓝 1 :=
    (hUo.preimage hc).mem_nhds (by simp only [Set.mem_preimage, map_one, Prod.snd_one]; exact U.one_mem)
  refine Filter.mem_of_superset h1 fun g hg => funext fun x => ?_
  show f (x * finitePlaceEmbeddingGL v g) = f x
  have e : finitePlaceEmbeddingGL v g = (1, (finitePlaceEmbeddingGL v g).2) := Prod.ext (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v g) rfl
  rw [e]; exact hUf _ hg x
theorem exJ {P : Type} [AddCommGroup P] [Module ℂ P] {σ : Representation ℂ (GLv (Fin n) v) P}
    {V₁ : Submodule ℂ (Fa K n)} (hsm : V₁ ≤ SmV (localRightTranslationRep (n := n) v)) {I : Submodule ℂ P} (hI : Inv σ I)
    (hfd : ∀ U : Subgroup (GLv (Fin n) v), IsOpen (U : Set (GLv (Fin n) v)) → FiniteDimensional ℂ (fx (sub σ I hI) U)) :
    ∀ f ∈ V₁, ∃ J : Subgroup (GLv (Fin n) v), IsCompact (J : Set (GLv (Fin n) v)) ∧ (∀ j ∈ J, localRightTranslationRep v j f = f) ∧
      FiniteDimensional ℂ (fx (sub σ I hI) J) := by
  intro f hf
  obtain ⟨m, -, hm⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.mem_iff.1 (hsm hf)
  exact ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m, SymplecticTransfer.principalCongruenceSubgroupGL_compact m, fun j hj => hm hj, hfd _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m)⟩
end InducedModule.IsotypicModuleQuotient
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent)
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.Jac (Inv sub quo)
namespace IsotypicModuleQuotient
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {h : ∀ i, 0 < m i}
  {π : ∀ i, Cusp K (Fin (m i))} {v : Pl K}
theorem cover (hSp : IsSpannedByFinitePlaceImages π h v) {V₁ : Submodule ℂ (Fa K (∑ i, m i))} (hV : V₁ ≤ globalInducedModule π) :
    ∀ f ∈ V₁, ∃ s, ∃ α : Fin s → (GLv (Fin (∑ i, m i)) v → ⨂[ℂ] i, (locR π h v i).Y) →ₗ[ℂ] Fa K (∑ i, m i),
      (∀ l g, ∀ F ∈ localInducedModule π h v, α l (rightRegularFunctionRep₂ _ _ g F) = localRightTranslationRep v g (α l F)) ∧ f ∈ PartialImageSum α (localInducedModule π h v) s := by
  intro f hf
  obtain ⟨s, c, g, e⟩ := Submodule.mem_span_set'.1 (hSp (hV hf))
  choose α hα using fun l => (g l).2
  refine ⟨s, α, fun l g' F hF => ((hα l).1 F hF).2 g', ?_⟩
  rw [← e]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem l.2 (hα l).2))
theorem quo_alpha (hSp : IsSpannedByFinitePlaceImages π h v) {V₀ : Submodule ℂ (Fa K (∑ i, m i))} (hlt : V₀ < globalInducedModule π) :
    ∃ α, IsFinitePlaceInducedMap π h v α ∧ ¬ (localInducedModule π h v).map α ≤ V₀ := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  exact hlt.not_ge (hSp.trans (Submodule.span_le.2 (by rintro φ ⟨α, hα, hφ⟩; exact hc α hα hφ)))
end IsotypicModuleQuotient
open IsotypicModuleQuotient in
theorem localFiniteImplication_holds : LocalFiniteImplication := by
  intro hF hP hI K _ _ r m h π v V₀ V₁ hSp hIrr hV
  have hFin : ∀ f ∈ V₁, Fin' f := fun f hf => (((hI K r m h π).1 f).1 (hV hf)).1
  have h0 : Inv (localRightTranslationRep v) V₀ := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hIrr.1 g a ha
  have h1 : Inv (localRightTranslationRep v) V₁ := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hIrr.2.1 g a ha
  have hsm1 := smV (v := v) hP hFin
  have hg : ∀ i, (locR π h v i).Good := fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalHarmonicAnalysis.locAll.1 K (m i) (π i) v).1.1
  have hsmS : ∀ φ ∈ V₁, RankinSelbergTheory.Sm φ := fun φ hφ => (hFin φ hφ).sm
  obtain ⟨N', hN, hirr, hsmo, A, hAI, hAinv, T, hTA, hTeq⟩ := master h0 h1 hIrr.2.2.1 hsm1 (invariant_smoothInduction (β := blks h) (ρ := locR π h v))
    (smoothInduction_le_smoothVectors (β := blks h) (ρ := locR π h v)) (exJ hsm1 invariant_smoothInduction (finiteDimensional_fixed_smoothInduction hg)) (dop_irreducible_of_irrS hIrr hsmS h0 h1) (dop_comm_of_inv h0 h1) (cover hSp hV)
  have := hirr.1
  obtain ⟨TL, hTL1, hTL2⟩ := lift_of h0 h1 hN
  refine ⟨⟨N', sub _ N' hN⟩, ⟨hsmo, hirr⟩, ⟨TL, hTL1, hTL2⟩, ⟨A, hAI, hAinv, T, hTA, hTeq⟩, fun hVe => ?_⟩
  obtain ⟨α, hα, hα0⟩ := quo_alpha hSp (hVe ▸ hIrr.2.2.1)
  obtain ⟨T', hT'⟩ := exists_equivariant_surjection_subquotient h0 h1 hN hirr (dop_irreducible_of_irrS hIrr hsmS h0 h1) (dop_comm_of_inv h0 h1) (invariant_smoothInduction (β := blks h) (ρ := locR π h v))
    (fun g F hF => (hα F hF).2 g) (by rw [hVe]; rintro _ ⟨F, hF, rfl⟩; exact (hα F hF).1) hα0
  exact ⟨T', hT'.1, hT'.2⟩
end InducedModule
end
end
