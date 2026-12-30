import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open AutomorphicComparison (Rp GLv)
namespace FiniteVectorMultiplicityOne
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem isCuspidalFunction_of_mem_cusp (π : Cusp K (Fin n)) {φ : Fa K n} (h : φ ∈ π.1) : IsCuspidalFunction φ := by
  obtain ⟨μ, D, -, -, hr⟩ := π.2.2
  intro g
  exact (hr.1.1 (Submodule.mem_map_of_mem ((AutomorphicRepresentationsGL.inv K (Fin n) π).1 g φ h))).2.2.2

theorem mod_of {φ : Fa K n} (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : Mod φ := by
  obtain ⟨B, hB⟩ := h.bd 0
  intro g
  exact ⟨B, 0, fun x => by simpa using RankinSelbergTheory.A1.RightDerivativesBounded.norm hB _⟩

theorem inf_real (w : RP K) (τ : K →+* ℂ) (hτ : InfinitePlace.mk τ = w.1) {ψ : Fa K n} {l : Multiset ℂ}
    (h : RamanujanSelberg.HasInfCharProductModel τ ψ l) : RamanujanSelberg.InfAt (jR w) ψ l := by
  obtain ⟨w, hw⟩ := w
  subst hτ
  rw [RamanujanSelberg.HasInfCharProductModel, dif_pos hw] at h
  exact h

theorem infAt_jC_of_infA (w : CP K) (τ : K →+* ℂ) (hτ : InfinitePlace.mk τ = w.1) (he : τ = w.1.embedding) {ψ : Fa K n}
    {l : Multiset ℂ} (h : RamanujanSelberg.HasInfCharProductModel τ ψ l) : RamanujanSelberg.InfAt (jC w) ψ l := by
  obtain ⟨w, hw⟩ := w
  subst hτ
  rw [RamanujanSelberg.HasInfCharProductModel, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_pos he] at h
  exact h

theorem inf_conj (w : CP K) (τ : K →+* ℂ) (hτ : InfinitePlace.mk τ = w.1) (he : τ ≠ w.1.embedding) {ψ : Fa K n}
    {l : Multiset ℂ} (h : RamanujanSelberg.HasInfCharProductModel τ ψ l) : RamanujanSelberg.InfAt ((jC w).comp (cj n)) ψ l := by
  obtain ⟨w, hw⟩ := w
  subst hτ
  rw [RamanujanSelberg.HasInfCharProductModel, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_neg he] at h
  exact h

theorem conj_ne (w : CP K) : ComplexEmbedding.conjugate w.1.embedding ≠ w.1.embedding := fun h =>
  (InfinitePlace.isComplex_iff.1 w.2) (ComplexEmbedding.isReal_iff.2 h)

theorem cap_mem {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) {U : Submodule ℂ (Fa K n)} {ψ : Fa K n} {l : Multiset ℂ}
    (hψ : ψ ∈ U) (h : RamanujanSelberg.InfAt j ψ l) (u : ℂ) : capelli j u ψ ∈ U := by
  have : capelli j u ψ = (l.map (u + ·)).prod • ψ := funext fun g => h.2.2 u g
  rw [this]
  exact U.smul_mem _ hψ

theorem zf {π : Cusp K (Fin n)} (hs : (fin π : Set (Fa K n)) = π.fin) {φ : Fa K n} (hφ : φ ∈ fin π) : IsCapelliFinite φ := by
  have key : ∀ ψ ∈ Submodule.span ℂ {φ}, ∀ τ, RamanujanSelberg.HasInfCharProductModel τ ψ (π.inf τ) := fun ψ hψ τ => by
    have h : ψ ∈ fin π := Submodule.span_le.2 (Set.singleton_subset_iff.2 hφ) hψ
    have h' : ψ ∈ π.fin := by rw [← hs]; exact h
    exact RamanujanSelberg.fin_inf K n π ψ h' τ
  unfold IsCapelliFinite AtI
  refine ⟨Submodule.span ℂ {φ}, inferInstance, Submodule.mem_span_singleton_self φ, fun w u ψ hψ => ?_,
    fun w => ⟨fun u ψ hψ => ?_, fun u ψ hψ => ?_⟩⟩
  · exact cap_mem _ hψ (inf_real w _ (InfinitePlace.mk_embedding _) (key ψ hψ _)) u
  · exact cap_mem _ hψ (infAt_jC_of_infA w _ (InfinitePlace.mk_embedding _) rfl (key ψ hψ w.1.embedding)) u
  · refine cap_mem _ hψ (inf_conj w (ComplexEmbedding.conjugate w.1.embedding) ?_ (conj_ne w) (key ψ hψ _)) u
    rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

theorem re_zero {s : ℂ} {c : ℂˣ} (h : (c : ℂ) = Complex.exp (s * (1 : ℝ))) (hn : ‖(c : ℂ)‖ = 1) : s.re = 0 := by
  rw [h, Complex.norm_exp] at hn
  simpa using hn

theorem unit_iff (hn : 0 < n) (π : Cusp K (Fin n)) (hs : (fin π : Set (Fa K n)) = π.fin) (hne : fin π ≠ ⊥) :
    π.Unitary ↔ HasUnitaryCentralCharacter (fin π) := by
  have sub : ∀ φ ∈ fin π, φ ∈ π.1 := fun φ h => by
    have h' : φ ∈ π.fin := by rw [← hs]; exact h
    exact h'.1
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have hg : φ g ≠ 0 := hg
  have eq : ∀ (s : ℂ) (c : ℂˣ), Cen π.1 s → φ (scA (aI 1) * g) = c * φ g → (c : ℂ) = Complex.exp (s * (1 : ℝ)) :=
    fun s c hc h => mul_right_cancel₀ hg (h.symm.trans (hc φ (sub φ hφ) 1 g))
  constructor
  · rintro ⟨s, hs0, hc⟩
    obtain ⟨om, hom, -⟩ := AutomorphicRepresentationsGL.cc K n π hn
    obtain ⟨r, hr⟩ := ((AutomorphicRepresentationsGL.heckeAbs K).2 om).1
    have e := eq s _ hc (hom φ (sub φ hφ) (aI 1) g)
    have h1 : ‖(om.χ (aI 1) : ℂ)‖ = 1 := by rw [e, Complex.norm_exp]; simp [hs0]
    rw [hr, ideleNorm_archimedeanScalar, ← Real.exp_mul, Real.exp_eq_one_iff] at h1
    have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
    have r0 : r = 0 := by simpa [d] using h1
    exact ⟨om, fun ψ hψ => hom ψ (sub ψ hψ), fun z => by rw [hr, r0, Real.rpow_zero]⟩
  · rintro ⟨oc, hcc, h1⟩
    obtain ⟨s, hc⟩ := π.2.1
    exact ⟨s, re_zero (eq s _ hc (hcc φ hφ (aI 1) g)) (h1 _), hc⟩

theorem cm_unit (h1 : U1) (h2 : U2) (h4 : U4) (hn : 0 < n) (π : Cusp K (Fin n)) (hu : π.Unitary) : CM (fin π) := by
  obtain ⟨hs, -, -, hfin, -⟩ := h1 K n hn π
  refine ⟨h4 h1 K n hn π, fun φ hφ => ?_⟩
  have h' : φ ∈ π.fin := by rw [← hs]; exact hφ
  have hsc := h2 K n hn π hu φ h'
  obtain ⟨hl, hk⟩ := (hfin φ h'.1).1 h'
  exact ⟨{ sm := hsc.sm, lev := hl, kf := hk, inv := ((AutomorphicRepresentationsGL.inv K (Fin n) π).2.2.1 φ h'.1).2, mod := mod_of hsc }, isCuspidalFunction_of_mem_cusp π h'.1⟩

end FiniteVectorMultiplicityOne

theorem m1 : M1 := by
  intro h1 h6 K _ _ n hn π π' T hT hi
  refine BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ K n π π' (Eventually.of_forall fun v => ?_)
  obtain ⟨j, hj0, hjf, hje⟩ := (h6 K n hn π).1 v
  have hL := LocalHarmonicAnalysis.locAll.1 K n π v
  have hL' := LocalHarmonicAnalysis.locAll.1 K n π' v
  have mem : ∀ y, j y ∈ fin π := fun y => Submodule.subset_span (hjf y)
  refine hL'.2.2.1 _ ⟨hL.1.1, T.comp j, ?_, fun y => (hi _ (mem y)).1, fun g y => ?_⟩
  · intro h
    refine hj0 (LinearMap.ext fun y => ?_)
    exact (hi _ (mem y)).2 (LinearMap.congr_fun h y)
  · have e : finitePlaceEmbeddingGL v g = ((1, (finitePlaceEmbeddingGL v g).2) : GK K n) := rfl
    rw [LinearMap.comp_apply, hje, LinearMap.comp_apply, e]
    exact (hT _ (mem y)).2.2 _

theorem u5 : U5 := by
  intro h1 h2 h4 hT K _ _ n hn π
  obtain ⟨hs, -, hne, -, htw⟩ := h1 K n hn π
  refine ⟨?_, fun φ hφ => FiniteVectorMultiplicityOne.zf hs hφ, FiniteVectorMultiplicityOne.unit_iff hn π hs hne⟩
  obtain ⟨x, hx⟩ := (AutomorphicRepresentationsGL.cusps K n π).2.2.2.2.2.2 hn
  have hc := FiniteVectorMultiplicityOne.cm_unit h1 h2 h4 hn _ hx
  rw [htw] at hc
  have := (hT K n hn (-x) (tw x (fin π))).1 hc
  rwa [(hT K n hn x (fin π)).2.1] at this

end AutomorphicRepComparison
