import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.InvariantForm
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.SpectralPairing
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.PeterssonProduct
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Dichotomy
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.IntegrationByParts
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StandardModule
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.SelbergRealPlace
section
open NumberField IsDedekindDomain Matrix Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
theorem finV : FinV := by
  intro K _ _ φ π B v hS ⟨ψ, hψ, hne⟩ hop
  obtain ⟨ρ, hg, ha, hsp⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).fin v
  obtain ⟨j, hjf, hji, y₀, hy₀⟩ : ∃ j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ ∃ y₀, B φ (j y₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => B φ x = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hψ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    exact hc j h1 h2 y
  have hj1 : ∀ y, j y ∈ π.1 := fun y => (hjf y).1
  have hφ : φ ∈ TranslateSpanSup₂ φ π :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨1, by funext g; simp [rt]⟩)
  have hjV : ∀ y, j y ∈ TranslateSpanSup₂ φ π := fun y => Submodule.mem_sup_right (hj1 y)
  have hj0 : j ≠ 0 := fun h => hy₀ (by simp [h])
  have hker : LinearMap.ker j = ⊥ := by
    refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 ?_
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [hji, hx]; funext g; rfl
    · exact LinearMap.ker_eq_top.1 h
  let P : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((B.comp j).flip.comp j).flip
  have hP : ∀ a b, P a b = B (j a) (j b) := fun _ _ => rfl
  let l : ρ.Y →ₗ⋆[ℂ] ℂ := (B φ).comp j
  have hlv : ∀ b, l b = B φ (j b) := fun _ => rfl
  have inv : ∀ g a b, P (ρ.π g a) (ρ.π g b) = P a b := fun g a b => by
    rw [hP, hP, hji, hji]; exact hS.inv _ _ (hjV a) _ (hj1 b)
  have pos : ∀ a, a ≠ 0 → P a a ≠ 0 := fun a ha0 h => by
    have h1 : j a ≠ 0 := fun h' => ha0 (LinearMap.ker_eq_bot.1 hker (by simpa using h'))
    have := hS.pos _ (hj1 a) h1
    rw [← hP, h] at this
    simp at this
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := v) (ι := Fin 2) (hop.mem_nhds (by funext g; simp [rt]))
  have hl : ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin 2) m, ∀ x, l (ρ.π k x) = l x := fun k hk x => by
    have h1 : rt (finitePlaceEmbeddingGL v k) φ = φ := hm k hk
    have h2 := hS.inv (finitePlaceEmbeddingGL v k) φ hφ _ (hj1 x)
    rw [h1] at h2
    rw [hlv, hlv, hji, h2]
  obtain ⟨y, -, hy⟩ := InvariantFormRiesz.rep_form ha (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) P inv pos l hl
  have hρ : ∀ g x, ρ.π g (ρ.π g⁻¹ x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hterm : ∀ g x, P (ρ.π g y) x = B (rt (finitePlaceEmbeddingGL v g) φ) (j x) := fun g x => by
    have h1 : P (ρ.π g y) x = P y (ρ.π g⁻¹ x) := by
      conv_lhs => rw [← hρ g x]
      exact inv _ _ _
    rw [h1, hy, hlv, ← hS.inv (finitePlaceEmbeddingGL v g) φ hφ _ (hj1 _), ← hji, hρ]
  refine ⟨ρ, y, ⟨hg, j, hj0, hj1, hji⟩, fun h => hy₀ ?_, fun ι _ c g hs => ?_⟩
  · rw [← hlv, ← hy, h]; simp
  · by_contra hne0
    have hz : ∀ x, P (∑ i, c i • ρ.π (g i) y) x = 0 := fun x => by
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, hterm]
      have := congrArg (fun f => B f (j x)) hs
      simpa [map_sum, LinearMap.sum_apply] using this
    exact pos _ hne0 (hz _)
end GT
end
end
section
open NumberField
namespace GT
variable {K : Type} [Field K] [NumberField K]
theorem ramA (h : AllRankTwoTempered K) : RamA K := asmF spec1 spec2 finV locF noF heckeTFromHeckeU_holds K h
theorem selbergRealAdelic_of_tempered (h : AllRankTwoTempered K) : SelbergRealAdelic K := asmR spec1 spec2 GT.calc weak pass realCasimir_invariantTensor GT.stdR algR K h
theorem selbergComplexAdelic_of_tempered (h : AllRankTwoTempered K) : SelbergComplexAdelic K := asmC spec1 spec2 GT.calc weak pass complexCasimir_invariantTensor stdC_holds algC algK K h
theorem ramanujan_and_selberg_of_tempered (h : AllRankTwoTempered K) : Ramanujan K ∧ RamanujanAll K ∧ SelbergReal K ∧ SelbergComplex K :=
  have a := endF isoA isoB isoC locF K (ramA h)
  have b := endI isoA isoB isoC K
  ⟨a.1, a.2, b.1 (selbergRealAdelic_of_tempered h), b.2 (selbergComplexAdelic_of_tempered h)⟩
theorem allRankTwoTempered_of_supercuspidalCorrespondence (s : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (c : C3two) (t : IsTotallyReal K ∨ IsCMField K) : AllRankTwoTempered K :=
  trans (allRankTwoTempered_of_TRCM locF auxiliary_property supercuspidalHeckeUSmooth_holds dic noF strict uniL s S c) K t
theorem bridge (s : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (c : C3two) : Main := fun _ _ _ t => ramanujan_and_selberg_of_tempered (allRankTwoTempered_of_supercuspidalCorrespondence s S c t)
end GT
end
