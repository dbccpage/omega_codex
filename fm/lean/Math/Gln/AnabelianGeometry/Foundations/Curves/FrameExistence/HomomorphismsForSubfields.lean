import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.SubfieldStatements

noncomputable section

open Classical

namespace PadicSections.G.FinitelyGeneratedOfFinite

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem fg_of_fin {K k : Type} [Field K] [Field k] [Algebra K k] (K₁ : IntermediateField K k)
    [FiniteDimensional K K₁] (hK : ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) :
    ∃ s : Finset K₁, Subfield.closure (s : Set K₁) = ⊤ := by
  obtain ⟨s₀, hs₀⟩ := hK
  let b := Module.finBasis K K₁
  refine ⟨s₀.image (algebraMap K K₁) ∪ Finset.univ.image b, ?_⟩
  set S := Subfield.closure ((s₀.image (algebraMap K K₁) ∪ Finset.univ.image b : Finset K₁) : Set K₁)
  have h1 : ∀ c : K, algebraMap K K₁ c ∈ S := by
    intro c
    have hle : Subfield.closure (s₀ : Set K) ≤ S.comap (algebraMap K K₁) := by
      rw [Subfield.closure_le]
      intro x hx
      show algebraMap K K₁ x ∈ S
      exact Subfield.subset_closure (by
        simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
        exact Or.inl ⟨x, hx, rfl⟩)
    have hc : c ∈ Subfield.closure (s₀ : Set K) := by rw [hs₀]; trivial
    exact hle hc
  have h2 : ∀ i, b i ∈ S := fun i => Subfield.subset_closure (by simp)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← b.sum_repr x]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (h1 _) (h2 i)

theorem zKw (hZKH : JacobianHomomorphismExistence) (hPh : TowerPairFourthStep) : PadicSections.G.SubfieldStatements.ZKw := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 Z Z' M MX hM hMX T₀ Φ dd η i hJ hT ζ ι₀ Ψ
    hZt hTl T₁ Φ₁ dd₁ η₁ i₁ hJ₁ hT₁ J' φ hφ
  have hp : p.Prime := Fact.out
  obtain ⟨K₁, hfin, F₀, F₀', hF₀, hF₀', hlift⟩ := hPh p l K k hl hK 𝒯 h𝒯 Z Z' hMX.1 hM.1 ∅ J'
  haveI := hfin
  have hUK : IsUniversalDomain p K₁ k Ω := by
    refine ⟨charP_of_injective_algebraMap (algebraMap K K₁).injective p, ?_, hU1.2.2.1, hU1.2.2.2⟩
    haveI : IsAlgClosed k := hU1.2.1.isAlgClosed
    haveI : Algebra.IsAlgebraic K k := hU1.2.1.isAlgebraic
    exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) (L := K₁) (A := k)⟩
  obtain ⟨n₁, hn₁, r, c, u, hu, hc0, hcl, hid⟩ := hZKH p K₁ k Ω hp hUK hU2 (fg_of_fin K₁ hK) M.C MX.C
    hM.2.1 hMX.2.1 T₀ Φ dd η i hJ hT T₁ Φ₁ dd₁ η₁ i₁ hJ₁ hT₁ Z' Z hM.1 hMX.1 M.C.g MX.C.g M.j M.e MX.j MX.e
    hM.2.2 hMX.2.2 F₀' F₀ hF₀' hF₀ l ζ (Fin (2 * M.C.g)) ι₀ Ψ hl hZt hTl φ (fun d s s' hs hs' x y hxy => by
      obtain ⟨g, hg, hg', -, hgJ⟩ := hlift d s' s hs' hs
      exact hφ g s' s hgJ hg hg' x y hxy)
  exact ⟨n₁, r, c, u, hn₁, hu, hc0, hcl, fun v x D D' X X' h1 h2 h3 h4 h5 => hid v x D D' X X' h1 h2 h3 h4 h5⟩

end PadicSections.G.FinitelyGeneratedOfFinite
