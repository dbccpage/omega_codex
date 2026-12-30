import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Punctured
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Kummer
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Heisenberg

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

open Heisenberg (central conj_central)

variable [CurveTheory] {p : ℕ} [Fact p.Prime] {X : Curve p} {η : ValuationSubring X.Ω}

theorem exists_heisenberg_hom (hη : IsPlace X.k η) :
    ∃ t : X.geometric.fixingSubgroup →* Heisenberg p, IsLocallyConstant t ∧
      (∀ σ, σ.1 ∈ puncturedKernel X η → t σ = 1) ∧
      (∀ w ∈ X.fibre X.geometric η, ∀ σ, Inertial w σ.1 → t σ ∈ central.range) ∧
      ∃ σ, Inertial η σ.1 ∧ t σ = central (.ofAdd 1) := by
  obtain ⟨L, π, hL, hc, hs, hπ, hker⟩ :=
    exists_isUnr X.constants X.geometric {η.comap (algebraMap X.geometric X.Ω)}
  have := maximal_unramified_outside_properties.galois _ _ _ _ hL
  obtain ⟨g, r, a, b, c, s, hg, htype, -, hcusp⟩ :=
    SurfaceGroups₃.Geo.type CurveTheory.riemannExistence CurveTheory.riemannRoch
      ⟨card_constants_le X, isCurve_geometric X, Set.finite_singleton _,
        by simpa using (isPlace_comap_constants X.geometric).2 hη, hL⟩
  obtain ⟨t, ht, htc⟩ := Heisenberg.exists_hom (n := p) htype
    (fun h => by simpa [hg, h] using two_le_genus_geometric X) fun _ => .ofAdd 1
  have value (j u) : t (u * c j * u⁻¹) = central (.ofAdd 1) := by
    rw [map_mul, map_mul, map_inv, htc, conj_central]
  refine ⟨t.comp π, ht.comp_continuous hc, fun σ hσ => ?_, fun w hw σ hσ => ?_, ?_⟩
  · rw [MonoidHom.comp_apply, (hker σ).2 (by rwa [unramifiedKernel_geometric]), map_one]
  · obtain ⟨j, u, -, e⟩ := hcusp (w.comap (algebraMap L X.Ω)) (mem_fibre_iff_comap.1 hw)
    refine Subgroup.topologicalClosure_minimal (t := (central (n := p)).range.comap t) _
      (Subgroup.zpowers_le.2 ⟨_, (value j u).symm⟩) ⟨ht (Set.range central)ᶜ⟩ (e.le fun x => ?_)
    exact (hπ σ x ▸ hσ.1 x : (π σ x).1 ∈ w ↔ x.1 ∈ w)
  · obtain ⟨j, u, -, e⟩ := hcusp (η.comap (algebraMap L X.Ω)) rfl
    obtain ⟨σ, hσ⟩ := hs (u * c j * u⁻¹)
    have hstab := e.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    obtain ⟨τ, hτ, hτη⟩ := (mem_fibre_iff_smul (Z := L.restrictScalars X.F) (v := η)
      (w := σ.1⁻¹ • η)).1 fun x hx => by
        rw [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← hπ σ ⟨x, hx⟩, hσ]
        exact hstab ⟨x, hx⟩
    lift τ to X.geometric.fixingSubgroup using fun x => hτ ⟨x, L.algebraMap_mem x⟩
    have hτ1 : π τ = 1 := AlgEquiv.ext fun x => Subtype.ext ((hπ τ x).trans (hτ x))
    refine ⟨σ * τ, (inertial_iff hη).2 ⟨?_, (σ * τ).2⟩, ?_⟩
    · rw [Subgroup.coe_mul, mul_smul, hτη, smul_inv_smul]
    · rw [MonoidHom.comp_apply, map_mul π, hτ1, mul_one, hσ, value]

theorem exists_hasDivisorMod (hη : IsPlace X.k η) :
    ∃ u ∈ X.universalCover, X.HasDivisorMod p u (X.fibre X.geometric η) := by
  obtain ⟨t, ht, hoff, hcusp, σ, hσ, htσ⟩ := exists_heisenberg_hom hη
  obtain ⟨χ, hχ⟩ : ∃ χ : X.Galois → ZMod p, ∀ τ, χ τ.1 = (t τ).z :=
    ⟨_, Subtype.val_injective.extend_apply (fun τ => (t τ).z) 0⟩
  have geometric := le_universalCover_iff.1 X.geometric_le_universalCover
  let H := (central.range.comap t).map X.geometric.fixingSubgroup.subtype
  have hH : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,
      (InfiniteGalois.fixingSubgroup_isClosed X.geometric).isClosedMap_subtype_val _ ⟨ht (Set.range central)ᶜ⟩⟩
  have hU : X.universalCover.fixingSubgroup ≤ H := by
    rw [← hH, ← le_iff_fixingSubgroup_le, le_universalCover_iff, hH]
    refine fun w τ hw hτ => ⟨⟨τ, geometric w τ hw hτ⟩, ?_, rfl⟩
    by_cases h : w ∈ X.fibre X.geometric η
    · exact hcusp w h _ hτ
    · exact t.ker_le_comap _ (hoff _ (mem_puncturedKernel hw h hτ))
  have character : IsCharacterOn H χ := by
    constructor
    · have : ContinuousOn χ X.geometric.fixingSubgroup := continuousOn_iff_continuous_domRestrict.2
        ((ht.comp Heisenberg.z).continuous.congr fun τ => (hχ τ).symm)
      exact this.mono (Subgroup.map_subtype_le _)
    · rintro _ _ ⟨a, ⟨c, hc⟩, rfl⟩ ⟨b, -, rfl⟩
      simpa [hχ, ← hc] using hχ (a * b)
  obtain ⟨y, -, -, hy, hdiv, -⟩ := exists_kummer_generator hη X.geometric_le_universalCover le_rfl
    (character.mono hU)
    (fun w τ hw h hτ => (hχ ⟨τ, geometric w τ hw hτ⟩).trans <| by
      rw [hoff _ (mem_puncturedKernel hw h hτ), Heisenberg.one_z])
    ⟨η, mem_fibre_self _ _, σ, hσ, by simp [hχ, htσ], fun τ hτ => by
      lift τ to X.geometric.fixingSubgroup using hτ
      rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, hχ, hχ, t.map_mul, t.map_mul,
        t.map_inv, htσ, conj_central]⟩
  exact ⟨_, hy, hdiv⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
