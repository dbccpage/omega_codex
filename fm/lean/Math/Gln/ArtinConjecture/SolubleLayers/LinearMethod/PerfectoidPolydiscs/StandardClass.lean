import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TriangularLocus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {Ψ : (Fin N → Kˣ) → ℂ_[p]} (hV : V ⊆ Apart Λ _) (hc : IsCompact V) (hΨ : IsCc Ψ)
include hV hc hΨ
namespace FarguesFontaineRing
theorem std_closed : deRhamComplex.Closed (𝔅.TriangularPart V) (dimSubLegCount F N) (𝔅.std V Ψ) := by
  have c := StdFn.cocycle 𝔅 hV hc hΨ
  refine ⟨⟨c.deg, c.reg, _, Set.inter_subset_left, StdFn.isCompact 𝔅 1 hV hc hΨ.compact one_half_lt_one, fun z m => ?_⟩, c.closed⟩
  by_cases u : z.comap (prY Λ N) ∈ DiagonalClasses.UpLe F N (1 / 2)
  · exact AlexanderSpanierDeRhamCochain.null_mul (StdFn.step_null 𝔅 hV hc hΨ z ⟨m.1, fun h => m.2 ⟨m.1, u, h⟩⟩) _
  · exact AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_map (DiagonalClasses.topClass_mem_null u))
theorem std_smul (c : ℂ_[p]) : deRhamComplex.Exact (𝔅.TriangularPart V) (dimSubLegCount F N) (𝔅.std V (c • Ψ) - c • 𝔅.std V Ψ) := by
  have h : IsCc (c • Ψ) := ⟨hΨ.smooth.comp (c * ·), hΨ.compact.comp_left (mul_zero c)⟩
  refine Wall.exact_of_germ (StdFn.cocycle 𝔅 hV hc h).deg (Wall.smul_deg (StdFn.cocycle 𝔅 hV hc hΨ).deg c) fun z m => ?_
  rw [map_smul, StdFn.germ_std 𝔅 hV hc h m, StdFn.germ_std 𝔅 hV hc hΨ m, smul_smul,
    show c * StdFn.val 𝔅 Ψ z = StdFn.val 𝔅 (c • Ψ) z from mul_finsum_mem (s := {t | 𝔅.IsStd t z}) Ψ c]
theorem exact_standardClass_sub {V'} (h : V' ⊆ V) (hc' : IsCompact V') : deRhamComplex.Exact (𝔅.TriangularPart V') (dimSubLegCount F N) (𝔅.std V Ψ - 𝔅.std V' Ψ) := 
  Wall.exact_of_germ (StdFn.cocycle 𝔅 hV hc hΨ).deg (StdFn.cocycle 𝔅 (h.trans hV) hc' hΨ).deg fun z m => by
    rw [StdFn.germ_std 𝔅 (h.trans hV) hc' hΨ m, StdFn.germ_std 𝔅 hV hc hΨ ⟨⟨⟨m.1.1.1, h m.1.1.2⟩, m.1.2⟩, m.2⟩]
theorem exact_standardClass_diag_action (d d' : Fin N → Kˣ) : deRhamComplex.Exact (𝔅.TriangularPart V) (dimSubLegCount F N)
    ((vol true d * vol false d') • AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ (diag d) (diag d')) (𝔅.std V Ψ) - 𝔅.std V fun t => Ψ (d * t * d')) := by
  let e := (Homeomorph.mulLeft d).trans (.mulRight d')
  have h : IsCc fun t => Ψ (d * t * d') := ⟨hΨ.smooth.comp_continuous e.continuous, hΨ.compact.comp_homeomorph e⟩
  obtain ⟨ρ, hρ, E⟩ := DiagonalClasses.exists_exactIn_torus_act_topClass_sub (F := F) d d'
  have E := ((E.map (f := prY Λ N) (Z' := 𝔅.TriangularPart V) fun _ m => mapsTo_comap_prY m.1.1.1).mul_left (StdFn.step_cocycle 𝔅 hV hc h)
    (StdFn.step_null 𝔅 hV hc h)).exact (StdFn.isCompact 𝔅 1 hV hc h.compact hρ)
  rw [map_sub, mul_sub, zero_add] at E
  have mp : Set.MapsTo (Pt.comap (actMatrixFactor Λ (diag d) (diag d'))) (𝔅.TriangularPart V) (𝔅.TriangularPart V) := fun z m => ⟨(𝔅.comap_actMatrixFactor_mem_iff _ _).2 m.1, by
    rw [Set.mem_preimage, Pt.comap_comap, actMatrixFactor_comp_prY, ← Pt.comap_comap]
    exact mapsTo_tri (Matrix.blockTriangular_diagonal _) (Matrix.blockTriangular_diagonal _) ⟨mapsTo_comap_prY m.1.1.1, m.2⟩⟩
  have D := add_mem E.deg (StdFn.cocycle 𝔅 hV hc h).deg
  rw [FarguesFontaineRing.std, sub_add_cancel] at D
  refine Wall.exact_trans (Wall.exact_of_germ (Wall.smul_deg ((StdFn.cocycle 𝔅 hV hc hΨ).map mp).deg _) D fun z m => ?_) E
  rw [map_smul, StdFn.germ_map 𝔅 hV hc hΨ (mp m), map_mul, StdFn.germ_step 𝔅 hV hc h m, smul_one_mul, map_smul, map_smul,
    AlexanderSpanierDeRhamCochain.map_map, actMatrixFactor_comp_prY, StdFn.val_comap_diag_action m.1.1.1, smul_comm]
theorem exact_standardClass_legAction (u : LegIndex F N → Kˣ) : deRhamComplex.Exact (𝔅.TriangularPart V) (dimSubLegCount F N)
    (AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1) (𝔅.std (Pt.comap (monomialPullback Λ u 1) '' V) Ψ) - 𝔅.std V fun t => Ψ ((blockProd u)⁻¹ * t)) := by
  have hV' := ((mapsTo_apart u 1).mono_left hV).image_subset
  have hc' := hc.image (Pt.continuous_comap (monomialPullback Λ u 1))
  let e := Homeomorph.mulLeft (blockProd u)⁻¹
  have h : IsCc fun t => Ψ ((blockProd u)⁻¹ * t) := ⟨hΨ.smooth.comp_continuous e.continuous, hΨ.compact.comp_homeomorph e⟩
  have mp : Set.MapsTo (Pt.comap (actLegFactor Λ u 1)) (𝔅.TriangularPart V) (𝔅.TriangularPart (Pt.comap (monomialPullback Λ u 1) '' V)) := fun z m =>
    ⟨(𝔅.comap_actLegFactor_mem_iff _ _).2 ⟨⟨m.1.1.1, Set.mem_image_of_mem _ m.1.1.2⟩, m.1.2⟩, by rw [Set.mem_preimage, Pt.comap_comap, actLegFactor_comp_prY]; exact m.2⟩
  refine Wall.exact_of_germ ((StdFn.cocycle 𝔅 hV' hc' hΨ).map mp).deg (StdFn.cocycle 𝔅 hV hc h).deg fun z m => ?_
  rw [StdFn.germ_map 𝔅 hV' hc' hΨ (mp m), StdFn.germ_std 𝔅 hV hc h m, actLegFactor_comp_prY, StdFn.val_comap_legAction m.1.1.1]
theorem std_null {A : Set Kˣ} (h : ∀ t, ∏ k, t k ∈ A → Ψ t = 0) : deRhamComplex.NullOn (above (prY Λ N) (𝔅.X A V) (Tri F N)) (𝔅.std V Ψ) := by
  rintro z ⟨⟨m, ν, hν, e⟩, tr⟩
  rw [← Wall.germ_eq_zero, StdFn.germ_std 𝔅 hV hc hΨ ⟨⟨m, ν, trivial, e⟩, tr⟩, StdFn.val_zero, zero_smul]
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  refine fun t a => h t ?_
  rwa [Units.ext (smul_left_injective K (StdFn.LegsApart.prod_ne 𝔅 (φ := φ) ⟨m.1, hV m.2⟩ id)
    ((StdFn.det_rel m.1 tr (StdFn.isStd_iff.1 a)).symm.trans (e _ _ rfl)))]
end FarguesFontaineRing
end ArtinSoluble.L.BerkovichSpaces
