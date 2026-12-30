import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Pushforward
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.StandardClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}
variable {𝔅} {U V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))}
  {e e' : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))} {h : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))}

theorem isPush_map_actLegFactor {T} (H : 𝔅.IsPush U T ϑ β e h) (u) :
    𝔅.IsPush (Pt.comap (monomialPullback Λ u 1) ⁻¹' U) T ϑ (AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u 1) β) (AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1) e) ((ϑ (∏ j, u j) : ℂ_[p])⁻¹ • h) := by
  obtain ⟨h', a, b, n, E⟩ := H
  refine ⟨_, a.smul (ϑ (∏ j, u j) : ℂ_[p])⁻¹, by rw [← smul_sub]; exact b.smul _, fun x hx => ?_, fun c => ?_⟩
  · rw [Algebra.smul_def]
    refine AlexanderSpanierDeRhamCochain.mul_null _ (n x ⟨hx.1, fun ⟨z, hz, k⟩ => hx.2 ⟨z.comap (actLegFactor Λ u⁻¹ 1), (𝔅.comap_actLegFactor_mem_iff (A := .univ) u 1).1 ?_, ?_⟩⟩)
    · simpa [Pt.comap_comap, actLegFactor_comp, actLegFactor_one] using hz
    · rwa [Pt.comap_comap, actLegFactor_comp_prY]
  · have := (E (c / ϑ (∏ j, u j))).map (Z' := above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) (Pt.comap (monomialPullback Λ u 1) ⁻¹' U)) T)
      (.of_bijective (actLegFactor_bijective u 1) fun z => by
        have : (· / ∏ j, u j) ⁻¹' (ϑ ⁻¹' {c / ϑ (∏ j, u j)}) = ϑ ⁻¹' {c} := by ext; simp
        simp only [above, Set.mem_inter_iff, Set.mem_preimage, 𝔅.comap_actLegFactor_mem_iff, Pt.comap_comap, actLegFactor_comp_prY, this])
    rw [map_smul]
    rwa [map_sub, map_mul, map_smul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, actLegFactor_comp_prY, actLegFactor_comp_prP, ← AlexanderSpanierDeRhamCochain.map_map, Units.val_div_eq_div_val, div_eq_mul_inv, mul_smul] at this

variable [NeZero N]
theorem push_congr (hU : IsEigenclassSheet U V ε ϑ β) (H : 𝔅.IsPush U (Tri F N) ϑ β e h) (k : deRhamComplex.Exact (𝔅.TriangularPart V) (dimSubLegCount F N) (e - e')) :
    𝔅.IsPush U (Tri F N) ϑ β e' h := by
  simpa using hU.add H ((hU.push_iff isClosed_tri k.neg).2 .zero)

theorem push_move {u Ψ} (hΨ : IsCc Ψ) (hU : IsEigenclassSheet U V ε ϑ β)
    (hU' : IsEigenclassSheet (Pt.comap (monomialPullback Λ u 1) ⁻¹' U) (Pt.comap (monomialPullback Λ u 1) ⁻¹' V) ε ϑ (AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u 1) β))
    (H : 𝔅.IsPush U (Tri F N) ϑ β (𝔅.std V Ψ) h) :
    𝔅.IsPush (Pt.comap (monomialPullback Λ u 1) ⁻¹' U) (Tri F N) ϑ (AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u 1) β) (𝔅.std (Pt.comap (monomialPullback Λ u 1) ⁻¹' V) Ψ)
      (vol true (blockProd u) • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F (diag (blockProd u)) 1) h) := by
  have tri (d : Fin N → Kˣ) := mapsTo_tri (F := F) (g := diag d) (h := 1) (Matrix.blockTriangular_diagonal _) Matrix.blockTriangular_one
  have H₁ := hU.smul (hU.act H (diag (blockProd u)) 1 fun x hx => ⟨fun m => by
    simpa [Pt.comap_comap, actY_comp, actY_one] using tri (blockProd u)⁻¹ ⟨mapsTo_comap_actY _ _ hx, m⟩, fun m => tri _ ⟨hx, m⟩⟩) (vol true (blockProd u))
  have a := 𝔅.exact_standardClass_diag_action hU.apart hU.compact hΨ (blockProd u) 1
  simp only [show vol false (1 : Fin N → Kˣ) = 1 by simp [Multivectors.borel, Multivectors.modul], mul_one, map_one] at a
  have b := 𝔅.exact_standardClass_legAction (Ψ := fun t => Ψ (blockProd u * t)) hU'.apart hU'.compact
    ⟨hΨ.1.comp_continuous (by fun_prop), hΨ.2.comp_homeomorph (.mulLeft _)⟩ u
  rw [Set.image_preimage_eq _ fun y : Pt p _ => ⟨y.comap (monomialPullback Λ u⁻¹ 1), by simp [Pt.comap_comap, actP_comp, actP_one]⟩] at b
  simp only [mul_inv_cancel_left] at b
  have := push_congr hU' (isPush_map_actLegFactor (push_congr hU H₁ a) u) b
  have d : (diag (blockProd u)).det * (1 : GL (Fin N) K).det = ∏ j, u j := Units.ext (by simp [blockProd, Fintype.prod_prod_type])
  rwa [d, smul_comm, inv_smul_smul₀ (Units.ne_zero _)] at this
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
