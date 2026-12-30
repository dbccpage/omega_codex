import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate.RationalGerms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.RatioFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PushforwardDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Koecher
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.VectorMap
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.TraceEstimate
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {N : ℕ} {U V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}

theorem mem_span (𝒱 : Weight N) (g h : GL (Fin N) K) (u : LegIndex F N → Kˣ) (a b) : prY Λ N (tensorMatrixCoeff F 𝒱 a b) ∈
    Submodule.span ℂ_[p] (.range fun i : _ × _ => actMatrixFactor Λ g h (actLegFactor Λ u 1 (prY Λ N (tensorMatrixCoeff F 𝒱 i.1 i.2)))) := by
  have e : ∀ s, actMatrixFactor Λ g h (actLegFactor Λ u 1 (prY Λ N s)) = prY Λ N (twoSidedMulPullback F g h s) := fun s => by ext; simp
  have e' : ∀ s, twoSidedMulPullback F g h (twoSidedMulPullback F g⁻¹ h⁻¹ s) = s := fun s => by
    rw [← AlgHom.comp_apply, actY_comp, inv_mul_cancel, mul_inv_cancel, actY_one]; rfl
  have := Submodule.apply_mem_span_image_of_mem_span ((prY Λ N).comp (twoSidedMulPullback F g h)).toLinearMap (twoSidedMulPullback_tensorMatrixCoeff_mem_span F 𝒱 g⁻¹ h⁻¹ a b)
  rw [← Set.range_comp] at this
  simpa only [e, e', Function.comp_def, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Function.uncurry_def] using this

theorem isModerate {e} (he : 𝔅.IsFamily (N := N) e) (𝒱 : Weight N) :
    𝔅.IsModerate fun (i : _ × _) V => AlexanderSpanierDeRhamCochain.var (prY Λ N (tensorMatrixCoeff F 𝒱 i.1 i.2)) * e V where
  closed i V l c := fn_closed (he.closed V l c) (fun x _ => .inr (x.isAnalytic_coord _)) le_rfl
  compat i V l c V' l' c' := by
    rw [← mul_sub]; exact fn_exact (he.compat V l c V' l' c') (fun x _ => x.isAnalytic_coord _) le_rfl
  growth u := by
    classical
    obtain ⟨x, hx⟩ := he.hecke u
    obtain ⟨C, C0, H⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i : _ × _ => x.support.eventually_all.2 fun g _ =>
      growth (k := dimSubLegCount F N) _ (mem_span (Λ := Λ) 𝒱 g.1⁻¹ g.2 u i.1 i.2) (x g))).exists
    refine ⟨C, C0, fun V l c r r0 h i => ?_⟩
    have p1 : IsProper (actLegFactor Λ u 1) (𝔅.X .univ V) (𝔅.X .univ (Pt.comap (monomialPullback Λ u 1) '' V)) := isProper_of (actLegFactor_bijective _ _) fun z => by
      rw [FarguesFontaineRing.comap_actLegFactor_mem_iff, Set.preimage_univ, Set.preimage_image_eq]
      exact fun a b e => Pt.ext ((actP_bijective u 1).2.forall.2 (DFunLike.congr_fun e))
    have p2 : ∀ g h, IsProper (actMatrixFactor Λ g h) (𝔅.X .univ V) (𝔅.X .univ V) := fun g h => isProper_of (actMatrixFactor_bijective _ _) fun z => by
      rw [FarguesFontaineRing.comap_actMatrixFactor_mem_iff, Set.preimage_univ]
    have cl := (he.closed _ ((mapsTo_apart u 1).mono_left l).image_subset (c.image (Pt.continuous_comap _))).map p1
    have := (fn_exact (G := .X (prY Λ N (tensorMatrixCoeff F 𝒱 i.1 i.2))) (hx V l c) (fun x _ => x.isAnalytic_coord _) (mul_pos C0 r0).le).add
      (exact_sum fun g hg => H i g hg _ _ r r0 (cl.map (p2 g.1⁻¹ g.2)) fun j => by
        simpa only [map_mul, AlexanderSpanierDeRhamCochain.map_var] using ((h j).exact_weighted_map p1).exact_weighted_map (p2 g.1⁻¹ g.2))
    simpa only [mul_sub, Finsupp.sum, Finset.mul_sum, mul_smul_comm, AlexanderSpanierDeRhamCochain.var, sub_add_cancel] using this

end ArtinSoluble.L.BerkovichSpaces.TraceEstimate
