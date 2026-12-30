import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.WeightZeroCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.TreePrimitive

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology Multiplicative ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem rootOfUnity_pow_character_mod_p_cocycle {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (U : Subgroup Q) (θ : Q → ZMod p)
    (ad : ∀ u ∈ U, ∀ v ∈ U, θ (u * v) = θ u + θ v) {V : Set Q} (hV : V ∈ 𝓝 (1 : Q)) (k : ∀ v ∈ V, v ∈ U ∧ θ v = 0) : NodalCurveWithGroup.IsCharacterCocyclePair U (fun u => ζ ^ (θ u).val) 0 := by
  have θ1 : θ 1 = 0 := by simpa using ad 1 U.one_mem 1 U.one_mem
  refine ⟨fun u hu => ContinuousAt.continuousWithinAt ?_, continuousOn_const, by simp [θ1], fun a ha b hb => ⟨?_, by simp⟩⟩
  · have h1 : Tendsto (fun v => u⁻¹ * v) (𝓝 u) (𝓝 1) := by simpa using (continuous_const_mul u⁻¹).tendsto u
    have h2 : ∀ᶠ v in 𝓝 u, θ v = θ u := by
      filter_upwards [h1 hV] with v hv
      have := ad u hu _ (k _ hv).1
      rwa [mul_inv_cancel_left, (k _ hv).2, add_zero] at this
    exact (continuousAt_const (y := ζ ^ (θ u).val)).congr (h2.mono fun v hv => by change ζ ^ (θ u).val = ζ ^ (θ v).val; rw [hv])
  · change ζ ^ (θ (a * b)).val = ζ ^ (θ a).val * ζ ^ (θ b).val
    rw [ad a ha b hb, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ.pow_eq_one]

theorem n0_lam {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf O x) (a : Ix h → ℤ_[p]) :
    ∃ l : O →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i (hi : x i ∈ O), (l ⟨x i, hi⟩).toAdd = a i := by
  obtain ⟨f, zf, hf⟩ := exists_continuous_hom_comp_eq systemsCocyclesSecondHomology_holds sx (fun i => zC p (a i))
  obtain ⟨-, -, -, s4⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x sx
  have ex : ∀ u : O, ∃ t : ℤ_[p], zC p t = f u := fun u => by
    obtain ⟨n, hn⟩ := s4 u u.2
    exact ⟨∑ i, n i * a i, by
      rw [hn f zf, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← congrFun hf i]; rfl⟩
  choose t ht using ex
  have inj : Function.Injective (zC p) := isometry_zC.injective
  refine ⟨MonoidHom.mk' (fun u => ofAdd (t u)) fun u v => ?_, ?_, fun i hi => inj ?_⟩
  · rw [← ofAdd_add]
    refine congrArg ofAdd (inj ?_)
    rw [map_add, ht, ht, ht]
    simpa using (zf.2.2.2 u u.2 v v.2).2
  · refine continuous_ofAdd.comp ((isometry_zC.isEmbedding.continuous_iff).2 ?_)
    have e : zC p ∘ t = (O : Set Y.Q).domRestrict f := funext ht
    rw [e]
    exact continuousOn_iff_continuous_domRestrict.1 zf.2.1
  · exact (ht ⟨x i, hi⟩).trans (congrFun hf i)

theorem n0_sep (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {c : Y.Q} (c1 : c ≠ 1) : ∃ (U : OpenSubgroup Y.Q) (l : U.toSubgroup →* Multiplicative ℤ_[p]) (hc : c ∈ U.toSubgroup), Continuous l ∧ l ⟨c, hc⟩ ≠ 1 := by
  obtain ⟨N₀, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (U := {c}ᶜ) isOpen_compl_singleton (by simpa using c1.symm)
  have cN : c ∉ N₀.toSubgroup := fun h => hN h rfl
  have := N₀.isNormal'
  have pg : IsPGroup p (Y.Q ⧸ N₀.toSubgroup) := by
    obtain ⟨e, he⟩ := Y.pro N₀.toOpenSubgroup
    exact IsPGroup.of_card (n := e) he
  obtain ⟨U, χ, NU, cU, ad, kN, χc, -⟩ := SO.FiniteOrbits₃.exists_character_span_over_normal N₀.toSubgroup pg cN
  have oU : IsOpen (U : Set Y.Q) := Subgroup.isOpen_mono NU N₀.isOpen'
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y U).1 oU
  obtain ⟨-, -, s3, -⟩ := (systemsCocyclesSecondHomology_holds p Y U).2 h x sx
  obtain ⟨l, cl, hl⟩ := n0_lam sx (fun i => ((χ (x i)).val : ℤ_[p]))
  refine ⟨⟨U, oU⟩, l, cU, cl, fun e => ?_⟩
  classical
  let θ : Y.Q → ZMod p := fun u => if hu : u ∈ U then PadicInt.toZMod (l ⟨u, hu⟩).toAdd else 0
  have θU : ∀ u (hu : u ∈ U), θ u = PadicInt.toZMod (l ⟨u, hu⟩).toAdd := fun u hu => dif_pos hu
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have z1 := rootOfUnity_pow_character_mod_p_cocycle hζ U χ ad (N₀.isOpen'.mem_nhds N₀.one_mem') fun v hv => ⟨NU hv, kN v hv⟩
  have oW : IsOpen {y : U | ‖(l y).toAdd‖ < 1} := isOpen_lt (continuous_norm.comp (continuous_toAdd.comp cl)) continuous_const
  have z2 := rootOfUnity_pow_character_mod_p_cocycle hζ U θ (fun u hu v hv => by
      rw [θU u hu, θU v hv, θU _ (U.mul_mem hu hv), ← map_add, ← toAdd_mul, ← map_mul]; rfl)
    ((oU.isOpenMap_subtype_val _ oW).mem_nhds ⟨1, by simp, rfl⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rw [θU _ y.2, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hy)
  have xU : ∀ i, x i ∈ U := fun i => by
    obtain ⟨z, hz, -⟩ := sx.2
    exact hz i ▸ (z i).2
  have eq := (s3 _ _ _ _ z1 z2 (funext fun i => by
    change ζ ^ (χ (x i)).val = ζ ^ (θ (x i)).val
    rw [θU _ (xU i), hl i (xU i), map_natCast, ZMod.natCast_zmod_val])).1 cU
  have e2 : χ c = θ c := ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) eq)
  rw [χc, θU c cU, e, toAdd_one, map_zero] at e2
  exact one_ne_zero e2
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
