import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.Cramer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BanachBoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.IwasawaVolume
namespace ArtinSoluble.L.CharacterCase
open IsLocalRing Bdry Filter Blk.GalAux
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {G Λ : Type} [CommGroup G] [TopologicalSpace G]
  [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ]

theorem nonempty_halves (hp : p ≠ 2) {Fr : Blk.Frame K} (D : Blk.Bd Fr) {E : Edge p G} {π : K.fixingSubgroup →ₜ* G}
    (h : Blk.IsLocal E (onUnits π)) (j : Blk.Unr p →+* Λ) {F : Type} [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F]
    [IsUltrametricDist F] {ι : Λ →+* F} (pt : IsPoint ι) (inj : Function.Injective ι)
    (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) : Nonempty (Halves D E π j) := by
  classical
  obtain ⟨_, _, adic⟩ : ∃ _ : TopologicalSpace (Iwasawa Λ G), NonarchimedeanRing (Iwasawa Λ G) ∧ IsAdic (maximalIdeal (Iwasawa Λ G)) :=
    ⟨_, (maximalIdeal _).nonarchimedean, rfl⟩
  have := adic.isHausdorff_iff.1 inferInstance
  have mem (g : G) : Iwasawa.of Λ g - 1 ∈ maximalIdeal _ := by rw [Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _
  have np : (p : Iwasawa Λ G) ∈ maximalIdeal _ := by simpa only [map_natCast] using map_nonunit (algebraMap Λ (Iwasawa Λ G)) _ (PComplete.mem_maximalIdeal p Λ)
  have cont : Continuous (Iwasawa.of Λ : G → _) := continuous_of_tendsto_nhds_one _ (tendsto_sub_nhds_zero_iff.1 (adic.hasBasis_nhds_zero.tendsto_right_iff.2
    fun n _ => (Iwasawa.AdicCont.of_sub_one_mem (χ := Iwasawa.univChar Λ G) np mem n).elim fun U => mem_of_superset U.mem_nhds_one))
  obtain ⟨r, ⟨δ, hδ, near⟩, r0⟩ := ((exists_near Λ hp h (max D.c 2)).and (eventually_ne_atTop 0)).exists
  let _ := ((algebraMap Λ (Iwasawa Λ G)).comp j).toAlgebra
  obtain ⟨_, alg⟩ : ∃ _ : Algebra (Blk.Unr p) (BoundedBanachRing (E.I Λ) (E.T Λ) r), ∀ a, BoundedBanachRing.of (E.I Λ) (E.T Λ) r (algebraMap Λ _ (j a)) = algebraMap _ _ a :=
    ⟨((BoundedBanachRing.of _ _ r).comp (algebraMap _ _)).toAlgebra, fun _ => rfl⟩
  have := coef_banachBoundary (T := E.T Λ) (fun a => by rw [← alg]; exact BoundedBanachRing.norm_of_le _) (E.natCast_mem_I Λ) r0
  let _ := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] F
  obtain ⟨N, z, m, c, coc, comm, dual, ⟨d, loc, e, he⟩, val⟩ := core (F := F) adic np
    ⟨(Iwasawa.univChar Λ G).comp π.toMonoidHom, (Units.continuous_iff (f := Iwasawa.univChar Λ G) |>.2 ⟨cont, cont.comp continuous_inv⟩).comp π.continuous⟩
    (fun g => (atTop_basis.tendsto_iff adic.hasBasis_nhds_zero).2 fun n _ => ⟨n, trivial, fun k le => Ideal.pow_le_pow_right le (Ideal.pow_mem_pow (mem (π g)) k)⟩)
    (BoundedBanachRing.of (E.I Λ) (E.T Λ) r) alg (δ := δ) (fun w => by rw [← hδ, Blk.onUnits_recip]; rfl) D (near.mono (le_max_left _ _))
    (Blk.BlockVolumeForm.noEps_of_near (near.mono (le_max_right _ _))) (fun u => by rw [← hδ, ← map_one (BoundedBanachRing.of _ _ r), ← map_sub]; exact weak_banachBoundary (mem _))
    fun a b eq => BoundedBanachRing.out_injective (E.eq_of_val_eq (C := ℂ_[p]) pt inj ⟨r, a.exists_over⟩ ⟨r, b.exists_over⟩ 1 fun ξ _ =>
      ((E.eventually_conv pt r).filter_mono (E.along_le _)).frequently.mono fun χ cv => eq (BoundedBanachRing.point cv)
        ⟨BoundedBanachRing.continuous_point cv, fun a => by rw [← alg, BoundedBanachRing.point_of, ev_algebraMap, hj]; rfl⟩
        ((continuous_point adic (pt.isPoint_evHom χ)).congr fun a => by exact (BoundedBanachRing.point_of cv a).symm))
  refine ⟨N, z, fun σ l => (m σ l).out, fun σ => (c σ).mapRange BoundedBanachRing.out (map_zero _), fun l => ⟨fun g h => ?_, isCont_iff_of_finite.2 fun n g => ?_, nofun⟩,
    fun _ _ => ⟨r, BoundedBanachRing.exists_over _⟩, fun _ _ => ⟨r, BoundedBanachRing.exists_over _⟩, fun σ g m => comm σ g (Finsupp.support_mapRange m), fun σ τ => ?_,
    ⟨d, loc, e, fun g => ?_⟩, fun F _ _ _ _ ι pt hj => ?_⟩
  · ext; simp [(coc l).2, Matrix.mulVec, locUniv]; rfl
  · filter_upwards [tendsto_sub_nhds_zero_iff.2 ((coc l).1.tendsto g) (adic.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)] with h m
    rw [ringJacobson_eq_maximalIdeal]
    simpa [Pi.smul_def, Pi.sub_def] using Submodule.smul_mem_smul (I := maximalIdeal _ ^ n) m (Submodule.mem_top (x := fun _ : Unit => (1 : Iwasawa Λ G)))
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum] using congrArg BoundedBanachRing.out (dual σ τ)
  · refine Eq.trans ?_ (congrArg BoundedBanachRing.out (he g))
    rw [C.Gal.map_app]; exact congrArg _ (funext fun a => by cases a <;> simp)
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) F
  filter_upwards [E.eventually_conv (C := F) pt r] with χ cv η hη σ
  rw [← val (f := BoundedBanachRing.point cv) (η := η) ⟨⟨BoundedBanachRing.continuous_point cv, fun a => by rw [← alg, BoundedBanachRing.point_of, ev_algebraMap, hj]; rfl⟩,
    fun u => by rw [← hδ, BoundedBanachRing.point_of, ev_of, hη]; rfl⟩ ((continuous_point adic (pt.isPoint_evHom χ)).congr fun a => (BoundedBanachRing.point_of cv a).symm)]
  simp only [map_sum, map_mul, BoundedBanachRing.point_of]; rfl

end ArtinSoluble.L.CharacterCase
