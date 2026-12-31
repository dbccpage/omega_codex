import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

theorem exists_coordinates_hom_of_freeSys (V : Subgroup Φ) (hVo : IsOpen (V : Set Φ)) {n : ℕ} {a : Fin n → V}
    (ha : FreeSys p V n a) :
    ∃ E : (Fin n → ℤ_[p]) → Φ → ℤ_[p], (∀ c, IsContinuousHomOn V (E c)) ∧ (∀ c m, E c (a m) = c m) ∧
      (∀ y, Continuous fun c => E c y) ∧
      ∀ χ : Φ → ℤ_[p], IsContinuousHomOn V χ → ∀ y ∈ V, χ y = E (fun m => χ (a m)) y := by
  classical
  obtain ⟨π, h1, h2, h3⟩ := MM.exists_dual_homs p (MM.gen_of_free p ha)
  exact ⟨fun c y => ∑ i, c i * π i y, fun c => MM.isHom_comb p π h1 c, fun c m => by simp [h2],
    fun y => by fun_prop, fun χ hχ y hy => h3 χ hχ y hy⟩

theorem hom_zmod_eq_of_eq_on_freeSys (V : Subgroup Φ) {n : ℕ} {a : Fin n → V} (ha : FreeSys p V n a) (N : ℕ)
    [NeZero N] (hN : ∃ j : ℕ, N = p ^ j) {φ φ' : Φ → ZMod N} (hφ : IsContinuousHomOn V φ) (hφ' : IsContinuousHomOn V φ')
    (he : ∀ m, φ (a m) = φ' (a m)) : ∀ y ∈ V, φ y = φ' y := by
  obtain ⟨j, rfl⟩ := hN
  let mk : ∀ ψ : Φ → ZMod (p ^ j), IsContinuousHomOn V ψ → V →* Multiplicative (ZMod (p ^ j)) := fun ψ h =>
    MonoidHom.mk' (fun y => Multiplicative.ofAdd (ψ y)) fun y z => by
      rw [Subgroup.coe_mul, h.2 _ y.2 _ z.2, ofAdd_add]
  have lc : ∀ (ψ : Φ → ZMod (p ^ j)) (h : IsContinuousHomOn V ψ), IsLocallyConstant (mk ψ h) := fun ψ h =>
    ((IsLocallyConstant.iff_continuous _).2 h.1.domRestrict).comp Multiplicative.ofAdd
  have := MM.zmodHom_ext_of_isAbelianPPowerBasis p (MM.gen_of_free p ha) (lc φ hφ) (lc φ' hφ') fun i =>
    congrArg Multiplicative.ofAdd (he i)
  exact fun y hy => DFunLike.congr_fun this ⟨y, hy⟩

theorem exists_padicInt_lift_hom_of_freeSys (V : Subgroup Φ) (hVo : IsOpen (V : Set Φ)) {n : ℕ} {a : Fin n → V}
    (ha : FreeSys p V n a) (φ : Φ → ZMod p) (hφ : IsContinuousHomOn V φ) :
    ∃ l : Φ → ℤ_[p], IsContinuousHomOn V l ∧ ∀ y ∈ V, PadicInt.toZMod (l y) = φ y := by
  obtain ⟨l, h1, h2⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_free p ha) fun m => ((φ (a m)).val : ℤ_[p])
  refine ⟨l, h1, hom_zmod_eq_of_eq_on_freeSys p V ha p ⟨1, (pow_one p).symm⟩
    ⟨(ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).continuous.comp_continuousOn h1.1, fun y hy z hz => ?_⟩ hφ fun m => ?_⟩
  · beta_reduce
    rw [h1.2 y hy z hz, map_add]
  · rw [h2, map_natCast, ZMod.natCast_zmod_val]
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
