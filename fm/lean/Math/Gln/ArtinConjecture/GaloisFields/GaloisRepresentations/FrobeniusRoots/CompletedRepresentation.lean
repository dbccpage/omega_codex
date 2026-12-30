import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.LocalMapToField
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.CompleteLocalRepresentation

set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.ReciprocityTheoremAssembly.CompletedRepresentationExists := by
  rintro ⟨hSIn, -, hHB, -, -, -, -, -, hV⟩ p _ D₀ D k m X ρ a - h01
  obtain ⟨-, -, -, hfin, -⟩ := X.cover
  haveI := hfin
  haveI : IsNoetherianRing X.T := Algebra.FiniteType.isNoetherianRing (WeightAlgebra k m) X.T
  haveI := ArtinGaloisProofs.PadicCharacterResidue.res_charP p k.O
  let L := FractionRing (MvPowerSeries (Fin D₀.d) (ResidueField k.O))
  let f : X.T →+* L := (algebraMap _ L).comp a.red
  have hf : RingHom.ker f = a.P := by
    ext t
    simp only [RingHom.mem_ker, f, RingHom.comp_apply, AxOn.P]
    exact (injective_iff_map_eq_zero' _).mp (IsFractionRing.injective _ L) _
  let j : MvPowerSeries (Fin D₀.d) (ZMod p) →+* L :=
    (algebraMap _ L).comp (MvPowerSeries.map (ZMod.castHom (dvd_refl p) (ResidueField k.O)))
  have hj : Function.Injective j :=
    (IsFractionRing.injective _ L).comp (map_inj _ (ZMod.castHom (dvd_refl p) (ResidueField k.O)).injective)
  let h' : WeightAlgebra k D₀.d →+* L := (algebraMap _ L).comp (MvPowerSeries.map (residue k.O))
  let sbar : D.GK →* Matrix (ZMod p) (ZMod p) L :=
    h'.mapMatrix.toMonoidHom.comp (a.r.comp (Subgroup.inclusion a.hK))
  have hψ : ∀ (y : ZMod p) (z : 𝔾 p), z ∈ D₀.K → residue k.O (a.ψ y z : k.O) = 1 := by
    intro y z hz
    rw [← sub_eq_zero, ← map_one (residue k.O), ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact a.ψ_one y z hz
  have hsbar : ∀ g : D.GK, sbar g = (D₀.V₀ ⟨g, a.hK g.2⟩).map j := by
    intro g
    have e : (Subgroup.inclusion a.hK g : D₀.GK) = ⟨g, a.hK g.2⟩ := rfl
    ext x y
    simp only [sbar, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, e]
    rw [a.hr, Setting.V_apply]
    split_ifs
    · simp only [h', j, RingHom.comp_apply, map_mul, MvPowerSeries.map_C]
      rw [hψ _ _ (a.hK g.2), map_one, map_one, one_mul, theta_bar D₀ a.θ a.univ]
    · simp only [map_zero]
  have hρax : ρ.map a.ax = Det.of (a.r.comp (Subgroup.inclusion a.hK)) := by
    refine Det.ext (funext fun g => ?_)
    simp only [Det.map_poly, Det.of_poly]
    exact a.rho g
  have hdetS : ρ.map f = Det.of sbar := by
    have : f = h'.comp a.ax := rfl
    rw [this, ← Det.map_map, hρax, Det.map_of]
  have hspan : Submodule.span L (sbar '' (⊤ : Subgroup D.GK)) = ⊤ := by
    rw [eq_top_iff, ← (hV hSIn p D₀ D a.ext a.hK).1 L j hj]
    refine Submodule.span_mono ?_
    rintro x ⟨g, -, rfl⟩
    exact ⟨g, trivial, hsbar g⟩
  have hirr : ρ.IrreducibleAt ⊤ a.P := by
    have := Det.irreducibleAt_of_span hdetS hspan
    rwa [hf] at this
  obtain ⟨r0, hrep0, htriv0, hdet0⟩ := h01.rep a.P hirr
  let F : Localization.AtPrime a.P →ₐ[X.T] Hat a.P := IsScalarTower.toAlgHom X.T _ _
  let r : MatRep D.GK (ZMod p) (Hat a.P) := r0.map F.toRingHom
  have hdetR : Det.of r = ρ.map (toHat a.P) := by
    show Det.of (F.toRingHom.mapMatrix.toMonoidHom.comp r0) = _
    rw [← Det.map_of, hdet0, Det.map_map]
    rfl
  obtain ⟨e, -, he⟩ := hirr
  refine ⟨r, ⟨⟨hrep0.p_mem, hrep0.cont.map F, fun g hg => ?_⟩, fun g hg => ?_, hdetR, ?_, ?_⟩⟩
  · show F.toRingHom.mapMatrix (r0 g) = 1
    rw [hrep0.unr g hg, map_one]
  · show F.toRingHom.mapMatrix (r0 g) = 1
    rw [htriv0 g hg, map_one]
  · have hu : IsUnit (Gram.gram fun i => r (e i)).det := by
      rw [← Det.gram_of, hdetR, Det.det_gram_map]
      exact ((hHB X.T a.P).2.2.1 _).mpr he
    exact eq_top_iff.2 ((Gram.span_eq_top _ hu).ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))
  · intro g hg x y
    obtain ⟨G, hG, hGn⟩ := exists_G hHB a.P f hf
    let Rb : D.GK →* Matrix (ZMod p) (ZMod p) L := G.mapMatrix.toMonoidHom.comp r
    have hGf : G.comp (toHat a.P) = f := RingHom.ext hG
    have hdetRb : Det.of Rb = ρ.map f := by
      rw [← Det.map_of, hdetR, Det.map_map, hGf]
    have htr : ∀ h, (Rb h).trace = (sbar h).trace := by
      intro h
      rw [← Det.trace_of, hdetRb, hdetS, Det.trace_of]
    have hne : (Gram.gram fun i => Rb (e i)).det ≠ 0 := by
      rw [← Det.gram_of, hdetRb, Det.det_gram_map, ne_eq, ← RingHom.mem_ker, hf]
      exact he
    have hs1 : sbar g = 1 := by
      rw [hsbar g, hg]
      exact Matrix.map_one j (map_zero j) (map_one j)
    have hRb : Rb g = 1 := by
      refine Gram.ext _ (fun a b hab => IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hne hab) fun i => ?_
      rw [← map_mul, one_mul, htr, htr, map_mul, hs1, one_mul]
    apply (hGn _).mp
    have := congrFun₂ hRb x y
    simp only [Rb, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.one_apply_ne hxy]

end ArtinGaloisProofs.CompleteLocalRepresentation

theorem ArtinGalois.ReciprocityTheoremAssembly.r11_rep_holds : ArtinGalois.ReciprocityTheoremAssembly.CompletedRepresentationExists := ArtinGaloisProofs.CompleteLocalRepresentation.main
