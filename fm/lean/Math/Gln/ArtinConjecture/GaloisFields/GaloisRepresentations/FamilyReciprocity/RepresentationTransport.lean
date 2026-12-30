import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.DeterminantTransport
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly

section rep
variable {p : ℕ} [Fact p.Prime] {S S' : Setting p} (hs : Same S S') {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam S k m}
  {Y : Family S'} (φ : Y.𝕋 ≃+* X.T)

theorem isCont_down {L T : Type} [CommRing L] [TopologicalSpace T] [Algebra X.T L] {h : T → L}
    (hc : @IsCont Y.𝕋 _ T L _ _ (((algebraMap X.T L).comp (φ : Y.𝕋 →+* X.T)).toAlgebra.toModule) h) :
    IsCont X.T h := by
  let _ : Algebra Y.𝕋 L := ((algebraMap X.T L).comp (φ : Y.𝕋 →+* X.T)).toAlgebra
  let _ : Algebra X.T Y.𝕋 := (φ.symm : X.T →+* Y.𝕋).toAlgebra
  have _ : IsScalarTower X.T Y.𝕋 L := IsScalarTower.of_algebraMap_eq fun b => by
    simp [RingHom.algebraMap_toAlgebra]
  obtain ⟨N, hN, hm, hcN⟩ := hc
  refine ⟨N.restrictScalars X.T, hN.restrictScalars_of_surjective φ.symm.surjective, hm, fun n t => ?_⟩
  filter_upwards [hcN n t] with s hs
  refine Submodule.smul_induction_on hs (fun a ha y hy => ?_) (fun _ _ h1 h2 => Submodule.add_mem _ h1 h2)
  have e : a • y = (φ a) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  rw [e]
  exact Submodule.smul_mem_smul (jac_pow φ n (Ideal.mem_map_of_mem _ ha)) hy

theorem rep_tr {ρ : Det S'.GK (ZMod p) Y.𝕋} (hE : IrreducibleAndUniqueUpToConjugacy Y ρ) (𝔭 : Ideal X.T) [𝔭.IsPrime]
    (hirr : (tr hs φ ρ).IrreducibleAt ⊤ 𝔭) : ∃ r : MatRep S.GK (ZMod p) (Localization.AtPrime 𝔭),
    r.IsRep X.T S.pR ∧ (∀ g : S.GK, (g : 𝔾 p) ∈ S.levelKer S.pR → r g = 1) ∧
      Det.of r = (tr hs φ ρ).map (algebraMap _ _) := by
  let _ : Algebra Y.𝕋 (Localization.AtPrime 𝔭) :=
    ((algebraMap X.T (Localization.AtPrime 𝔭)).comp (φ : Y.𝕋 →+* X.T)).toAlgebra
  have hirr' : (ρ.map (algebraMap Y.𝕋 (Localization.AtPrime 𝔭))).Irreducible := by
    intro 𝔪 h𝔪
    obtain ⟨e, -, he⟩ := hirr
    refine ⟨fun i => hs.eG (e i), fun _ => Subgroup.mem_top _, ?_⟩
    rw [IsLocalRing.eq_maximalIdeal h𝔪]
    have : (ρ.map (algebraMap Y.𝕋 (Localization.AtPrime 𝔭))).gram (fun i => hs.eG (e i)) =
        ((tr hs φ ρ).gram e).map (algebraMap X.T _) := by
      ext i j
      simp [Det.gram, Det.trace, tr_poly, Polynomial.coeff_map, RingHom.algebraMap_toAlgebra]
    have h2 : (((tr hs φ ρ).gram e).map (algebraMap X.T (Localization.AtPrime 𝔭))).det =
        algebraMap X.T _ ((tr hs φ ρ).gram e).det := (RingHom.map_det _ _).symm
    rw [this, h2, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭]
    exact he
  obtain ⟨r, hr, hrep, hlev, -⟩ := hE.exists_rep (Localization.AtPrime 𝔭) hirr'
  refine ⟨r.pull hs.eG.toMonoidHom, ⟨?_, fun i j => ?_, fun g hg => ?_⟩,
    fun g hg => hlev _ (by rw [← hs.levelKer_eq]; exact hg), ?_⟩
  · have := hrep.p_mem
    rw [mem_nonunits_iff] at this ⊢
    intro hu; apply this
    have := hu.map (φ.symm : X.T →+* Y.𝕋)
    simpa using this
  · have hc : Continuous fun g : S.GK => hs.eG g := hs.continuous_galoisGroupEquiv
    exact isCont_down φ ((hrep.cont i j).comp hc)
  · obtain ⟨w, hw, hI⟩ := hg
    exact hrep.unr (hs.eG g) ⟨w, by rw [← hs.badPlaces_eq_of_same]; exact hw, hI⟩
  · ext1; funext g
    have := congrArg (fun d => d.poly (hs.eG g)) hr
    simp only [Det.map_poly, Det.of_poly] at this
    simp only [Det.of_poly, Det.map_poly, MatRep.pull_apply, tr_poly, Polynomial.map_map]
    exact this.symm

end rep
end ArtinGaloisProofs.ReciprocityGaloisIdentification
