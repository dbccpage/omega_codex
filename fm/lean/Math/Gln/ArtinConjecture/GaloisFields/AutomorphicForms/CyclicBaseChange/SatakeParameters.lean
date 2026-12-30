import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.GaloisTower
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.F8B_loc
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)

theorem ovDeg_under {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (w' : RamanujanSelberg.Pl K') :
    letI := alg h
    ArtinGalois.Fam.LiesOverWithResidueDegree w' (w'.under (𝓞 K)) (w'.asIdeal.inertiaDeg (𝓞 K)) := by
  letI := alg h
  refine ⟨liesOver_under₄ h w', ?_⟩
  haveI : w'.asIdeal.LiesOver (w'.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 K') (w'.under (𝓞 K)).asIdeal w'.asIdeal).symm

section
variable {F : Fld} [NumberField F]

theorem cuspForm_mem_formSpace_self {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h ↦ h⟩

theorem satAt_self {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : ArtinGalois.Fam.SatAt v φ a :=
  ⟨φ, cuspForm_mem_formSpace_self hc hs, hc.ne, h⟩

theorem satake_of_isobaric_one_member_unitary (S : RamanujanSelberg.RealIsobaricSum F) (hr : S.r = 1) (hu : S.Unitary) {v : RamanujanSelberg.Pl F} {b : Multiset ℂ}
    (h : S.HasIsobaricSatakeParameters v b) : RamanujanSelberg.Sat v (S.f ⟨0, by omega⟩).φ b := by
  obtain ⟨c, hc, rfl⟩ := h
  have e : ∀ i : Fin S.r, i = ⟨0, by omega⟩ := fun i ↦ Fin.ext (by have := i.2; omega)
  have hs : (∑ i, (c i).map fun z : ℂ ↦ z * (RamanujanSelberg.q v ^ (-S.x i) : ℝ)) = c ⟨0, by omega⟩ := by
    rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun i hi ↦ absurd (e i) hi), hu]
    simp
  rw [hs]
  exact hc _

instance subsingleton_gl0 (R : Type) [CommRing R] : Subsingleton (GL (Fin 0) R) :=
  ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩

theorem sat_zero (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F 0 → ℂ) : RamanujanSelberg.Sat v φ 0 := by
  refine ⟨rfl, fun k _ g ↦ by rw [Subsingleton.elim (g * RamanujanSelberg.finitePlaceEmbedding v k) g], fun ϖ _ i hi g ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  have ho : MulAction.orbit (RamanujanSelberg.KO v 0) ((RamanujanSelberg.blockScalarDiagonal 0 ϖ : GL (Fin 0) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v 0) =
      {((RamanujanSelberg.blockScalarDiagonal 0 ϖ : GL (Fin 0) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v 0)} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, fun _ _ ↦ Subsingleton.elim _ _⟩
  unfold RamanujanSelberg.hecke
  rw [ho, finsum_mem_singleton, Subsingleton.elim (g * _) g]
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]
end

end ArtinGaloisProofs.F8B_loc
