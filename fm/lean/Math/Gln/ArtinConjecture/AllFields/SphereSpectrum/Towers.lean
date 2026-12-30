import Gln.ArtinConjecture.AllFields.SphereSpectrum.Towers.Part01
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Towers.FirstTermTower
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Join
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Points
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld BaseChange₃ Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O]

lemma CompletedTowers.onFlags_mapCoeff {F : Fld E} (S : F.Lev) {N} {W : Type} [CommRing W] [IsCoef p W] (f : O →+* W) (μ) :
    S.onFlags W N (mapCoeff _ f μ) = mapCoeff _ f (S.onFlags O N μ) := by
  have := FFinite.of_completeNoetherianLocal p O
  have : IsAdicComplete (Ideal.span {(p : Iwasawa W (S.Tor N))}) (Iwasawa W (S.Tor N)) := PComplete.out
  refine RingHom.congr_fun ((IsPatch.iwasawa (S.Tor N) (Top.Gen.etale_coef O)).ext (x := (S.onFlags W N).comp (mapCoeff _ f))
    (y := (mapCoeff _ f).comp (S.onFlags O N)) _ (Ideal.le_radical (Ideal.mem_span_singleton_self _)) (fun t => ?_) fun b => ?_) μ
  · simp [S.onFlags_of, Algebra.smul_def]
  · have := map_dvd (mapCoeff _ f) (S.dvd_onFlags b)
    rw [map_natCast, map_sub] at this
    simpa [Ideal.mem_span_singleton] using (S.dvd_onFlags (mapCoeff _ f b)).sub this

theorem _root_.ArtinAllFields.GaloisLifts.HasLadders.hasTowers {Pa : CyclicPatchedModules.Patched E O} (lad : GaloisLifts.HasLadders Pa) (H : Pa.Imports) : HasTowers Pa := by
  intro L le S N n s T W ν rot R _ _ _ x hx κ _ _ _ y teich int j j0
  obtain ⟨K, _, _, ι, η, hη⟩ := CompletedTowers.exists_ultraPt (WittVector.constantCoeff.comp y)
  have := charP_of_injective_ringHom ι.injective p
  have : IsCoef p (WittVector p K) := FormalExpansion.isCoef_witt p K
  have := FormalExpansion.isCoef_witt p κ
  have h := CompletedTowers.h1 η ((WittVector.map ι).comp y) hη H W x hx
    (fun t => (congrArg (WittVector.map ι) (teich t)).trans (WittVector.map_teichmuller ..))
    fun k l I c => int k l I ⟨c.1, fun a m => Units.ext (ι.injective ((congrArg Units.val (c.2 a m)).trans ι.map_one.symm))⟩
  obtain ⟨K', _, _, _, ι', X, hX⟩ := lad (fun _ => T) (fun k l => (hx k l).1.toFull.ample) (fun _ => ⟨.id _, fun _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ => rfl) ⟨0, fun _ _ => rfl⟩ ν (fun _ => rot) _ h j j0
  obtain ⟨Z, hZ⟩ := CompletedTowers.exists_tower (L 0).odd X j
  refine ⟨K', _, ‹_›, ‹_›, ι'.comp ι, _, _, Ideal.Quotient.mk (.span {(p : WittVector p K') ^ j}), Z,
    ⟨WittVector.irreducible p, by omega, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩, fun k l e Λ hΛ => ?_⟩
  refine (congrArg _ ?_).mp (hZ k l Λ (hX k l e) (congrArg SetLike.coe hΛ))
  simp only [Ideal.map_map]
  refine congrArg (Ideal.map · _) (RingHom.ext fun μ => ?_)
  simp only [RingHom.comp_apply]
  rw [← mapCoeff_mapCoeff, CompletedTowers.onFlags_mapCoeff, mapCoeff_mapCoeff]
  rfl

end ArtinAllFields.SphereSpectrum
