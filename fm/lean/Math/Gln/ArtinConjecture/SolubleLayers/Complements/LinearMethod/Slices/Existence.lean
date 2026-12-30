import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SliceLinear
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (hF : Main.FamilyTheorems)

open ArtinSoluble.L.Cut Main.LayerFamilies in
include hF in
theorem exists_slices {a : M.Y.𝕋W} (ha : a ≠ 0) : ∃ s : M.Slices, s.cut.f a ≠ 0 := by
  have hM := Fam.Partner.moreF
  obtain ⟨h, h0, tow⟩ := PatchedFamilies.sliceLin B hF Δ c G M
  obtain ⟨b, S₀, ⟨ζ, hζ⟩, ne⟩ :=
    have := (hF.f8_0 J _ c _ _ G.fam).1
    have := (Main.LayerFamilies.CompletedScalarExtension.pComplete hM c).1
    exists_slice hF G (mul_ne_zero h0 (M.eW.map_ne_zero_iff.2 ha))
  replace ne := ne_zero_and_ne_zero_of_mul ((S₀.s.map_mul _ _).symm.trans_ne ne)
  obtain ⟨S, ker, tow⟩ := tow b S₀ ne.1
  replace ne : S.s (M.eW a) ≠ 0 := mt (ker _) ne.2
  obtain ⟨_, _, ⟨_, _⟩, l, -, -, he, pm, -⟩ := hF.f11_2a J _ c _ _ _ _ G.axis G.seed b S
  obtain ⟨k, _, _, _, ax, α, ai, af, la, e, -, of, o⟩ := ArtinSoluble.L.Cut.axis M.toMain hF hM S
  obtain ⟨n, hn⟩ := ArtinSoluble.L.Cut.exists_pow b.fin
  obtain ⟨T, hT⟩ := tow
  obtain ⟨f, hf⟩ : ∃ f : M.Y.𝕋W →+* S.Λ, ∀ t, S.s (M.eW t) = f t := ⟨S.s.comp M.eW.toRingHom, fun _ => rfl⟩
  have io : Function.Injective (ArtinGalois.Fam.oW b.c') := fun x y e => Subtype.ext ((ArtinGalois.Fam.cstQ J.p).injective (congrArg Subtype.val e))
  have mu : ∃ ζ : S.Λ, IsPrimitiveRoot ζ J.p :=
    ⟨_, ((hζ.map_of_injective io).map_of_injective (FaithfulSMul.algebraMap_injective b.c'.WW (G.A.IW b.c'))).map_of_injective S.inj⟩
  let A : R.SliceRing J.p M.S.d :=
    { Λ := S.Λ, algebra := ((f.comp (algebraMap M.Y.𝕋 _)).comp (algebraMap ℤ_[J.p] _)).toAlgebra, 𝔓 := S.P, height_eq := he, p_mem := pm, 𝔽 := k,
      axis := ax, axis_injective := ai, axis_finite := af }
  have lf : IsLocalHom f := ⟨fun t u => M.eW.symm_apply_apply t ▸ (l.1 _ ((hf t).symm ▸ u : IsUnit (S.s (M.eW t)))).map M.eW.symm⟩
  have δ := δ_pow M.toMain S hn
  simp only [hf] at δ e ne
  let m : Maps M.Y A n := ⟨f, lf, δ, α, la, e, of, o⟩
  have tl := tLaws M.toMain hF hM M.hecke
  obtain ⟨X, _, C, E, i, fe, ae⟩ := m.exists_principal tl mu
  exact ⟨⟨m.slice, m.cut tl mu, T, X, C, E, i, fe, ae, b, S, .refl _, hf, fun _ => .rfl, hn, hT⟩,
    (DFunLike.congr_fun fe a).trans_ne ((map_ne_zero_iff _ i).2 ne)⟩

end ArtinSoluble.L.Model
