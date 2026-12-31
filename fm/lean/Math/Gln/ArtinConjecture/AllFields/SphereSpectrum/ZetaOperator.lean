import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Ch ArtinAllFields.Cx
variable {p : ℕ} (N : ℕ) [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {W k G : Type} [CommRing W] [Algebra ℤ_[p] W] {κ : ArtinAllFields.Pat.KroneckerClassFamily E W} (s : κ.Std)
  (F : Fld E) (m : ℕ) [Field k] [CharP k p]

theorem isBase (φ : ArtinSoluble.Z.K.Witt p →+* k) : BrauerQuotient.IsBase (F.side m) s.X.conn (φ.toMonoidHom.comp s.χ) (φ ∘ s.μ) := by
  obtain ⟨_, _, B, t, u, -⟩ := (s.katz.isSczech s.quad).exists_small s.quad (s.katz.hasResidue s.quad) 1 one_ne_zero
  obtain ⟨ζ, z⟩ := (F.side m).mu
  refine ⟨CharP.cast_eq_zero .., s.quad.rank, ?_, s.side F m, fun a => ?_, B, t, u.map φ⟩
  · obtain ⟨v, m'⟩ := s.side F m ▸ (F.side m).nonempty.1
    first | exact ⟨_, m'⟩ | exact m'.imp fun _ => And.left
  · simpa [sub_eq_zero] using map_dvd φ (s.quad.eps_one z a)

variable [IsAlgClosed k] [StableData p] [Stable p] [Group G] [MulSemiringAction G (F.StageField m)] [SMulCommClass G s.E₀ (F.StageField m)] {S} (h : IsGalLev G (F.side m) S)

include h in
theorem isSphKer_std [Algebra (ZMod p) k] [NumberField.IsTotallyComplex (F.StageField m)] (φ : ArtinSoluble.Z.K.Witt p →+* k) :
    OrientedSphereDiagram.IsSphKer (N := N) (G := G) (F.side m) S (stdKer (s.basis F m) s.κ₀ φ) := by
  have := s.X.isCM
  refine OrientedSphereDiagram.isSphKer s.quad (Kron.RestrictionOfScalars.mapKron s.κ₀ φ) ((s.symbol Unit).imp fun u w => ?_) h (isBase s F m φ) (isKerOf_stdKer _ _ _ (s.symbol _))
  refine ⟨(w.dist.map φ.toAddMonoidHom).congr fun U _ => ?_, fun U t => .trans ?_ ((congrArg φ (w.pi U t)).trans (map_prod ..))⟩ <;>
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Kron.cube, Kron.kuhn, map_mul, map_intCast, map_sum, map_zsmul] <;> rfl

theorem exists_zetaOperator_isKerOf (φ : W →+* k) : ∃ Z : SphericalZetaLift h fun t U => φ (Zeta.kernel (κ F m) N N t U),
    BrauerQuotient.IsKerOf s.X.conn ((φ.comp s.e.toRingHom).toMonoidHom.comp s.χ) (φ.comp s.e.toRingHom ∘ s.μ) Z.e := by
  let _ := ZMod.algebra k p
  have := (F.side m).totallyComplex
  have he := h.isCocycle_stdKer (N := N) (b := s.basis F m) s.quad s.symbol (s.side F m) (φ.comp s.e.toRingHom)
  obtain ⟨f, hf, z⟩ := h.exists_isZetaOf (s.res F m) s.e.toRingHom (s.eq F m) φ he
  exact ⟨⟨f, _, hf, he, z, ZetaOperator₂.isSphZeta h hf he (isSphKer_std N s F m h _)⟩, isKerOf_stdKer _ _ _ (s.symbol _)⟩

end ArtinAllFields.SphereSpectrum
