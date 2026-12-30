import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.UniversalSolutionMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.le_of_regAt {R : Type} [CommRing R] {I 𝔭 : Ideal R} (h : RegAt I 𝔭) : I ≤ 𝔭 := by
  obtain ⟨hp, hreg⟩ := h
  intro y hy
  by_contra hn
  have hu : IsUnit (algebraMap R (Localization.AtPrime 𝔭) y) :=
    IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨y, hn⟩ : 𝔭.primeCompl)
  have htop : I.map (algebraMap R (Localization.AtPrime 𝔭)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hy) hu
  have := hreg.toIsLocalRing
  have : Nontrivial (Localization.AtPrime 𝔭 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔭))) := inferInstance
  rw [Ideal.Quotient.nontrivial_iff] at this
  exact this htop

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.codim_self {R : Type} [CommRing R] {I : Ideal R} (h : I.IsPrime) : codim I I ≤ 1 := by
  unfold codim
  rw [Ideal.map_quotient_self]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 h.ne_top
  rw [Ideal.height_bot]
  exact zero_le_one

variable {X : Ctx W A}

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.gen_nonempty {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hs : X.Smooth n b S 𝔭)
    (prime : (X.PlainLocus n b S).IsPrime)
    (hC : X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n)) (hm : 0 < m) : Nonempty (X.Gen n b m S) := by
  have hle : X.PlainLocus n b S ≤ overK 𝔭 := ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.le_of_regAt hs.reg
  obtain ⟨𝔮, -, -, pure⟩ := hs.pure (X.PlainLocus n b S) prime le_rfl hle (ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.codim_self prime)
  obtain ⟨R, _, _, g, val, hmax, hker, hcomp, -⟩ := pure m hm
  refine ⟨{ R := R, x := g.comp (plainToLadder (OO W) D n).toRingHom, val := val, pt := ?_, ker := ?_, comp := ?_ }⟩
  · rw [← Ideal.comap_comap, hmax]; rfl
  · rw [hC, ← RingHom.comap_ker, hker]; rfl
  · have e : (g.comp (plainToLadder (OO W) D n).toRingHom).comp (plainDataHom (OO W) D n).toRingHom = g.comp (RankInduction₂.data (OO W) D.K n).toRingHom := by
      rw [RingHom.comp_assoc, ← ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap.plainToLadder_comp_dataP]; rfl
    rw [e]; exact hcomp

end Ctx
end ArtinAllFields.EF.Rat
