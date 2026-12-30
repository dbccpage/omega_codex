import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AlphabetProperties
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Family
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FlatPurity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Modulus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwistInvariance
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaugeSlice
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open Gal Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls}
  {a n k b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {𝔜 : Chain (OO W) A} {𝔩 : Ideal (𝔹 (OO W) D)}

variable (𝔷 𝔜 𝔩) in
structure Footed : Prop extends Uniserial 𝔩 where
  out : ∃ S 𝔣, D.IsLevel A.set S ∧ Foot 0 (𝔜.pt 0 (2 * D.b)) S 𝔣 ∧ ∃ᶠ T in high A, ∃ 𝔭 ≤ 𝔣, Nice ((blk D 0).locus (𝔜.pt 0 _) T) 𝔭 (𝔜.pt 0 _) ∧
    Whole 0 𝔭 ∧ 𝔭.comap (blockMap _ D _ 0) = 𝔩 ∧ 𝔱.NotBad _ 0 T (𝔷.free _ T) (𝔜.pt 0 _) 𝔭

private theorem leg : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩

private theorem twice (s : IsSeg D a k b) : IsSeg D a (k + k + 1) b ∧ IsSeg D a (k + k + 1) (k + 1 + b) := by
  have := s.le
  have l : D.N ∣ k + k + 1 + 1 := (s.len.add s.len).trans (dvd_of_eq (by omega))
  exact ⟨⟨s.start, l, s.block, by omega⟩, s.start, l, s.len.add s.block, by omega⟩

private theorem both {P : ℕ → Prop} (x : P a) (y : P b) : ∀ c ∈ [a, b], P c := by simp [x, y]

namespace Input
variable (h : Input 𝔜 𝔷)
include h

theorem isFamily (s : IsSeg D a n b) : ∀ᶠ S in high A, IsFamily (𝔱.families 𝔜 a n b S) (𝔜.pt a n) b S := by
  filter_upwards [h.output.generic s] with S G
  obtain ⟨r, -, f⟩ := G.ribbon rfl
  exact ⟨r, fun m => (f m).1, fun m => (f m).2, fun ψ x y d u v => 𝔱.twist_family G.base G.level G.unob G.fits x y u v⟩

theorem exchange (s : IsSeg D a k b) : ∀ᶠ S in high A, 𝔱.Exchange ((𝔷.zetaAlphabet true S).set _) (𝔜.pt a (k + k + 1)) b := by
  obtain ⟨s₁, s₂⟩ := twice s
  filter_upwards [𝔱.exchange (𝔜.base a _) s.le, h.pureSteps s₁, h.output.generic s₁, h.output.generic s₂,
    h.output.notBad (j := k) s₁ (.inr s.le), h.output.notBad (j := k) s₂ (.inl (by omega))] with S e st G₁ G₂ n₁ n₂
  exact e _ (by rintro _ ⟨l, rfl⟩; exact (𝔷.zetaAlphabet true S).letter _ l) G₁.line st (both ⟨G₁.lineY, n₁⟩ ⟨G₂.lineY, n₂⟩)

theorem segmentFamilies : LadderSegmentFamilies 𝔜 (𝔱.families 𝔜) where
  family := h.isFamily
  level := h.output.level
  glue := h.output.glue
  pure := h.output.pure
  exchange {a k b} s := by
    obtain ⟨s₁, s₂⟩ := twice s
    filter_upwards [h.exchange s, h.output.generic s₁, h.isFamily s₁, h.isFamily s₂, h.output.pure s b (by simp),
      h.output.pure s (k + 1 + b) (by simp)] with S e G f₁ f₂ p₁ p₂
    exact 𝔱.ribbonAt_exchange G.base s.le G.level G.unob e (I := fun b => 𝔱.families 𝔜 a _ b S) rfl (both ⟨f₁, p₁.2⟩ ⟨f₂, p₂.2⟩)

theorem reached (f : Footed 𝔷 𝔜 𝔩) : Reached 𝔜 (𝔱.families 𝔜) 𝔩 := by
  obtain ⟨S, 𝔣, hS, ft, H⟩ := f.out
  refine ⟨f.1, 0, dvd_zero _, (H.and_eventually ((h.output.generic ArtinAllFields.EF.RankInduction₂.Purity₃.leg).and (h.output.alone hS ft))).mono ?_⟩
  rintro T ⟨⟨𝔭, l, N, w, e, nb⟩, G, al⟩
  have ch : (p : 𝒰 (OO W) D.K _) ∉ 𝔭 := fun c => f.char (by rwa [← e, Ideal.mem_comap, map_natCast])
  refine ⟨𝔭, N, w, e, fun 𝔮 q ge le c => ?_⟩
  have all : (blk D 0).all _ _ T ≤ 𝔮 := (G.unob.nice (G.unob.at_of_std (𝔠 := blk D 0) (b := 0) ⟨fun _ _ _ => rfl, fun _ => False.elim⟩)).ge.trans ge
  have P := al 𝔮 q ge (le.trans l) c (fun x => ch (le x)) (fun j x => w j (by omega) (by omega) (le x)) fun x =>
    ZetaOperatorFamily.not_bad le_rfl G.1 G.1 G.fits G.lineY N ch nb (by apply LevelAlphabet.Bad.mono (𝔭 := 𝔮) (A := A) <;> first | assumption | exact G.1 | exact G.fits | exact ⟨q, all, le⟩)
  exact G.flat rfl P.inner P.alone P.good

theorem ladder (f : Footed 𝔷 𝔜 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ V, IsLocal V 𝔩 ∧ InSlice γ V ∧ (Always A fun a n b S => ∀ m, Into (𝔱.families 𝔜 a n b S) V (𝔜.pt a n) b S m) ∧
      ∀ u χ, 𝔱.IsChi u χ → ∀ g m, ((uB (OO W) D).c (𝔱.V.idx u) g).det -
        Ser.ev _ (fun _ => (uB (OO W) D).w) (χ (cond (𝔱.V.s u) g g⁻¹)) * ∏ i, (uB (OO W) D).δ (𝔱.V.idx u) g i ∈ V m := by
  obtain ⟨V, l, s, i⟩ := h.segmentFamilies.ladder_slice γ (h.reached f) hγ
  obtain ⟨S, G, j⟩ := ((h.output.generic ArtinAllFields.EF.RankInduction₂.Purity₃.leg).and (i ArtinAllFields.EF.RankInduction₂.Purity₃.leg)).exists
  exact ⟨V, l, s, i, fun u χ c g m => c.det_local G.base G.level G.unob G.fits g ⟨l.1, l.ge, l.1.flat⟩ (j m)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.Input
