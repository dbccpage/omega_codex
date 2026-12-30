import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.RibbonTheorem
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.Main
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HartogsPoints
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
namespace Ctx.Ok
variable {X : Ctx W A} (ok : X.Ok) (s : IsSeg D 0 n b)
include ok s

theorem ribbon : ∀ᶠ S in high A, IsRibbon (uP (OO W) D Empty n).w (X.C n b · S) (X.PlainLocus n b S) ∧ ∀ m, IsNoetherianRing (_ ⧸ onC X.V S m n b) ∧
    X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n) ∧ (X.C n b m S).comap (plainDataHom _ D n) = X.𝔱.families X.𝔜 0 n b S m :=
  ArtinAllFieldsProofs.SmoothnessBaseChangeDescent.ribbon_full ok s

variable (X n b S) in
structure _root_.ArtinAllFields.EF.Rat.Ctx.Smooth (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) : Prop where
  prime : 𝔭.IsPrime
  ge : X.B.P 0 n b S ≤ 𝔭
  char : (p : PlainUniversalRingEmpty (OO W) D n) ∉ 𝔭
  reg : RegAt (X.PlainLocus n b S) (overK 𝔭)
  flat : FlatAt (uP (OO W) D Empty n).w (X.C n b · S) (overK 𝔭)
  cut : ∀ m, ∃ f ∉ overK 𝔭, ∀ r ∈ X.C n b m S, f * r ∈ onC X.V S m n b
  calm : X.IsRegularParallelLift n b S 𝔭
  pure : InCodimOne (X.PlainLocus n b S) (overK 𝔭) fun 𝔯 => ∃ 𝔮 : Ideal _, RankInduction₂.Nice (X.Y n b S) 𝔮 (X.𝔜.pt 0 n) ∧ 𝔮.comap (plainToLadder _ D n) = 𝔯 ∧ X.PureAt n b S 𝔮

theorem smooth : ∀ᶠ S in high A, X.Smooth n b S (X.B.P 0 n b S) ∧ ∀ b' ∈ [b, n + 1 + b], X.Smooth _ b' S (X.B.Z 0 n b S) :=
  have k {n b S 𝔭} (h : ThinPolynomials.Site X b S 𝔭) : X.Smooth n b S 𝔭 := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  (ThinPolynomials.site ok ok.ribbon s).mono fun _ h => ⟨k h.1, fun _ m => k (h.2 _ m)⟩

theorem two : ∀ᶠ S in high A, let P := uP (OO W) D Unit (n + n + 1)
    let 𝔷 := (overK (X.B.Z 0 n b S)).comap (Pl.hom (OO W) (⟨(uP (OO W) D Empty _).toSol, 0, (uP (OO W) D Empty _).r⟩ : Pl D Unit (n + n + 1) _))
    𝔷.IsPrime ∧ ∃ J ≤ 𝔷, IsRibbon P.w (fun m => sat (turnPairClosureIdeal X.V S m n b ⊔ .span {r | ∃ v i, r = (P.j v).e i ∨ ∃ g, r = (P.c v g).e i}) 𝔷) J ∧
      J.comap (((P.toChain 0).hom _).comp (plainDataHom _ D _)) = RankInduction₂.hecke ((RankInduction₂.split D b n).locus (X.𝔜.pt 0 _) S) := by
  have s₁ : IsSeg D 0 (n + n + 1) b := ⟨s.1, s.2.trans ⟨2, by omega⟩, s.3, by have := s.4; omega⟩
  have s₂ : IsSeg D 0 (n + n + 1) (n + 1 + b) := ⟨s.1, s₁.2, dvd_add s.2 s.3, by have := s.4; omega⟩
  filter_upwards [Two.high_main ok.under ok.loc s, ok.smooth s, ok.ribbon s₁, ok.ribbon s₂] with S h ⟨_, sm⟩ r₁ r₂
  have a := sm b (by simp); have c := sm (n + 1 + b) (by simp)
  have := h (.of (a.prime.comap _) r₁.1 (fun _ => le_sat r₁.1.prime) (fun m => (r₁.2 m).2.1) a.flat a.cut) (.of (a.prime.comap _) r₂.1 (fun _ => le_sat r₂.1.prime) (fun m => (r₂.2 m).2.1) c.flat c.cut)
  rw [Two.put, Two.inc] at this
  exact ⟨(a.prime.comap _).comap _, this⟩
end Ctx.Ok

end ArtinAllFields.EF.Rat
