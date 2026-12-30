import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L

theorem assemble (hLift : FrameLift) (hOcc : OccurringLiftIsPresent) (h12 : Step12) (h34 : Step34) (hTC : SettingFieldTotallyComplex) (hU : UnrOff) (h5 : Step5)
    (hW3 : W3) :
    ∀ {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev}, S.IsDeep →
    ∀ (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
    IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
    (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
    V.Ψ S 𝒱' δ x 0 → Aut D x := by
  intro p _ D 𝔫 V S deep 𝒱' δ x hx unr wt h ι K _ r hι hK hrep hxr hpure
  have := hTC p D K hK
  obtain ⟨L, hc, hocc⟩ := hLift p D 𝔫 V S deep 𝒱' δ x hx unr wt h
  refine h5 p D (2 * D.b) ι K r hι hK hrep (hU p D K (2 * D.b) x r hK hrep unr hxr) hpure ?_
  intro Sj hSj
  by_contra hiso
  exact hOcc p D 𝔫 V S δ x 0 L 𝒱' hocc (h12 hW3 p D 𝔫 V S deep 𝒱' δ x hx unr wt L hc hocc ι hι
    (h34 p D 𝔫 V S deep 𝒱' δ x hx unr wt h ι K r hι hK hrep hxr Sj hSj hiso))

example (hLift : FrameLift) (hOcc : OccurringLiftIsPresent) (h12 : Step12) (h34 : Step34) (hTC : SettingFieldTotallyComplex) (hU : UnrOff) (h5 : Step5) (hW3 : W3)
    {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev} (deep : S.IsDeep)
    (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x) (hx : IsLiftQ x)
    (unr : ∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1)
    (wt : ∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i)
    (h : V.Ψ S 𝒱' δ x 0) : Aut D x :=
  assemble hLift hOcc h12 h34 hTC hU h5 hW3 V deep 𝒱' δ x hx unr wt h

end ArtinAllFieldsProofs.EfAuto
