import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlockParts
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule

def ExistsWildPlacesOffSet : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫),
  ∃ (V' : An.Places p 𝔫.K) (e : V'.ι ≃ EveryFieldAutomorphy.PrimeOutsideSet D), V'.set = ArtinAllFields.Cx.wild p 𝔫.K \ V.set ∧
    (∀ u, ∃ P, D.K.prime (.ofQ p P) = (e u).1.1 ∧ 𝔫.pl (e u).1.1 0 = V'.pl u) ∧
    (∀ u, V'.s u = ArtinAllFields.Gal.up (e u).1.1) ∧
    ∀ E : PField p, (∀ (σ : Sh.FieldType₂ 𝔫.fld →ₐ[ℚ] PadicAlgCl p) (a : Sh.FieldType₂ 𝔫.fld), σ a ∈ E) →
      ∀ u, ∀ a ∈ NormalClosureIntegers (V'.𝒦 u), a ∈ E

def IntegersMapIntoFamily : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : PField p) (B : Dom E) (b : B.Pt) (K : PField p),
  (∀ a ∈ NormalClosureIntegers K, a ∈ E) → ∃ j : NormalClosureIntegers K →+* B, ∀ a, b.f (j a) = a

def ConstantLiftOnWildPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  ∀ (L : V.Lift S δ x 0), IsConst V L → ∀ (V' : An.Places p 𝔫.K) (e : V'.ι ≃ EveryFieldAutomorphy.PrimeOutsideSet D),
  (∀ u, ∃ P, D.K.prime (.ofQ p P) = (e u).1.1 ∧ 𝔫.pl (e u).1.1 0 = V'.pl u) →
  (∀ u, V'.s u = ArtinAllFields.Gal.up (e u).1.1) → ∀ (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B) (i : Sh.StageIndex₂),
  ∃ aa : V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ,
    V'.IsOrd V.𝒱 (kOff 𝔫 V V') (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 𝔫.X (𝔫.stageCharacter₂ L.y.st i) aa

theorem join (h1 : ExistsWildPlacesOffSet) (h2 : IntegersMapIntoFamily) (h3 : ConstantLiftOnWildPlaces) : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.OrdinaryAtOffPlaces := by
  intro p _ D 𝔫 V S _deep δ x _lq _inr hδ L hL
  obtain ⟨V', e, hset, hpl, hs, hOK⟩ := h1 p D 𝔫 V
  choose jB hjB using fun u => h2 p L.E L.B L.b (V'.𝒦 u) (hOK L.E hL.2 u)
  choose aa haa using h3 p D 𝔫 V S δ x hδ L hL V' e hpl hs jB
  exact ⟨V', jB, aa, hset, hjB, haa⟩

end ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlockParts
