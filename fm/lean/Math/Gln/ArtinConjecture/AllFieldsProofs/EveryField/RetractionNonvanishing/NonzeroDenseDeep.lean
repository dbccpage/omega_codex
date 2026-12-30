import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.UniversalTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.PushforwardDensity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.DeepTranslates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}


variable (t j) in
theorem nonzero_dense_d_of
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (fld : IsField A) (dp : S.DeepLE T)
    (ne : ∃ r : CyclotomicRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0) : Dense {r : CyclotomicRetraction 𝒯 X S T | r.1.xi t j x f c ≠ 0} := by
  let _ := fld.toField
  obtain ⟨r₀, hr₀⟩ := ne
  obtain ⟨s, a, l, H⟩ := Univ.xi_expand_d t j hisRep hhere haway hpos h k dp r₀
  obtain ⟨γ, hdγ, hγ⟩ := k.moves
  obtain ⟨e₀, he₀⟩ := IsFiniteZpModule.exists_zpow (p := p) γ
  have he : 𝒯.d (e₀ (.ofAdd 1)) = 1 := by rw [he₀]; exact hdγ
  let Fh : 𝕀 R 𝒯.G →+* A := f.comp (inc R _)
  have hof : Fh (Iwasawa.of _ γ) = f (Iwasawa.of _ γ) := by simp [Fh, inc]
  have hγF : ∀ n : ℕ, 0 < n → Fh (Iwasawa.of _ γ) ^ n ≠ 1 := fun n hn e1 => by
    have hu := hγ n hn
    rw [← hof, e1, sub_self] at hu
    exact not_isUnit_zero hu
  have hz : ∀ r : CyclotomicRetraction 𝒯 X S T, r.1.xi t j x f c = 0 ↔
      ∑ g ∈ s, a g * Fh (Iwasawa.push (PowerSeries R) r.1.φ (l g)) = 0 := by
    intro r
    obtain ⟨w, hw⟩ := H r
    rw [hw]
    have hw0 : f (inc R _ w) ≠ 0 := (w.isUnit.map (f.comp (inc R _))).ne_zero
    constructor
    · intro e0; exact (mul_eq_zero.1 e0).resolve_left hw0
    · intro e0; rw [show (∑ g ∈ s, a g * f (inc R _ (Det.pu (PowerSeries R) r.1.φ (l g)))) = 0 from e0, mul_zero]
  rw [dense_iff_inter_open]
  rintro U hU ⟨r₁, h₁⟩
  by_contra hne
  have hU0 : ∀ r ∈ U, r.1.xi t j x f c = 0 := fun r hr => by_contra fun h' => hne ⟨r, hr, h'⟩
  obtain ⟨N, hN⟩ := RetractionTranslatesDensity.ballD hU h₁ r₀ he
  have key := DenseH.dense_core Fh γ hγF s a l r₀.1.φ r₁.1.φ e₀ he₀ N fun ψ => by
    have := (hz _).1 (hU0 _ (hN ψ))
    rwa [RetractionTranslatesDensity.mulDiffD_φ] at this
  exact hr₀ ((hz r₀).2 key)

end ArtinAllFieldsProofs.RetractionZeroLocus
