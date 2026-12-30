import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularRepresentations.RetractionTwists
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable (t j)
variable {x : MatRep F.G (Fin N) R} {k : Type} [Field k] {f : Iwasawa (𝕆 R) 𝒯.G →+* k} {c : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) k}
  (h : Good X S x) (hc : IsHalf x f c) (tri : ∀ g a b, b < a → f (algebraMap R _ (x g a b)) = 0)
include h hc tri

theorem often_xi_of_tri (gr : ∀ i, grRank (atU f) (locTw 𝒯.π (cpt x u)) c i ≤ Module.finrank ℚ_[p] u.K / 2 + 1)
    (reg : ∀ i, ∀ e ≤ 1, ∃ g, atU f (locTw 𝒯.π (cpt x u) g i i - padicIntHom p _ (fixingCyclotomicCharacter g) ^ e) ≠ 0) : Most 𝒯 X S fun _ r => r.xi t j x f c ≠ 0 := by
  obtain ⟨T, ⟨r, -⟩, dp⟩ := ((eventually_mods_nonempty_uRetr₂ (𝒯 := 𝒯) h.fld h.fixed h.le le_rfl).and eventually_deepLE_mods).exists
  obtain ⟨R', _, _, _, x', j', f', a, tri, dg, ok, h', e, γ, H⟩ := TriangularRepresentations.reduce t j h hc tri reg dp.le r
  filter_upwards [eventually_deepLE_mods, TriangularRepresentations.most tri dg ok h' dp.le r (fun i => by rw [e, ← TriangularRepresentations.grRank_eq]; exact gr i) (by simp only [γ]; exact hc.moves)] with T dp m
  exact m.mono fun r => mt (H T dp.le r.1).2

theorem Retr.xi_eq_zero (gr : grRank (atU f) (locTw 𝒯.π (cpt x u)) c ⊤ ≤ Module.finrank ℚ_[p] u.K / 2)
    (reg : ∀ i, ∀ e ≤ 1, ∃ g, atU f (locTw 𝒯.π (cpt x u) g i i - padicIntHom p _ (fixingCyclotomicCharacter g) ^ e) ≠ 0) (l : S ≤ T) (r : Retr 𝒯 X T) : r.xi t j x f c = 0 := by
  obtain ⟨R', _, _, _, x', j', f', a, tri, dg, ok, h', e, -, H⟩ := TriangularRepresentations.reduce t j h hc tri reg l r
  exact (H T l r).1 (TriangularRepresentations.zero tri dg ok (h'.toSmall.mono l) r (by rw [e, ← TriangularRepresentations.grRank_eq]; exact gr))

end ArtinAllFields.EF.Companions₂
