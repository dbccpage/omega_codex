import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}


def genericCocycleSpan (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) (r : MatRep K.fixingSubgroup (Fin N) Λ) {k : Type} [Field k]
    (f : C⟦X⟧ →+* k) : Submodule k (K.fixingSubgroup → Fin N → k) :=
  Submodule.span k (Set.range fun (z : contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅) g => (f.comp (γ.tay pt)) ∘ z.1 g)

def genJet (γ : Path 𝒯 t C m) (e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C) {k : Type} [Field k]
    (f : C⟦X⟧ →+* k) (a : cmType K t × Fin N) : K.fixingSubgroup → Fin N → k :=
  fun g j => f (γ.jet fun χ => e χ a g j)

theorem tay_algebraMap (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) (x : Λ) :
    γ.tay pt (algebraMap Λ (Iwasawa Λ 𝒯.G) x) = PowerSeries.C (ι x) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  show γ.jet (fun χ => pt.evHom χ (algebraMap Λ _ x)) = _
  have e : ∀ χ : Chars 𝒯.G C, ev ι (algebraMap Λ (Iwasawa Λ 𝒯.G) x) χ = ι x := fun χ => ev_algebraMap (p := p) ι x χ
  simp only [IsPoint.evHom_apply, e]
  exact γ.jet_const _

omit [Fact (7 ≤ p)] [NeZero N] [FiniteDimensional ℚ_[p] K] [HasQuad K] [IsCNL Λ] [PComplete p Λ] in
theorem locTw_apply (r : MatRep K.fixingSubgroup (Fin N) Λ) (g : K.fixingSubgroup) (l j : Fin N) :
    locTw 𝒯.π r g l j = ((Iwasawa.univChar Λ 𝒯.G (𝒯.π g) : (Iwasawa Λ 𝒯.G)ˣ) : Iwasawa Λ 𝒯.G) * algebraMap Λ _ (r g l j) := by
  rfl

omit [NeZero N] in
theorem tay_locTw_tri (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ}
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (g : K.fixingSubgroup) {l j : Fin N} (h : j < l) :
    γ.tay pt (locTw 𝒯.π r g l j) = 0 := by
  rw [locTw_apply, map_mul, tay_algebraMap]
  have : ι (r g l j) = 0 := o.tri g l j (anti h)
  rw [this, map_zero, mul_zero]

theorem gen_val_map {G ν A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : Form G ν A) (z : G → ν → A) :
    f (c.val z) = (c.map f).val fun g j => f (z g j) := by
  simp only [Form.val, Form.map]
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  simp

end ArtinAllFieldsProofs.CochainLinearForms
