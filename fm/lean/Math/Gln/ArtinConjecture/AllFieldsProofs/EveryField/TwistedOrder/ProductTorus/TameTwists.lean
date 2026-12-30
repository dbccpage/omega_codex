import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.SaturatedSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.KernelLine
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

theorem prod_triv (𝒯 : Torus u.K) (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∀ c : T'.LevelClassGroup, (∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', r.1.φ c = 1) → T'.desc a c = 1 := by
  obtain ⟨η, hη⟩ := eta_of_loc (𝒯 := 𝒯) small loc
  obtain ⟨l, ld, li⟩ := exists_line 𝒯
  filter_upwards [exists_dRetr_and_has_level (𝒯 := 𝒯) h deep has, tameKer_split (𝒯 := 𝒯) h deep l1 f1 has small loc] with T' hT sp c hc
  obtain ⟨⟨r₀⟩, -⟩ := hT
  have mem : c ∈ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T' := by
    simp only [ArtinAllFields.EF.MC.tameKer, Subgroup.mem_iInf]
    intro γ tm
    refine MonoidHom.mem_ker.2 (li _ ?_)
    let r : Retr 𝒯 (Gal.wildLev F) T' :=
      { φ := r₀.1.φ * l.comp γ
        here := fun g => by
          show r₀.1.φ (T'.toCl (B.loc F.K u.emb g)) * l (γ (T'.toCl (B.loc F.K u.emb g))) = _
          rw [tm.triv _ (Base.place_mem B u.emb) _ (B.mem_D.2 ⟨_, rfl⟩), map_one, mul_one]
          exact r₀.1.here g
        away := ⟨fun w m g d => by
          show r₀.1.φ (T'.toCl g) * l (γ (T'.toCl g)) = 1
          rw [r₀.1.away.triv w m g d, tm.triv w m.1 g d, map_one, mul_one], fun w m => absurd m (Set.notMem_empty w)⟩ }
    have k := hc ⟨r, fun g => by
      show 𝒯.d (r₀.1.φ (T'.toCl g) * l (γ (T'.toCl g))) = _
      rw [map_mul, ld, mul_one]; exact r₀.2 g⟩
    change r₀.1.φ c * l (γ c) = 1 at k
    rwa [hc r₀, one_mul] at k
  rw [sp r₀ η hη c mem, hc r₀, map_one]

end ArtinAllFieldsProofs.RetractionTameTwist
