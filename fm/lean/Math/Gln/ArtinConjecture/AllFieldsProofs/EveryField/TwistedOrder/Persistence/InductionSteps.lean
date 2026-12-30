import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Order
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Persistence.EulerFactorPullback
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Purity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T T' Z : F.Lev}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

theorem tameKer_ne_top {W : Set (Place p)} (l : T ≤ T') (h : MC.tameKer W W T ≠ ⊤) : MC.tameKer W W T' ≠ ⊤ := by
  have e : ∀ g : F.G, Cl.map (K := F.G) (L := F.G) le_rfl l (T'.toCl g) = T.toCl g := fun g => ArtinAllFields.BaseChange₃.UniversalTwistPairs.map_toCl le_rfl l g
  intro top
  refine h (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨g, rfl⟩ := (show Function.Surjective T.toCl from toCl_surjective _ _) z
  simp only [MC.tameKer, Subgroup.mem_iInf] at top ⊢
  intro γ hγ
  have m : T'.toCl g ∈ MC.tameKer W W T' := (Subgroup.eq_top_iff' _).1 top _
  simp only [MC.tameKer, Subgroup.mem_iInf] at m
  have := m (γ.comp (Cl.map (K := F.G) (L := F.G) le_rfl l)) ⟨fun w hw g hg => (congrArg γ (e g)).trans (hγ.triv w hw g hg),
    fun w hw g hg => (congrArg γ (e g)).trans (hγ.unr w hw g hg)⟩
  show γ (T.toCl g) = 1
  rw [← e g]
  exact this

theorem eventually_eFac_ne {γ : Path 𝒯 t C m} (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) S T) (r' : ℕ → CyclotomicRetraction 𝒯 (Gal.wildLev F) S T) (g : F.G) {c : C}
    (c0 : c ≠ 0) (ci : ∀ n > 0, c ^ n ≠ 1) (ce : ∀ i, (γ.χ ((r' i).1.φ (T.toCl g)) : C) = γ.χ (r₀.1.φ (T.toCl g)) * c ^ p ^ i) :
    ∀ᶠ i in atTop, eFac x ι g (eScal 𝒯 ι (r' i).1.φ g * γ.χ ((r' i).1.φ (T.toCl g))) ≠ 0 := by
  have es : ∀ i, eScal 𝒯 ι (r' i).1.φ g = eScal 𝒯 ι r₀.1.φ g := fun i => by unfold eScal; rw [(r' i).2, r₀.2]
  have ne : eScal 𝒯 ι r₀.1.φ g ≠ 0 := ((Units.isUnit _).map (MC.𝕆.of R)).map ι |>.ne_zero
  have inj : Function.Injective fun i : ℕ => eScal 𝒯 ι r₀.1.φ g * ((γ.χ (r₀.1.φ (T.toCl g)) : C) * c ^ p ^ i) := fun i k e => by
    have e' := mul_left_cancel₀ (Units.ne_zero _) (mul_left_cancel₀ ne e)
    by_contra hne
    wlog lt : i < k generalizing i k
    · exact this k i e.symm e'.symm (Ne.symm hne) (by omega)
    have pl : p ^ i < p ^ k := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt lt
    refine ci (p ^ k - p ^ i) (by omega) (mul_left_cancel₀ (pow_ne_zero (p ^ i) c0) ?_)
    rw [← pow_add, mul_one, Nat.add_sub_cancel' pl.le, e']
  refine (((eFac_finite x ι g).preimage inj.injOn).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge).mono fun i hi => ?_
  rw [es, ce]
  exact hi

theorem order_mul (pt : IsPt p ι) {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {Θ₁ Θ₀ : MC.𝔸 R 𝒯.G} {f : Chars 𝒯.G C → C} (a : MC.𝕀 R 𝒯.G)
    (c₁ : 𝒯.an.Continues M t b (An.ref R w) ω Θ₁ ⟨C, ι, pt⟩ (fun χ => ι 1 * ev (ι.comp (MC.𝕆.of R)) a χ * f χ))
    (c₀ : 𝒯.an.Continues M t b (An.ref R w) ω Θ₀ ⟨C, ι, pt⟩ f) (ne : ev (ι.comp (MC.𝕆.of R)) a γ.χ ≠ 0) (h : ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet f) :
    ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => ι 1 * ev (ι.comp (MC.𝕆.of R)) a χ * f χ := by
  letI i₁ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  haveI i₂ : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨e, α, z, _, _, _, q⟩ := c₀
  have hf : HolOn (𝒯.hyp t C m) f := by
    have hh := q.hol m hb
    simp only [Torus.hyp, Torus.an, 𝒯.π₀] at hh ⊢
    exact hh
  have eE : (fun χ : Chars 𝒯.G C => ι 1 * ev (ι.comp (MC.𝕆.of R)) a χ * f χ) = ev ι (Iwasawa.mapCoeff 𝒯.G (MC.𝕆.of R) a) * f := funext fun χ => by
    rw [Pi.mul_apply, ev_mapCoeff (p := p), map_one, one_mul]
  have he : HolOn (𝒯.hyp t C m) (ev ι (Iwasawa.mapCoeff 𝒯.G (MC.𝕆.of R) a)) := Torus.holOn_ev pt.point _
  rw [eE, Path.jet_mul γ he hf]
  exact not_dvd_mul (by rw [Path.jet_zero γ he, ev_mapCoeff (p := p)]; exact ne) h

end ArtinAllFieldsProofs.RetractionTameTwist
