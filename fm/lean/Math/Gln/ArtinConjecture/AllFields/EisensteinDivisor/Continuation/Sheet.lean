import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Existence
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Admissible
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Coordinates
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Germ
import Gln.ArtinConjecture.AllFields.Complexes.Transitions
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {j : Fin (n + 1)}

theorem exists_moved (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (g : k →+* K), IsMoved g :=
  Sh.moved k

theorem IsMoved.comp {A A' K K' : Type} [CommRing A] [CommRing A'] [Field K] [Field K'] {z : A →+* K} (h : IsMoved z) (f : A' →+* A)
    (g : K →+* K') : IsMoved (g.comp (z.comp f)) :=
  let ⟨K₀, a, c, z₀, g₀, e⟩ := h; ⟨K₀, a, c, z₀.comp f, g.comp g₀, fun _ => congrArg g (e _)⟩

variable (P : Th.ComplexesTheorems)
include P

section sheet
variable (hS : S.Large) {B X R : Type} [CommRing B] [CommRing X] [IsLocalRing X] [CommRing R] [IsLocalRing R]
  {δ : Pt O (S.Tor (n + 1)) B} {φ : B →+* X}
include hS

theorem adm_map {x : Pt O (S.Tor (n + 1)) X} [IsNoetherianRing X] [IsNoetherianRing R] (h : Th.IsPointOfSheet x) (g : X →+* R) (h' : Th.IsPointOfSheet (x.map g))
    {f : X} (hf : f ∈ Th.Adm x .univ) : g f ∈ Th.Adm (x.map g) .univ :=
  Sh.adm P hS h g h' _ hf

variable [IsNoetherianRing B]

theorem exists_isSheet (𝔰 : Ideal B) [𝔰.IsPrime] (h : S.IsSeedPt (𝔰.comap δ)) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (φ : B →+* X), Th.IsSheet δ φ ∧ (maximalIdeal X).comap φ = 𝔰 :=
  Sh.exists_sheet P hS h

theorem isSheet_noetherian (h : Th.IsSheet δ φ) : IsNoetherianRing X :=
  (Sh.sheet_dense P hS h).1

theorem isSheet_dense (h : Th.IsSheet δ φ) (f : X) : RegAt φ ((S.eis O _).map (δ.map φ)) ((maximalIdeal X).comap φ) f :=
  (Sh.sheet_dense P hS h).2 f

theorem isSheet_chart [FFinite p B] (flat : δ.Flat) (etale : PEtale p δ) (h : Th.IsSheet δ φ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : B →+* R) (g : R →+* X), S.IsChart (δ.map f) ∧ f.Flat ∧ FFinite p R ∧
      g.comp f = φ ∧ Function.Surjective g ∧ RingHom.ker g = Th.sheet (δ.map f) :=
  Sh.sheet_chart P hS flat etale h

end sheet

theorem exists_spot (f1 : F.F1) (deep : S.IsDeep) (hS : S.Large) {K : Type} [Field K] [IsAlgClosed K] (z : Pt O (S.Tor (n + 2)) K)
    (moved : IsMoved z) (le : S.eis O _ ≤ RingHom.ker z) (sp : IsRegularChainOffColumn S j (S.ratios (RingHom.ker z))) :
    ∃ (σ : Spot Th S j) (g : ResidueField σ.B ≃+* K), ∀ μ, g (residue _ (σ.δ μ)) = z μ :=
  Sh.spot P f1 deep hS z moved le sp

namespace Spot
variable (σ : Spot Th S j)

theorem coord (a : Set.Iio j → S.H) (ha : ∀ i, S.IsChartUnit σ.δ.centre i.1.succ (a i)) :
    IsCoord (Sum.elim ![(p : σ.Λ)] fun i => σ.π (σ.u i.1.succ (a i))) :=
  Sh.spot_coord P σ a ha

theorem smooth : IsCoord ![(p : σ.Λ)] :=
  Sh.spot_smooth P σ

theorem p_dvd_dL_sub_der_kummerClass (a : S.U₀) : (p : σ.Λ) ∣ σ.eis.dL a - σ.π (S.der (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (S.kummerClass a)) :=
  Sh.p_dvd_dL_sub_der_kummerClass_of_hypU σ (P.hypU σ.large) a

theorem exists_seed (𝔰 : Ideal σ.B) [𝔰.IsPrime] (h : S.IsSeedPt (𝔰.comap σ.δ)) (chain : S.IsChain (S.ratios (𝔰.comap σ.δ))) :
    ∃ e : σ.Seed, (maximalIdeal e.X).comap e.φ = 𝔰 :=
  Sh.seed P σ 𝔰 h chain

namespace Seed
variable {σ} (e : σ.Seed)

theorem flat : ∃ g : σ.Λ ⧸ Ideal.span {σ.eis.L, σ.eis.L'} →+* e.D, g.comp (Ideal.Quotient.mk _) = e.ψ ∧ g.Flat :=
  Sh.seed_flat P e

theorem smooth : IsCoord ![(p : e.D)] :=
  Sh.seed_smooth P e

theorem good : σ.eis.Good ((maximalIdeal e.D).comap e.ψ) :=
  Sh.seed_good P e

theorem isUnit_iff (a : S.U₀) : IsUnit (e.ψ (σ.eis.dL a)) ↔ S.IsChartUnit (σ.δ.map e.φ).centre j.succ a :=
  Sh.seed_isUnit P e a

theorem site {𝔶 : Ideal σ.Λ} (h : σ.eis.Nodal 𝔶 ∨ σ.eis.Good 𝔶) (le : e.𝔢 ≤ 𝔶) : σ.eis.Site 𝔶 e.ψ := by
  refine Sh.site_of_flat ?_ h (e.flat P) ?_ ?_ <;> rw [σ.p_eq]
  exacts [σ.smooth P, e.smooth P, le]

theorem exists_ratio {a₀ : S.U₀} (h : IsUnit (e.ψ (σ.eis.dL a₀))) :
    ∃ γ : S.U₀ → e.X, γ a₀ = 1 ∧ ∀ a : S.U₀, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ a ∈ σ.subsequentParameterIdeal.map e.φ :=
  Sh.seed_ratio P e h

theorem exists_germ (M : e.GoodMoves) {𝔶 : Ideal σ.Λ} (site : σ.eis.Site 𝔶 e.ψ) {a₀ : S.U₀} {γ : S.U₀ → e.X}
    (h : IsUnit (e.ψ (σ.eis.dL a₀))) (lead : ∀ a : S.U₀, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ a ∈ σ.subsequentParameterIdeal.map e.φ)
    {r : ℕ} (ι : Fin r ≃ Set.Ioi j) (a : Fin r → S.H) (ha : ∀ i, S.IsChartUnit σ.δ.centre (ι i).1.succ (a i)) :
    ∃ G : σ.eis.Germ r 𝔶 e.ψ e.φ, G.π = σ.π ∧ G.ρ = e.ρ ∧ G.t = e.φ (σ.u j.succ a₀) ∧ (∀ i, G.w i = σ.u (ι i).1.succ (a i)) ∧
      (∀ a, G.u a = σ.u j.succ a) ∧ G.γ = γ ∧ G.𝔪 = e.𝔪 ∧ ideal (e.φ ∘ G.w) = σ.subsequentParameterIdeal.map e.φ ∧ ∀ f ∈ e.Adm, G.IsFun f :=
  Sh.seed_germ P e site h lead ι a ha fun 𝔤 g le => (M 𝔤 g le).imp_right fun H c hc b hb => H c hc b hb r ι a ha

end Seed
end Spot
end ArtinAllFields.EisensteinContinuation₃
