import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodLocus.Openness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodLocus.LocalSmoothness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)}

theorem good_open (ok : d.Ok) (b : IsBig d A 𝔭) (l : ∃ S : A.Level, plainSolutionIdeal O d D.K.G S.1 ≤ 𝔭) (char : (p : PlainUniversalRing O D J n) ∉ 𝔭) (av : (uP O D J n).Avoids O 1 𝔭) :
    ∀ᶠ S in far A, ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 → Good S d 𝔮 := GoodLocus.isOpen ok b l char av

theorem Good.smooth (g : Good S d 𝔭) (ok : d.Ok) (lev : D.IsLevel A.set S) : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) 𝔭 :=
  Smo.smoothAt ⟨ok, .inl rfl⟩ lev g.prime g.mem g.sep g.free

theorem Good.regAt (g : Good S d 𝔭) (ok : d.Ok) (lev : D.IsLevel A.set S) (l : fl O S d Z π ≤ 𝔭) :
    RegAt (fl O S d Z π) 𝔭 ∧ ∀ q ∉ Z, parameters₂ (uP O D J n) q ∉ sat (fl O S d Z π) 𝔭 :=
  (GoodLocus.reg_of_smooth (GoodLocus.smoothAt_fl ok (g.smooth ok lev) l g.avoids)).imp_right fun h q m => by
    have := h ⟨q, m⟩; rwa [AlgHom.comp_apply, GoodLocus.pars_X_eq_pv, GoodLocus.plainLocalToUniversal_pv] at this

theorem Good.figureAux (g : Good S d 𝔭) (h : IsFigure d Q Z e) (lev : D.IsLevel A.set S) (z : ∀ q, parameters₂ (uP O D J n) q ∈ 𝔭 ↔ q ∈ Z) :
    Good S 0 (𝔭.comap (figureAlgHom O D d Q e)) := GoodLocus.good_comap_figureAlgHom g h z

end ArtinAllFields.EF.LocalAtP.TripodSolutions
