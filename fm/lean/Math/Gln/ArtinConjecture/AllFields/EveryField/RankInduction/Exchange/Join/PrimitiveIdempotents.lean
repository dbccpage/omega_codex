import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.CyclicResolutions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.Independence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ResolutionLift
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ResolutionQuotient.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ResolutionQuotient.RegularSequence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NullPrimitivePart.RegularParameter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NullPrimitivePart.Vanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimitiveIdempotent.Main
namespace ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts
open CategoryTheory IsLocalRing ArtinAllFields.CyclicPatchedModules Function
variable {B B' K α : Type} {Ω : Type*} [CommRing B] [CommRing B'] [Field K]

theorem exists_prim [ArtinSoluble.CA.IsCNL B] [Monoid Ω] [Finite α] (X : α → OrdinaryComplexParts B Ω) (fin : ∀ a, (X a).IsFin) {𝔐 : Submonoid Ω} {θ : Ω → B}
    (one : residue B (θ 1) = 1) (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, residue B (θ (T * T')) = residue B (θ T) * residue B (θ T')) :
    ∃ e, Unital 𝔐 θ e ∧ ∀ a, (X a).Prim 𝔐 θ e := ArtinAllFieldsProofs.ComplexEndomorphismFinite.exists_prim' X fin one mul

variable [IsLocalRing B] [IsLocalRing B'] {X : OrdinaryComplexParts B Ω} {𝔐 : Set Ω} {θ val : Ω → B} {e : Ω →₀ B} {j : ℤ} {I : Ideal B} {f : B →+* B'}

theorem Prim.null (h : X.Prim 𝔐 θ e) {f : B →+* K} (su : Surjective f) (a : (X.bc f).Absent 𝔐 (f ∘ θ)) : ArtinAllFields.OperatorCalculus.Htpy (X.act e) 0 :=
  ArtinAllFieldsProofs.PrimitiveNullHomotopy.prim_null h su a

theorem Resolves.quot (h : X.Resolves e j I val) (r : IsRegularLocalRing B) (r' : IsRegularLocalRing (B ⧸ I)) {m} {t : Fin m → B} (ind : Indep I t)
    (su : Surjective f) (ker : RingHom.ker f = .span (Set.range t)) : (X.bc f).Resolves (emap f e) j (I.map f) (f ∘ val) := by
  obtain ⟨m, R, hv⟩ := h
  have := r
  have := r'
  have line := ArtinAllFieldsProofs.ComplexQuotientBaseChange.line_seq R.ff R.bd t ⊥ I R.line (ind.anti bot_le) ind
    (.of_ringEquiv (RingEquiv.quotientBot B).symm) r'
  rw [bot_sup_eq] at line
  have mapI : (I ⊔ .span (Set.range t)).map f = I.map f := by
    rw [Ideal.map_sup, ← ker, (Ideal.map_eq_bot_iff_le_ker f).2 le_rfl, sup_bot_eq]
  refine ⟨⟨(ArtinAllFields.OperatorCalculus.tens f).cx.obj m.P, (ArtinAllFields.OperatorCalculus.tens f).cx.map m.ι, (ArtinAllFields.OperatorCalculus.tens f).cx.map m.π,
    ArtinAllFieldsProofs.ComplexQuotientBaseChange.isTermwiseFiniteFree_tens f m.ff, ArtinAllFieldsProofs.ComplexQuotientBaseChange.minimal_tens f su m.min, ?_, ?_⟩,
    ⟨ArtinAllFieldsProofs.ComplexQuotientBaseChange.isTermwiseFiniteFree_tens f m.ff, ArtinAllFieldsProofs.ComplexQuotientBaseChange.bd_tens f R.bd, mapI ▸ ArtinAllFieldsProofs.ComplexQuotientBaseChange.isLine_tens f su ker le_sup_right m.ff R.bd line⟩,
    fun T => ?_⟩
  · exact ⟨(Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
      (((ArtinAllFields.OperatorCalculus.tens f).F.mapHomotopy m.ιπ.some).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))⟩
  · rw [← ArtinAllFieldsProofs.ComplexQuotientBaseChange.baseChange_map_act]
    exact ⟨(Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans ((ArtinAllFields.OperatorCalculus.tens f).F.mapHomotopy m.πι.some)⟩
  · have := ArtinAllFieldsProofs.ComplexQuotientBaseChange.hasVal_tens f su R.bd (hv T)
    simp only [CategoryTheory.Functor.map_comp] at this
    exact this

theorem Resolves.lift [IsNoetherianRing B] {Y C : OrdinaryComplexParts B' Ω} {J val₀} (h : Y.Resolves (emap f e) j J val₀) (m : X.Part e)
    (bd : ∃ b, ∀ i > b, Subsingleton (X.X.X i)) {w : B} (reg : IsSMulRegular B w)
    (su : Surjective f) (ker : RingHom.ker f = .span {w}) (tri : InductionComplexes.Tri Y.op (X.bc f).op C.op) (z : ArtinAllFields.OperatorCalculus.Htpy (C.act (emap f e)) 0) :
    ∃ I val, X.Resolves e j I val ∧ I ⊔ .span {w} = J.comap f ∧ (∀ x, w * x ∈ I → x ∈ I) ∧ ∀ T, f (val T) - val₀ T ∈ J := ExchangeJoin.lift h m bd reg su ker tri z

theorem _root_.ArtinAllFields.EF.RankInduction₂.Ex.regular_of_sup [IsNoetherianRing B] {w : B} (r : IsRegularLocalRing (B ⧸ I ⊔ .span {w})) (reg : ∀ x, w * x ∈ I → x ∈ I) :
    IsRegularLocalRing (B ⧸ I) ∧ w ∉ I ⊔ maximalIdeal B ^ 2 :=
  ArtinAllFieldsProofs.PrimitiveNullHomotopy.regular_of_sup r reg

end ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts
