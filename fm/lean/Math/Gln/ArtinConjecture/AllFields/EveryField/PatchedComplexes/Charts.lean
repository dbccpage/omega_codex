import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Main
import Gln.ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
import Gln.ArtinConjecture.AllFields.Assembly.Generic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Gal
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {n : ℕ} {Λ : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]

theorem IsRep.exists_eig {P : GPt F n Λ} (h : IsRep S P) : ∃ e : Eig (n + 1) S Λ, e.BelongsTo₂ P := ChartCharacters.exists_eig h

theorem Num.rich_and_mult_bot_eq_top_of_seed [FFinite p Λ] (ord : Ordinary) (f1 : F.F1) (dp : S.IsDeep) (large : S.Large) {P : GPt F n Λ} (h : IsRep S P) {e : Eig (n + 1) S Λ} (he : e.BelongsTo₂ P)
    {𝔰 𝔭 : Ideal Λ} (seed : IsSeedAt S P 𝔰) [𝔭.IsPrime] (le : 𝔭 ≤ 𝔰) (h0 : (p : Λ) ∉ 𝔭) (ht : ∀ j, P.t j ∉ 𝔭)
    (ind : ∀ j, ∃ 𝔯 : Ideal Λ, 𝔯.IsPrime ∧ 𝔭 ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) :
    D.MultiplicityLowerBound e 𝔭 ∧ ∀ V k, D.mult ⊥ V e 𝔭 k = D.mult ⊤ V e 𝔭 k := by
  obtain ⟨W, _, _, _, ⟨𝒪⟩⟩ := ord.ex p E F.odd
  exact ChartCharacters.rich_and_mult_bot_eq_mult_top D 𝒪 f1 dp large h he seed le h0 ind

theorem Num.rich_bot_and_mult_bot_eq_top_of_std (ord : Ordinary) {A : Set (ArtinSoluble.Place p)} (hn : 0 < n) (hF : F.IsBase (n + 1) A) {S₀ : F.Lev} (dp : S₀.IsDeep) :
    ∃ S ≥ S₀, S.IsDeep ∧ S.Large ∧ IsDomain (Y n (.std F A) S) ∧ IsIntegrallyClosed (Y n (.std F A) S) ∧ IsRep S (upt n (.std F A) S) ∧
      (∀ J, (Ideal.span ((upt n (.std F A) S).t '' J)).IsPrime) ∧
      IsSeedAt S (upt n (.std F A) S) (.span (insert ↑p (Set.range (upt n (.std F A) S).t))) ∧
      ∀ e : Eig (n + 1) S _, e.BelongsTo₂ (upt n (.std F A) S) → D.MultiplicityLowerBound e ⊥ ∧ ∀ V k, D.mult ⊥ V e ⊥ k = D.mult ⊤ V e ⊥ k := by
  obtain ⟨S, le, sd, large⟩ := Top.Gen.exists_level (b := .std F A) hF dp
  have h := ChartCharacters.isRep sd.deep (isLocPt_universalPoint n (.std F A) S)
  generalize Frame.std F A = b at sd h
  have dom := sd.isDomain
  have : Finite (IsLocalRing.ResidueField (Y n b S)) := by have := open ArtinSoluble CMBaseChange CA in ResFin.finite p (Y n b S); rwa [IsLocalRing.ringJacobson_eq_maximalIdeal] at this
  have := Top.Gen.charP_residue (R := Y n b S) h.p_mem
  have := FFinite.of_completeNoetherianLocal p (Y n b S)
  have nm (c a) : Option.elim a (p : Y n b S) (upt n b S).t ∈ Gal.face p (upt n b S).t c ↔ a ∈ c :=
    ⟨fun m => by_contra fun k => sd.nice.notMem c k (Ideal.mem_sup_right m), fun m => Ideal.subset_span ⟨a, m, rfl⟩⟩
  refine ⟨S, le, sd.deep, large, dom, ?_, h, fun J => ?_, ChartCharacters.seed_Y sd, fun e he => D.rich_and_mult_bot_eq_top_of_seed ord hF.f1 sd.deep large h he (ChartCharacters.seed_Y sd) bot_le
    (fun m => by simpa using (nm ∅ none).1 (bot_le (α := Ideal _) m)) (fun j m => by simpa using (nm ∅ (some j)).1 (bot_le (α := Ideal _) m))
    fun j => ⟨_, sd.isPrime {some j}ᶜ, bot_le, le_trans (Ideal.span_mono (Set.image_mono (by simp))) face_univ.le, fun i => (nm _ (some i)).trans (by simp)⟩⟩
  · exact (sd.nice.normal ∅).of_equiv ((Ideal.quotEquivOfEq (by simp [Gal.face])).trans (RingEquiv.quotientBot _))
  · simpa [Gal.face, Set.image_image] using sd.isPrime (J.toFinset.image some)

end ArtinAllFields.EF.Sh
