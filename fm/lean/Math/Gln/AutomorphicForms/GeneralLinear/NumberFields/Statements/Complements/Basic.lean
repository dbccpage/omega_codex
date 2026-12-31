import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.Local (Family CompletionLanglandsSubgroup)

noncomputable section
namespace GeneralLinearForms.MainStatements₂
theorem allGood (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : Good K := (AdelicTransferComparison.toBoth t).2 ℚ K
theorem goodFieldProperties_of_transfers (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : GoodField₂.GoodFieldProperties K := have := Footing.second t; GoodField₂.formProperties_of_good (allGood t K)

open GaussianFoundations LanglandsGroupTheory GaussianFoundations.Integers in
def Built (M : GoodFieldModel.Model) (P : GoodFieldModel.RealPlace M) : Prop := ∃ (L : Lin) (_ : GaussianFoundations.World L) (_ : Sheaves L) (_ : Places L) (_ : Large L) (S : FiniteCoverTheory.Stage L M.Z),
  Equipped L ∧ M.gal = S.T.galois ∧ FiniteCoverTheory.IsInfinite S.E.toCover P.ι ∧
  (∀ (K : Type) [Field K] [NumberField K], ∃ (Λ : Labels S.E.toCover K) (c : Λ.group ≃ₜ* M.H K), (∀ w, (c w).1 = w.1) ∧ ∀ v w, Λ.IsFrob v w ↔ M.Fr K v (c w)) ∧
  (∀ p g, M.Z.pos (M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p) ∧ (∀ w, M.Z.pos (P.ι w) = QuaternionForms.WeilReal.pos w) ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : M.Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite,
    (∀ g, QuaternionForms.WeilGroup.deg g.1 = 0 → f (M.j p g) = 1) ∧ ∀ g, QuaternionForms.WeilGroup.deg g.1 = 1 → IsConj (f (frob S.E.toCover p)) (f (M.j p g))
end GeneralLinearForms.MainStatements₂


namespace GeneralLinearForms.MainStatements₂
structure CommonWitness : Type 1 extends GoodField₂.Scene where
  built : Built M P

structure GivesLocalParameters (L : Langlands) (R : Family) (A : Twisted.ArchFamily) (F : Type) [Field F] [NumberField F] : Prop where
  fin (ε : F →+* Qbar) (p : Nat.Primes) (g : Local.LG p) : (L.fin p g ∈ L.sub ε ↔ g ∈ CompletionLanglandsSubgroup ((L.padic p).comp ε)) ∧
    ∀ P : Isobaric F, L.χ ε P (L.fin p g) = R ((L.padic p).comp ε) P.roots g
  inf (ε : F →+* Qbar) (P : Isobaric F) (w) : L.χ ε P (L.inf w) = A (L.complex.comp ε) P.roots w
theorem Scene.compatibility_for_numberField (S : Scene) (F : Type) [Field F] [NumberField F] : GivesLocalParameters S.L S.M.fam S.A F := ⟨(s_group S F).fin, (s_group S F).inf⟩

theorem Langlands.laws_of {L : Langlands} (t : AdelicTransferComparison.Transfers) {F : Type} [Field F] [NumberField F] (h : L.GoodLaws F) : L.Laws F :=
  ⟨h.bijection, h.finite, h.infinite, h.transfers.ring, h.transfers.lift, fun E _ _ _ ε P => h.transfers.restriction E ε P (allGood t E),
    fun E _ _ _ ε P => h.transfers.induction E ε P (allGood t E), h.transfers.artin, fun N _ _ _ _ ε s E _ _ _ P d => h.transfers.scalars N ε s E P d fun _ => allGood t _⟩

namespace CommonWitness
variable (W : CommonWitness)
abbrev L : Langlands := W.toScene.L
theorem api (F : Type) [Field F] [NumberField F] (g : Good F) : W.toScene.GroupProperties F := GoodField₂.s_group W.toScene F g
theorem compatibility_of_good (F : Type) [Field F] [NumberField F] (g : Good F) : GivesLocalParameters W.L W.M.fam W.A F := ⟨(W.api F g).fin, (W.api F g).inf⟩
theorem laws (F : Type) [Field F] [NumberField F] (g : Good F) : W.L.GoodLaws F :=
  ⟨(W.api F g).bijection, fun ε p _ v P => (GoodField₂.s_places _ W.api F g P).2 ε p v, fun P => (GoodField₂.s_places _ W.api F g P).1, GoodField₂.s_transfers _ W.api F g⟩
variable (t : AdelicTransferComparison.Transfers)
include t in
theorem isRec : Local.IsRec W.M.fam := ⟨fun K _ _ => (W.loc K (allGood t K)).parameters.1.char, fun K _ _ => (W.loc K (allGood t K)).parameters.1.factor,
  fun K E _ _ _ _ _ p s γ w => ((W.loc K (allGood t K)).baseChange E (allGood t E) γ w).2.1 p s⟩
include t in
theorem tr_iff {K : Type} [Field K] [NumberField K] (φ) (γ : SatakeSystemBackground.Sys K) : Local.TraceMatchesFrobenius (W.M.Fr K) φ γ ↔ W.M.Tr φ γ :=
  ⟨fun h => ⟨h.1, h.2, .inl (allGood t K)⟩, fun h => ⟨h.1, h.2.1⟩⟩
abbrev model : Local.Model := ⟨W.M.Z, W.M.gal, W.M.onto, W.M.j, W.M.e, W.M.usual, W.M.ε, W.M.H, W.M.mem, W.M.isOpen, W.M.Fr, W.M.ex, W.M.frob,
  fun K _ _ φ d h => (W.M.sys K φ d h (.inl (allGood t K))).imp fun _ => (W.tr_iff t _ _).2,
  fun K _ _ γ => (and_iff_left (.inl (allGood t K))).symm.trans ((W.M.aut K γ).trans (exists_congr fun _ => (W.tr_iff t _ _).symm)),
  fun K _ _ φ γ h => W.M.means K φ γ ((W.tr_iff t _ _).1 h), fun K _ _ => ((MainTheorems₃.analytic t).ramanujan K).1, (AdelicTransferComparison.toBoth t).2⟩
abbrev place : Twisted.RealPlace (W.model t) := ⟨W.P.ι, W.P.b, fun K _ _ φ γ l h => W.P.named K φ γ l ((W.tr_iff t _ _).1 h), fun K _ _ φ γ h => W.P.gamma K φ γ ((W.tr_iff t _ _).1 h)⟩
theorem extra' : Cuspidal.Extra (W.model t) (W.place t) := ⟨W.extra.dense, W.extra.finite, W.extra.pos⟩
abbrev scene : Scene :=
  have h := (Scene.parametric t (MainTheorems₃.potential t) (W.model t) (W.place t)).choose_spec
  ⟨t, s_form, fun K _ _ => (goodFieldProperties_of_transfers t K).level, fun K _ _ => (goodFieldProperties_of_transfers t K).shift, fun K _ _ => (goodFieldProperties_of_transfers t K).sum, W.model t, W.place t,
    (Scene.parametric t (MainTheorems₃.potential t) (W.model t) (W.place t)).choose,
    Cuspidal.characterSystemCorrespondenceAllFields_holds Cuspidal.s_char (Cuspidal.s_mem (W.model t)) _ _ (W.extra' t), h.1, h.2, W.c, W.names, W.act, W.split⟩
theorem chi_eq {F : Type} [Field F] [NumberField F] (ε : F →+* Qbar) (P : Isobaric F) : (W.scene t).chi ε P = W.toScene.chi ε P := by
  funext z
  obtain ⟨x, hx⟩ := (W.api F (allGood t F)).ex ε
  obtain ⟨φ, h⟩ := (W.M.aut F P.roots).1 ⟨((goodFieldProperties_of_transfers t F).sum.has P).2.1, .inl (allGood t F)⟩
  exact ((s_group (W.scene t) F).eq ε P x φ z hx ((W.tr_iff t _ _).2 h)).trans ((W.api F (allGood t F)).eq ε P x φ z hx h).symm
theorem scene_L : (W.scene t).L = W.L := by
  unfold Scene.L CommonWitness.L GoodField₂.Scene.L
  congr 1
  funext F _ _ ε P
  exact W.chi_eq t ε P
end CommonWitness
end GeneralLinearForms.MainStatements₂
