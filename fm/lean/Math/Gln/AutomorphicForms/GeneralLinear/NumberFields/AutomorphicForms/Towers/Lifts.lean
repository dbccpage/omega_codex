import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.Lifts

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements
namespace R

theorem nonempty_frame3 (hR : Real) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms}
    (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hQ : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange GaussianRationalField) (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
    (hG : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, FormsAsCovers.Statement.IsCover f) : Nonempty Frame3 := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  obtain ⟨Fr, hFr, hc⟩ := hι
  exact ⟨{
    Z := Z.carrier
    pos := Z.pos
    IsFrobenius := LanglandsGroupTheory.IsFrobenius N
    group := (Λ ℚ).group
    index := (Λ ℚ).index
    IsFrob := (Λ ℚ).IsFrob
    prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
      let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
    cover := fun n hn f => (hC n hn (toRelease f) L Θ Z N hE hA).2 (Λ ℚ)
    Rep := LanglandsGroupTheory.Represents Θ
    rep := fun _ h => ⟨Z, N, Λ ℚ, h⟩
    rep_tensor := fun _ _ a b => a.tensor b
    Cusp := {π : Q.Form // LanglandsGroupTheory.Represents Θ fun p : Pl ℚ => Q.α π (Weights.Statement.ResidueFieldSize p)}
    α := fun π => Q.α π.1
    forms := fun _ h => by
      obtain ⟨l, hl, e⟩ := FormsAsCovers.Close.exists_rational hE hK h
      refine ⟨l.attach.map fun π => ⟨π.1, hl π.1 π.2⟩, e.mono fun p e => e.trans ?_⟩
      rw [Multiset.bind_map]
      exact (Multiset.attach_bind_coe l fun π => Q.α π (Weights.Statement.ResidueFieldSize p)).symm
    realised := fun π => let ⟨n, hn, f, h⟩ := hR hI Q F hK hQ hE (Λ GaussianRationalField) π.1 π.2; ⟨n, hn, ofRelease f, h⟩
    ι := ι
    Fr := Fr
    frob := hFr
    pos_ι := hc.pos
    completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
    RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
    rep_rat := fun _ => Iff.rfl
    level := fun E _ _ => level hA (Λ E)
    congrK := fun _ _ _ _ _ a e => a.congr e
    addK := fun _ _ _ _ _ a b => a.add b
    tensorK := fun _ _ _ _ _ a b => a.tensor b
    dualK := fun _ _ _ _ a => a.dual
    induce := fun _ _ _ _ _ a h => a.induce (h.mono fun p h w hw =>
      let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
    restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun p h w hw v hv =>
      h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
    character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
    gauss := fun n hn f =>
      let ⟨ρ, h, _⟩ := (hG n hn (toReleaseK f) L Θ Z N hE hA).2 (Λ GaussianRationalField); ⟨Z, N, Λ GaussianRationalField, n, ρ, h.mono fun _ h => h.2⟩
    base := baseChange hB
    repK := fun E _ _ _ d ρ h => ⟨Z, N, Λ E, d, ρ, h⟩ }⟩

theorem frame3_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational)
    (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms} (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F)
    (hC : FormsAsCovers.Statement.Complete Q) (hB : FormsAsCovers.Statement.BaseChange GaussianRationalField) : Nonempty Frame3 :=
  haveI : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  nonempty_frame3 real hI hK hC hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F GaussianRationalField) (hK.2 _).1)

end R

theorem joinLifts_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinLifts :=
  fun hI _ _ hK hC hB => (R.frame3_of H hI hK hC hB).elim fun X => ⟨endLift.1 X.toFrame, endLift.2 X⟩

end GeneralLinearForms.Link
