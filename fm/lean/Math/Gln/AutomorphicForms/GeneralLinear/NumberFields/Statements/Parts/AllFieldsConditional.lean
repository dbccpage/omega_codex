import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Lifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements
namespace R

theorem exists_frame3 (hR : Real) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms}
    (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hQ : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange GaussianRationalField) (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
    (hG : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, FormsAsCovers.Statement.IsCover f)
    {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (hE : LanglandsGroupTheory.Equipped L) :
    ∃ X : Frame3, ∀ (E : Type) [Field E] [NumberField E], X.RepK E = LanglandsGroupTheory.Represents Θ := by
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
    repK := fun E _ _ _ d ρ h => ⟨Z, N, Λ E, d, ρ, h⟩ }, fun _ _ _ => rfl⟩

end R

theorem joinAll_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinAll := by
  intro hI Q F hK hC hB K _ _
  have : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have ex := @R.exists_frame3 R.real hI Q F hK hC hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F GaussianRationalField) (hK.2 _).1)
  refine ⟨fun i b => ⟨fun n hn f L _ _ Θ Z N hE hA => ?_, fun L _ _ Θ hE α => ?_⟩, fun t => ?_⟩
  · obtain ⟨X, e⟩ := ex Θ hE
    have h := ((endAll X K).1 i b).2 n hn (ofReleaseK f)
    rw [e] at h
    have a := LanglandsGroupTheory.Represents.absolute h.1 hA
    exact ⟨a.1, fun Λ => FormsAsCovers.Close.exists_irreducible (a.2 Λ) h.2 fun v => by simp [FormsAsCovers.Statement.params]⟩
  · obtain ⟨X, e⟩ := ex Θ hE
    have h := ((endAll X K).1 i b).1 α
    rwa [e] at h
  · obtain ⟨X⟩ := R.frame3_of H hI hK hC hB
    obtain ⟨e, l, c⟩ := (endAll X K).2 t
    exact ⟨e, G.grandOver X.toFrame e.1 e.2.2.1 l, c⟩

end GeneralLinearForms.Link
