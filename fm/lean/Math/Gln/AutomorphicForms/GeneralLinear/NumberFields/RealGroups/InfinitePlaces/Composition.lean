import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HalfIntegralStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsTheorem

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link.A
open LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

def Geo : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (n : ℕ) (f : FormsOfAllRanks.Statement.Eigenform n k),
  3 ≤ n → FormsAsCovers.Summit.Main.Allowed f → FormsAsCovers.Close.Geometry f

def Alw : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], Module.finrank ℚ k = 2 → HalfIntegralAtInfinity k → AllAllowed k

theorem tinf_of_isCyclotomicExtension_four (h : HalfIntegralAtInfinity GaussianRationalField) (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] : HalfIntegralAtInfinity k := by
  have := FormsAsCovers.Close.cyclotomic
  let e : GaussianRationalField ≃ₐ[ℚ] k := IsCyclotomicExtension.algEquiv {4} ℚ GaussianRationalField k
  let _ : Algebra GaussianRationalField k := e.toRingHom.toAlgebra
  have h1 : Module.finrank GaussianRationalField k = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap GaussianRationalField k) e.bijective).finrank_eq, Module.finrank_self]
  exact s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction GaussianRationalField k (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 GaussianRationalField k h1)) h

theorem everyForm (hG : Geo) (hA : Alw) : EveryForm := fun h => FormsAsCovers.Close.cusp_forms_are_covers_of_geometry fun k _ _ _ n f hn =>
  haveI I : AutomorphicGLn.Statement.IsImaginaryQuadratic k := FormsAsCovers.Close.isImaginaryQuadratic
  haveI : IsTotallyComplex k := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) k (by norm_num)
  hG k n f hn (hA k I.degree (tinf_of_isCyclotomicExtension_four h k) n (by omega) f)

section
open AutomorphicGLn.Statement R
def Real : Prop := ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  ∀ {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z},
    LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.Labels N (CyclotomicField 4 ℚ) → ∀ π, (LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p)) → Eig fun p : Place ℚ => Q.α π (ResidueFieldSize p)

theorem real (ind : St_ind) (hI : WeakInduction ℚ GaussianRationalField) : Real := by
  intro Q F hK hC L _ _ Θ Z N hE Λ π hπ
  have := FormsAsCovers.Close.cyclotomic
  have : IsImaginaryQuadratic (CyclotomicField 4 ℚ) := FormsAsCovers.Close.isImaginaryQuadratic
  obtain ⟨⟨hP, V, hV⟩, hB⟩ := hK.2 (CyclotomicField 4 ℚ)
  have known : (sub (F _) fun σ => Eig ((F (CyclotomicField 4 ℚ)).α σ)).SatisfiesClassicalTheorems :=
    ⟨sequenceTheoremsPassToClosedSubfamily_holds _ _ _ (s_cl _) hP, _, adelicHypothesesRestrictToSubfamily_holds _ _ V _ (s_vec s_cusp s_sat _ _ V hP hV) hV⟩
  have hr : LanglandsGroupTheory.Represents Θ (R.res (CyclotomicField 4 ℚ) (Q.α π)) :=
    hπ.restrict Λ (.of_forall fun p w hw v hv => by rw [R.res, placeOverPrimeBelowAndNorm_holds _ p w hw v hv])
  obtain ⟨l, -, hl⟩ := FormsAsCovers.Close.exists_forms hE known hr
  obtain ⟨δ, hδ, e⟩ := ind _ hI (Q.α π) ⟨l.map fun σ => (F _).α σ.1, fun c hc => by
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hc
    exact σ.2, hl.mono fun v h => by rw [Multiset.bind_map]; exact h⟩
  exact s_mem _ Q _ hK.1 hB hC π δ (FormsAsCovers.Close.tempered_of_represents hπ).1 hδ e
end

theorem exists_frame3 (hR : Real) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms}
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
    realised := fun π => let ⟨n, hn, f, h⟩ := hR Q F hK hQ hE (Λ GaussianRationalField) π.1 π.2; ⟨n, hn, ofRelease f, h⟩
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

theorem weakInduction_of_C1 {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (h : C1 k K) : WeakInduction k K := by
  intro f S b hb
  obtain ⟨Y, -, -, hY, -⟩ := h f
  refine ⟨Y, ?_⟩
  have hu : ∀ᶠ w : Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w ∉ S :=
    (GeneralLinearForms.Proofs₂.SelbergMembership_all.unr places_over_level_properties).and S.eventually_cofinite_notMem
  rw [eventually_cofinite] at hu ⊢
  refine (hu.image fun w : Pl K => w.under (𝓞 k)).subset fun v hv => ?_
  by_contra hn
  refine hv (hY v b fun w hw => ?_)
  have : w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w ∉ S := by
    by_contra hc
    exact hn ⟨w, hc, hw⟩
  exact ⟨this.1, hb w this.2⟩

theorem allFrom (H : EveryForm) (ind : St_ind) : AllFrom (HalfIntegralAtInfinity GaussianRationalField ∧ WeakInduction ℚ GaussianRationalField) := fun ⟨hT, hI⟩ Q F hK hC hB => by
  have : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have hQ := (H hT).2 Q F hK hC hB
  have ex := @exists_frame3 (real ind hI) Q F hK hC hB hQ ((H hT).1 _ (F GaussianRationalField) (hK.2 _).1)
  obtain ⟨Y⟩ : Nonempty Frame3 := by
    obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
    exact ⟨(ex Θ hE).choose⟩
  have X := Y.toFrame
  obtain ⟨t1, t2, t3⟩ := endTower Y.toFrame2
  have l0 := endLift.1 X
  obtain ⟨l1, l2, l3⟩ := endLift.2 Y
  refine ⟨⟨rationalFieldConclusion_holds X, t1, t2, t3⟩, ⟨l0, l1, l2, l3⟩, ⟨Artin.zeroCharacter hQ, Artin.leastEigenvalue hQ⟩,
    ⟨G.grandOver X (rationalFieldConclusion_holds X).2.1 (s_ExactTransfers_St_c16 ℚ ℚ (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)))).1 l0,
    G.grandOver X t1.1 t1.2.2.1 l1, fun K _ _ _ i b => G.grandOver X (t2 K i b).1 (t2 K i b).2.2.1 (l2 K i b),
    fun p K _ _ => ⟨fun t => G.standard X (t3 p K t).1.1 (t3 p K t).1.2.2.1, fun s => ?_⟩⟩,
    fun K _ _ => ⟨fun i b => ⟨fun n hn f L _ _ Θ Z N hE hA => ?_, fun L _ _ Θ hE α => ?_⟩, fun t => ?_⟩⟩
  · have t := (t3 p K fun _ h0 h => h ℚ K s h0).1
    exact G.grandOver X t.1 t.2.2.1 (l3 p K s)
  · obtain ⟨X, e⟩ := ex Θ hE
    have h := ((endAll X K).1 i b).2 n hn (ofReleaseK f)
    rw [e] at h
    have a := LanglandsGroupTheory.Represents.absolute h.1 hA
    exact ⟨a.1, fun Λ => FormsAsCovers.Close.exists_irreducible (a.2 Λ) h.2 fun v => by simp [FormsAsCovers.Statement.params]⟩
  · obtain ⟨X, e⟩ := ex Θ hE
    have h := ((endAll X K).1 i b).1 α
    rwa [e] at h
  · obtain ⟨e, l, c⟩ := (endAll Y K).2 t
    exact ⟨e, G.grandOver X e.1 e.2.2.1 l, c⟩

theorem glue (hG : Geo) (hA : Alw) (tinf : InfinitePlaceStep) (ind : St_ind) : WithoutList := by
  have H := allFrom (everyForm hG hA) ind
  refine ⟨everyForm hG hA, H, fun h => H ⟨tinf _ fun f => (h.1.1 f).2.2.2, weakInduction_of_C1 h.2⟩, fun h => ?_⟩
  have := FormsAsCovers.Close.cyclotomic
  have hI : WeakInduction ℚ GaussianRationalField := weakInduction_of_C1 (((h ℚ).2.2.2.2 GaussianRationalField).2 (.inr (IsCyclotomicExtension.Rat.isCMField GaussianRationalField (S := {4}) ⟨4, rfl, by norm_num⟩))).1
  exact H ⟨s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ GaussianRationalField hI (tinf ℚ fun f => (((GeneralLinearForms.main.2.2.2.2 h).2 ℚ).1.1 f).2.2.2), hI⟩

end GeneralLinearForms.Link.A
