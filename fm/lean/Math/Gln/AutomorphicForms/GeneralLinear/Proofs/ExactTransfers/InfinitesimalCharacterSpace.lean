import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Temperedness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_core

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem good_submodule_inf {n : ℕ} {P Q : Submodule ℂ (AdelicBoundedContinuous k n)} (hP : ClassicalMaassForms.Good P) (hQ : ClassicalMaassForms.Good Q) : ClassicalMaassForms.Good (P ⊓ Q) :=
  ⟨hP.1.inter hQ.1, fun w h y => ⟨hP.2.1 w h.1 y, hQ.2.1 w h.2 y⟩, fun w h β a b w' e => ⟨hP.2.2 w h.1 β a b w' e, hQ.2.2 w h.2 β a b w' e⟩⟩

theorem out2 (B : St_base) (hq : NumberFieldPlaces.St_q1) (tw : ClassicalMaassForms.St_Etw) (e0 : ClassicalMaassForms.GoodSpaceContainsEigenform) (orth : GodementJacquet.St_orth) (f : Form k) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (hT : SatOn T f a)
    (Q : Submodule ℂ (AdelicBoundedContinuous k f.n)) (hQ : ClassicalMaassForms.Good Q) (hw : ∀ w : AdelicBoundedContinuous k f.n, ⇑w = f.φ → w ∈ Q) :
    ∃ (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)) (u : ℝ), w ∈ Q ∧ InCuspidalClass ⟨f.n, f.pos, w, h⟩ w ∧ (∀ v ∈ T, Sat v w (a v)) ∧
      (∀ᶠ v in cofinite, ∀ a, Sat v f.φ a → Sat v w a) ∧ IsPositiveScalarInvariant (ClassicalMaassForms.tw u f.φ) ∧ IsPositiveScalarInvariant (ClassicalMaassForms.tw u w) ∧ ip (ClassicalMaassForms.tw u f.φ) (ClassicalMaassForms.tw u w) ≠ 0 := by
  obtain ⟨C, hC⟩ := f.cusp.bdd
  obtain ⟨w, h, S, b, M, u, hwQ, hd, hP, hb, hM, hL, z1, z2, hip⟩ := e0 k f T a Q (BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont C hC) hQ rfl (hw _ rfl) hT
  have hE : Eigen ⟨f.n, f.pos, w, h⟩ := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hP v hv⟩
  have hae : ∀ᶠ v in cofinite, ∀ a, Sat v f.φ a → Sat v w a := S.eventually_cofinite_notMem.mono fun v hv a' ha' => by
    have e : a' = b v := by
      by_contra hne
      refine hip (orth k f.n _ _ v _ _ f.pos (bz B tw f.cusp z1) (bz B tw h z2) ((tw k _ u _).2.2.2.2.2.2 v _ ha') ((tw k _ u _).2.2.2.2.2.2 v _ (hP v hv)) fun e => hne ?_)
      have : (q v : ℂ) ^ (-(u * I)) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff, not_and_or]
        have := (hq k).1 v
        exact Or.inl (by exact_mod_cast (by linarith : q v ≠ 0))
      exact Multiset.map_injective (mul_left_injective₀ this) e
    exact e ▸ hP v hv
  exact ⟨w, h, u, hwQ, ⟨h, hE.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, M, hM, hL⟩,
    fun v hv => hb v hv ▸ hP v (Finset.disjoint_right.1 hd hv), hae, z1, z2, hip⟩

def ShQ (f : Form k) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (Q : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Prop := SatOn T f a ∧ ClassicalMaassForms.Good Q ∧ (∀ w : AdelicBoundedContinuous k f.n, ⇑w = f.φ → w ∈ Q) ∧
  ∀ (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)), w ∈ Q → InCuspidalClass ⟨f.n, f.pos, w, h⟩ w → (∀ v ∈ T, Sat v w (a v)) → Form.IsTemperedAtAlmostAllPlaces ⟨f.n, f.pos, w, h⟩

theorem gen (B : St_base) (hq : NumberFieldPlaces.St_q1) (tw : ClassicalMaassForms.St_Etw) (e0 : ClassicalMaassForms.GoodSpaceContainsEigenform) (orth : GodementJacquet.St_orth) (sU : LocalZetaFunction.SatakeParametersUnique) (exE : CayleyRelation.CompletionRealOrComplex) (pc : PoincareParseval.AllPlaceFactorProperties) (pcI : PoincareParseval.InfinitePlaceFactorExists) (hm : ArchimedeanBounds.HaarMeasureAndTestFunctionsExist) (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates)
    (kil : GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer) (gd : FiniteTemperedness.St_good) (ptF : FiniteTemperedness.St_ptF) (endF : FiniteTemperedness.St_endF) (hw : WPr k) (rb : Rb k 0) (hT : HalfIntegralAtInfinity k) (ev : TemperedOfAlmostEverywhereTempered k) (f : Form k) (hF : HasIwahoriTypePlaces k (f.n - 1))
    {T a Q} (hs : ShQ f T a Q) : f.Tempered := by
  have hz : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) τ l, P.Inf → P.InfinitesimalCharacterCompatible τ → HasInfinitesimalCharacter τ f.φ l → ∀ z ∈ l, HasHalfIntegerRealPart z := by
    intro 𝕜 _ P τ l hP hτ hl
    obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
    have h1 := (hτ _ _ _).1 hl
    obtain ⟨Q', hQ, hm⟩ := (kil k 𝕜 P f ν l hP hν).2.2 h1.1
    obtain ⟨w, h, u, hwQ, hc, hv, -⟩ := out2 B hq tw e0 orth f T a hs.1 _ (good_submodule_inf hs.2.1 hQ)
      fun w e => ⟨hs.2.2.1 w e, (hm w).2 (e ▸ (wk 𝕜 f.n ν _ P.j f.φ l hν).1 h1)⟩
    obtain ⟨l', h2, h3⟩ := TemperedWhittakerRestriction.hi kil P hP hτ hT ⟨f.n, f.pos, w, h⟩ ν hν (hs.2.2.2 w h hwQ.1 hc hv)
    have := (((wk 𝕜 f.n ν _ P.j w l hν).2 ((hm w).1 hwQ.2)).2 fun g => w.continuous.comp (continuous_const.mul (pc k 𝕜 P f.n).cont.1)).2.2.1 l' h.ne (h3 w hc)
    exact this ▸ h2
  have h1 : ∀ v b, Sat v f.φ b → ∀ z ∈ b, ‖z‖ = 1 := fun v b hb => by
    obtain ⟨w, h, -, hQ, hc, hv, -⟩ := out2 B hq tw e0 orth f (insert v T) (Function.update a v b) (fun x hx => by
      by_cases e : x = v
      · rw [e, Function.update_self]; exact hb
      · rw [Function.update_of_ne e]; exact hs.1 x ((Finset.mem_insert.1 hx).resolve_left e)) Q hs.2.1 hs.2.2.1
    have hb' : Sat v w b := by simpa using hv v (Finset.mem_insert_self _ _)
    refine (ev.1 _ (hs.2.2.2 w h hQ hc fun x hx => ?_)).2.2.2.1 v b hb'
    by_cases e : x = v
    · rw [e, sU k v _ f.φ _ _ f.cusp.ne (hs.1 v (e ▸ hx)) hb]; exact hb'
    · simpa [Function.update_of_ne e] using hv x (Finset.mem_insert_of_mem hx)
  obtain ⟨w, h, u, hQ, hc, hv, hae, z1, z2, hip⟩ := out2 B hq tw e0 orth f T a hs.1 Q hs.2.1 hs.2.2.1
  have hf := hs.2.2.2 w h hQ hc hv
  have tr : ∀ {K : Type} [Field K] [TopologicalSpace K] {j : GL (Fin f.n) K →* G k f.n}, IsTemperedAtPlace j w → IsTemperedAtPlace j f.φ := fun ⟨ψ, p1, p2, p3⟩ =>
    ⟨ψ, p1, (hae.and p2).mono fun v e a ha => e.2 a (e.1 a ha), p3⟩
  have t := ev.1 _ hf
  refine ⟨fun v => tr (t.1 v), fun x hx => tr (t.2.1 x hx), fun x hx => tr (t.2.2.1 x hx), h1, fun v i c _ hi hU => ?_, fun τ l hl => ?_⟩
  · obtain ⟨n, hn, φ, hφ⟩ := f
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (endF k v m w h w (ptF k v m w h fun hm φ' w' κ μ => gd k v m w h φ' w' κ μ hm hw rb hF hf) hc).2 φ u i c hφ z1 z2 hip hi.le hU
  · rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).1 e
      exact hz ℝ P τ l p1 p2 hl
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).2 e e1 e2
      exact hz ℂ P τ l p1 p2 hl

theorem spc (exE : CayleyRelation.CompletionRealOrComplex) (pc : PoincareParseval.AllPlaceFactorProperties) (pcI : PoincareParseval.InfinitePlaceFactorExists) (hm : ArchimedeanBounds.HaarMeasureAndTestFunctionsExist) (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) (kil : GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer) (f : Form k) {τ l} (hl : HasInfinitesimalCharacter τ f.φ l) :
    ∃ Q : Submodule ℂ (AdelicBoundedContinuous k f.n), ClassicalMaassForms.Good Q ∧ (∀ w : AdelicBoundedContinuous k f.n, ⇑w = f.φ → w ∈ Q) ∧ ∀ (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)), w ∈ Q → InCuspidalClass ⟨f.n, f.pos, w, h⟩ w →
      ∀ (g : Form k) l', Same ⟨f.n, f.pos, w, h⟩ g → HasInfinitesimalCharacter τ g.φ l' → l' = l := by
  have key : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜), P.Inf → P.InfinitesimalCharacterCompatible τ → ∃ Q : Submodule ℂ (AdelicBoundedContinuous k f.n), ClassicalMaassForms.Good Q ∧ (∀ w : AdelicBoundedContinuous k f.n, ⇑w = f.φ → w ∈ Q) ∧
      ∀ (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)), w ∈ Q → InCuspidalClass ⟨f.n, f.pos, w, h⟩ w → ∀ (g : Form k) l', Same ⟨f.n, f.pos, w, h⟩ g → HasInfinitesimalCharacter τ g.φ l' → l' = l := by
    intro 𝕜 _ P hP hτ
    obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
    have h1 := (hτ _ _ _).1 hl
    obtain ⟨Q, hQ, hm⟩ := (kil k 𝕜 P f ν l hP hν).2.2 h1.1
    refine ⟨Q, hQ, fun w e => (hm w).2 (e ▸ (wk 𝕜 f.n ν _ P.j f.φ l hν).1 h1), fun w h hw hc g l' hs hg => ?_⟩
    exact (((wk 𝕜 f.n ν _ P.j w l hν).2 ((hm w).1 hw)).2 fun g => w.continuous.comp (continuous_const.mul (pc k 𝕜 P f.n).cont.1)).2.2.1 l' h.ne
      ((kil k 𝕜 P ⟨f.n, f.pos, w, h⟩ ν l' hP hν).2.1 g w hs ((hτ _ _ _).1 hg) hc)
  rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
  · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).1 e
    exact key ℝ P p1 p2
  · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).2 e e1 e2
    exact key ℂ P p1 p2

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace
