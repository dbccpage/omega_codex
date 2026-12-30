import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.WhittakerRestriction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_core
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem bz (B : St_base) (tw : ClassicalMaassForms.St_Etw) {n : ℕ} {φ : G k n → ℂ} (h : IsCuspForm φ) {u : ℝ} (hz : IsPositiveScalarInvariant (ClassicalMaassForms.tw u φ)) : IsBoundedAutomorphicScalarFixed (ClassicalMaassForms.tw u φ) :=
  have h' := (tw k n u φ).2.2.2.1 h
  ⟨h'.cont, h'.bdd, ((B.cusp k n _).1 h').1, hz⟩

theorem out (B : St_base) (hq : NumberFieldPlaces.St_q1) (tw : ClassicalMaassForms.St_Etw) (e0 : ClassicalMaassForms.GoodSpaceContainsEigenform) (orth : GodementJacquet.St_orth) (f : Form k) (hs : TemperedEverywhere.ClassTemperedAlmostEverywhere f) (T : Finset (Pl k)) (a : Pl k → Multiset ℂ) (hT : SatOn T f a)
    (Q : Submodule ℂ (AdelicBoundedContinuous k f.n)) (hQ : ClassicalMaassForms.Good Q) (hw : ∀ w : AdelicBoundedContinuous k f.n, ⇑w = f.φ → w ∈ Q) :
    ∃ (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)) (u : ℝ), w ∈ Q ∧ InCuspidalClass ⟨f.n, f.pos, w, h⟩ w ∧ Form.IsTemperedAtAlmostAllPlaces ⟨f.n, f.pos, w, h⟩ ∧ (∀ v ∈ T, Sat v w (a v)) ∧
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
  exact ⟨w, h, u, hwQ, ⟨h, hE.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, M, hM, hL⟩, hs _ rfl hE hae,
    fun v hv => hb v hv ▸ hP v (Finset.disjoint_right.1 hd hv), hae, z1, z2, hip⟩

theorem good {n : ℕ} : ClassicalMaassForms.Good (⊤ : Submodule ℂ (AdelicBoundedContinuous k n)) := ⟨isClosed_univ, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

theorem tmp (sU : LocalZetaFunction.SatakeParametersUnique) {n : ℕ} {hn : 0 < n} {φ w ψ : G k n → ℂ} {h : IsCuspForm w} (hae : ∀ᶠ v in cofinite, ∀ a, Sat v φ a → Sat v w a) (hc : InCuspidalClass ⟨n, hn, w, h⟩ ψ)
    {K : Type} [Field K] [TopologicalSpace K] {j : GL (Fin n) K →* G k n} (hl : HasAlmostSquareIntegrableCoefficient j ψ) : IsTemperedAtPlace j φ := by
  obtain ⟨h1, h2, -⟩ := hc
  refine ⟨ψ, h1, ?_, hl⟩
  filter_upwards [hae, h2] with v h3 ⟨b, h4, h5⟩ a ha
  rw [sU k v n w a b h.ne (h3 a ha) h4]
  exact h5

theorem hz (B : St_base) (hq : NumberFieldPlaces.St_q1) (tw : ClassicalMaassForms.St_Etw) (e0 : ClassicalMaassForms.GoodSpaceContainsEigenform) (orth : GodementJacquet.St_orth) (pc : PoincareParseval.AllPlaceFactorProperties) (hm : ArchimedeanBounds.HaarMeasureAndTestFunctionsExist) (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) (kil : GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer)
    {𝕜 : Type} [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) {τ} (hP : P.Inf) (hτ : P.InfinitesimalCharacterCompatible τ) (hT : HalfIntegralAtInfinity k) (f : Form k) (hs : TemperedEverywhere.ClassTemperedAlmostEverywhere f) {l} (hl : HasInfinitesimalCharacter τ f.φ l) : ∀ z ∈ l, HasHalfIntegerRealPart z := by
  obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
  have h1 := (hτ _ _ _).1 hl
  obtain ⟨Q, hQ, hm⟩ := (kil k 𝕜 P f ν l hP hν).2.2 h1.1
  obtain ⟨w, h, u, hwQ, hc, hf, -⟩ := out B hq tw e0 orth f hs ∅ (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _)) Q hQ
    fun w e => (hm w).2 (e ▸ (wk 𝕜 f.n ν _ P.j f.φ l hν).1 h1)
  obtain ⟨l', h2, h3⟩ := TemperedWhittakerRestriction.hi kil P hP hτ hT ⟨f.n, f.pos, w, h⟩ ν hν hf
  have := (((wk 𝕜 f.n ν _ P.j w l hν).2 ((hm w).1 hwQ)).2 fun g => w.continuous.comp (continuous_const.mul (pc k 𝕜 P f.n).cont.1)).2.2.1 l' h.ne (h3 w hc)
  exact this ▸ h2

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → ClassicalMaassForms.St_Etw → ClassicalMaassForms.GoodSpaceContainsEigenform → GodementJacquet.St_orth → LocalZetaFunction.SatakeParametersUnique → WhittakerRays.St_sph → RankinSelbergIntegrals.St_herm → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → FiniteTemperedness.St_good → FiniteTemperedness.St_ptF → FiniteTemperedness.St_endF → TemperedEverywhere.TemperedAtInfinitePlaces → TemperedEverywhere.St_core := by
  intro B hq tw e0 orth sU sph herm exE pc pcI hm wk kil gd ptF endF tI k _ _ _ hw rb hT ⟨n, hn, φ, hφ⟩ hF hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, h, u, -, hc, hf, -, hae, z1, z2, hip⟩ := out B hq tw e0 orth _ hs ∅ (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _)) ⊤ good fun _ _ => trivial
  have fin := fun v => endF k v m w h w (ptF k v m w h fun hm φ' w' κ μ => gd k v m w h φ' w' κ μ hm hw rb hF hf) hc
  refine ⟨fun v => tmp sU hae hc (fin v).1, fun x hx => ?_, fun x hx => ?_, fun v a ha z hz => ?_, fun v i c _ hi hU => (fin v).2 φ u i c hφ z1 z2 hip hi.le hU, fun τ l hl => ?_⟩
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k x x.embedding x.mk_embedding).1 (InfinitePlace.Completion.ringEquivRealOfIsReal hx)
    obtain ⟨ψ, h1, h2⟩ := tI k ℝ P _ ⟨m + 1, hn, w, h⟩ p1 p2 hT hF hf
    exact tmp sU hae h1 (p3 _ ▸ h2)
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k x x.embedding x.mk_embedding).2 (InfinitePlace.Completion.ringEquivComplexOfIsComplex hx)
      (InfinitePlace.Completion.isometry_extensionEmbedding x).continuous fun y => InfinitePlace.Completion.extensionEmbedding_coe x _
    obtain ⟨ψ, h1, h2⟩ := tI k ℂ P _ ⟨m + 1, hn, w, h⟩ p1 p2 hT hF hf
    exact tmp sU hae h1 (p3 _ ▸ h2)
  · obtain ⟨w', h', -, -, -, hf', hv, -⟩ := out B hq tw e0 orth _ hs {v} (fun _ => a) (fun x hx => Finset.mem_singleton.1 hx ▸ ha) ⊤ good fun _ _ => trivial
    have hS := hv v (Finset.mem_singleton_self v)
    have hl : 0 < Real.log (q v) := Real.log_pos (by have := (hq k).1 v; linarith)
    have le : ∀ z ∈ a, z ≠ 0 ∧ Real.log ‖z‖ ≤ 0 := fun z hz => by
      have r := sph k v _ a (hf'.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩) hS z hz
      have := rb _ v z hf' r
      rw [ht, div_le_iff₀ hl, zero_mul] at this
      exact ⟨r.1, this⟩
    have h2 := (le (conj z)⁻¹ (herm k ⟨_, hn, φ, hφ⟩ v a ha ▸ Multiset.mem_map_of_mem _ hz)).2
    rw [norm_inv, norm_conj, Real.log_inv] at h2
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (le z hz).1) (by linarith [(le z hz).2])
  · rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).1 e
      exact hz B hq tw e0 orth pc hm wk kil P p1 p2 hT _ hs hl
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).2 e e1 e2
      exact hz B hq tw e0 orth pc hm wk kil P p1 p2 hT _ hs hl

end GeneralLinearForms.Proofs₂.TemperedEverywhere_core
