import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BumpFunction

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)


variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}
theorem cpt_S {E : Set (GL (Fin m) (EE K))} (hE : IsCompact E) (L : ∀ w : Pl K, Set (AdicGeneralLinear w m)) (hL : ∀ w, IsCompact (L w)) (S : Finset (Pl K)) :
    ∃ Ω, IsCompact Ω ∧ ∀ g : G K m, glInfiniteComponent g ∈ E → (∀ w ∈ S, gv w g ∈ L w) → (∀ w ∉ S, gv w g ∈ KO w m) → g ∈ Ω := by
  have := s_Ra_adelesLocallyCompact K
  have A := adelicAnalysis_aux_three_holds K m
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_, (hE.image A.cont.2.1).mul Bump.cpt_K, fun g h _ h' => ⟨_, ⟨_, h, rfl⟩, (jE (glInfiniteComponent g))⁻¹ * g, ⟨?_, fun w => ?_⟩, by simp⟩⟩
    · simp [(A.jE _).1]
    · simpa [(A.jE _).2] using h' w (by simp)
  | insert u S hu ih =>
    obtain ⟨Ω, c, h⟩ := ih
    refine ⟨_, ((hL u).image (GeneralLinearForms.Proofs₂.LocalEmbeddingContinuity.jFin_cont (adelic_analysis_basis_statement K) u)).mul c, fun g h1 h2 h3 => ⟨_, ⟨_, h2 u (by simp), rfl⟩, (finitePlaceEmbedding u (gv u g))⁻¹ * g, h _ ?_ (fun w hw => ?_) fun w hw => ?_, by simp⟩⟩
    · simpa [(A.jF _ _).1] using h1
    · simpa [(A.jF _ _).2.2 w (ne_of_mem_of_not_mem hw hu)] using h2 w (by simp [hw])
    · rcases eq_or_ne w u with rfl | n
      · simp [(A.jF _ _).2.1]
      · simpa [(A.jF _ _).2.2 w n] using h3 w (by simp [hw, n])
theorem cpt_prod {E : Set (GL (Fin m) (EE K))} (hE : IsCompact E) {C : ∀ v : Pl k, Set (GL (Fin m) (CompletionsAbove K v))} (hC : ∀ v, IsCompact (C v))
    (h : ∀ᶠ v in cofinite, C v ⊆ IntegralGLAbove K v m) : IsCompact {g : G K m | glInfiniteComponent g ∈ E ∧ ∀ v, mp (ProjectionToCompletionsAbove v) g ∈ C v} := by
  have f := eventually_cofinite_under₇ (K := K) h
  obtain ⟨Ω, c, hΩ⟩ := cpt_S hE (fun w => cw (ovr k w) '' C _) (fun w => (hC _).image (continuous_componentAbove (ovr k w))) (Set.Finite.toFinset f)
  refine c.of_isClosed_subset ?_ fun g hg => hΩ g hg.1 (fun w _ => ⟨_, hg.2 _, rfl⟩) fun w hw => mem_integralGLAbove_iff_component.1 ((not_not.1 fun n => hw ((Set.Finite.mem_toFinset f).2 n) : C _ ⊆ _) (hg.2 _)) (ovr k w)
  rw [Set.setOf_and, Set.setOf_forall]
  exact (hE.isClosed.preimage (adelicAnalysis_aux_three_holds K m).cont.1).inter (isClosed_iInter fun v => (hC v).isClosed.preimage (mPv_cont v))
theorem nhd_prod {E : Set (GL (Fin m) (EE K))} (hE : E ∈ 𝓝 1) {C : ∀ v : Pl k, Set (GL (Fin m) (CompletionsAbove K v))} (hC : ∀ v, C v ∈ 𝓝 1)
    (h : ∀ᶠ v in cofinite, ↑(IntegralGLAbove K v m) ⊆ C v) : {g : G K m | glInfiniteComponent g ∈ E ∧ ∀ v, mp (ProjectionToCompletionsAbove v) g ∈ C v} ∈ 𝓝 1 := by
  have A := adelicAnalysis_aux_three_holds K m
  filter_upwards [A.opn 1 1 one_pos, A.cont.1.tendsto' 1 1 (map_one _) hE,
    (Set.Finite.eventually_all h).2 fun v _ => (mPv_cont v).tendsto' 1 1 (map_one _) (hC v)] with g h1 h2 h3
  refine ⟨h2, fun v => ?_⟩
  by_cases hv : ↑(IntegralGLAbove K v m) ⊆ C v
  exacts [hv (mem_integralGLAbove_iff_component.2 fun w => (h1.2.2 w.1).1), h3 v hv]
theorem fin_supp {ι : Type} {Y : ι → Type} {f : ∀ i, Y i → ℂ} {S : ∀ i, Set (Y i)} {y : ∀ i, Y i} (h : ∀ᶠ i in cofinite, f i = ind (S i))
    (h' : ∀ᶠ i in cofinite, y i ∈ S i) : Function.HasFiniteMulSupport fun i => f i (y i) :=
  ((h.and h').mono fun i hi => by rw [hi.1]; exact Set.indicator_of_mem hi.2 _ : ∀ᶠ i in cofinite, f i (y i) = 1)

variable (X : CyclicTwistData k K)
theorem CyclicTwistData.join {CE : Set (GL (Fin m) (EE K))} {C : ∀ v : Pl k, Set (GL (Fin m) (CompletionsAbove K v))} (h : ∀ᶠ v in cofinite, C v ⊆ IntegralGLAbove K v m) (g : G K m)
    (h1 : ∃ x, ∃ c ∈ CE, glInfiniteComponent g = mp (X.ιE : EE k →+* EE K) x * c) (h2 : ∀ v, ∃ x, ∃ c ∈ C v, mp (ProjectionToCompletionsAbove v) g = mp (lv X.toExt v) x * c) :
    ∃ x, ∃ c ∈ {g : G K m | glInfiniteComponent g ∈ CE ∧ ∀ v, mp (ProjectionToCompletionsAbove v) g ∈ C v}, g = mp X.ι x * c := by
  obtain ⟨x0, c0, hc0, e0⟩ := h1
  choose x c hc e using h2
  obtain ⟨y, y1, y2⟩ := (adelicAnalysis_aux_three_holds k m).ex x0 x ((h.and (mPv_ae g)).mono fun v hv => X.mp_lv_mem_KV_iff.1 (by
    rw [← mul_inv_eq_of_eq_mul (e v)]; exact mul_mem hv.2 (inv_mem (hv.1 (hc v)))))
  refine ⟨y, (mp X.ι y)⁻¹ * g, ⟨?_, fun v => ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  · rwa [map_mul, map_inv, ginf_mp_iota, y1, e0, inv_mul_cancel_left]
  · rw [map_mul, map_inv, mPv_ι, y2, e, inv_mul_cancel_left]; exact hc v

theorem s_glue : St_glue X := fun m CE a C hE hC h => by
  have h1 := h.mono fun _ => And.left
  have sp : ∀ {G G' : Type} [Group G] [Group G'] {e : G →* G'} {C : Set G'} {g}, g ∈ Set.range e * C ↔ ∃ x, ∃ c ∈ C, g = e x * c :=
    ⟨by rintro ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩; exact ⟨x, c, hc, rfl⟩, by rintro ⟨x, c, hc, rfl⟩; exact ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩⟩
  refine ⟨⟨⟨by rw [map_one]; exact hE.one, fun v => by rw [map_one]; exact (hC v).one⟩, cpt_prod hE.cpt (fun v => (hC v).cpt) h1,
    fun x c hc c' hc' e => ⟨?_, fun v => ?_⟩, fun x c hc => ?_, hE.cont.comp (adelicAnalysis_aux_three_holds K m).cont.1.continuousOn fun g hg => ?_, ?_,
    mem_of_superset (nhd_prod hE.nhd (fun v => (hC v).nhd) (h.mono fun _ => And.right)) fun g hg =>
      sp.2 (X.join h1 g (sp.1 hg.1) fun v => sp.1 (hg.2 v))⟩, fun fE fE' f f' γ hf mE mV mK => ?_⟩
  · have := e.1
    rw [map_mul, ginf_mp_iota] at this ⊢
    exact hE.cl _ _ hc.1 _ hc'.1 this
  · have := e.2 v
    rw [map_mul, mPv_ι] at this ⊢
    exact (hC v).cl _ _ (hc.2 v) _ (hc'.2 v) this
  · rw [Function.comp_apply, map_mul, ginf_mp_iota, hE.inv _ _ hc.1]; rfl
  · obtain ⟨x, c, hc, rfl⟩ := sp.1 hg
    exact sp.2 ⟨_, _, hc.1, by rw [map_mul, ginf_mp_iota]⟩
  · rw [Function.comp_apply, map_one]; exact hE.pos
  have s (g : G k m) := fin_supp (hf.mono fun _ => And.left) ((adelicAnalysis_aux_three_holds k m).ae g)
  have s' (g : G K m) := fin_supp (hf.mono fun _ => And.right) (mPv_ae g)
  obtain mE | ⟨pE, qE, mE⟩ := mE
  · refine .inl ⟨fun x => ?_, fun y c => ?_⟩
    · rw [tf, map_mul, map_mul, map_inv, mE.1, zero_mul]
    · rw [tf, mE.2 _ (by simpa only [ginf_mp_iota, map_nrm _ X.ginf_mp_s] using glInfiniteComponent.map_isConj c), zero_mul]
  by_cases z : ∃ v, M0 (mp (lv X.toExt v)) (mp (X.sv v)) (finrank k K) (f v) (f' v) (gv v γ)
  · obtain ⟨v, z⟩ := z
    refine .inl ⟨fun x => ?_, fun y c => ?_⟩
    · rw [tf, finprod_eq_zero _ v (by rw [map_mul, map_mul, map_inv, z.1]) (s _), mul_zero]
    · rw [tf, finprod_eq_zero _ v (z.2 _ (by simpa only [mPv_ι, map_nrm _ (X.mPv_s v)] using (mp (ProjectionToCompletionsAbove v)).map_isConj c)) (s' _), mul_zero]
  have : ∀ v, ∃ p, (X.MtV (m := m) v (IntegralGLAbove K v m) (C v) (f v) (f' v) (gv v γ) → p ∈ IntegralGLAbove K v m) ∧
      M1 (mp (lv X.toExt v)) (mp (X.sv v)) (finrank k K) (C v) 1 (f v) (f' v) (gv v γ) p := fun v => by
    by_cases t : X.MtV (m := m) v (IntegralGLAbove K v m) (C v) (f v) (f' v) (gv v γ)
    · obtain ⟨p, hp, t⟩ := t.resolve_left fun t => z ⟨v, t⟩
      exact ⟨p, fun _ => hp, t⟩
    · obtain ⟨p, -, t'⟩ := (mV v).resolve_left fun t => z ⟨v, t⟩
      exact ⟨p, fun e => absurd e t, t'⟩
  choose p hp mV using this
  obtain ⟨P, rfl, e⟩ := mPv_ex pE p (mK.mono hp)
  obtain rfl : p = fun v => mp (ProjectionToCompletionsAbove v) P := (funext e).symm
  refine .inr ⟨P, (X.ginf_mp_s P).trans qE, mPv_ext (k := k) ?_ fun v => ?_, mPv_ext (k := k) ?_ fun v => ?_, fun x c hc => ?_,
    fun g hg => X.join h1 g (mE.2.2.2 _ fun e => hg ?_) fun v => (mV v).2.2.2 _ fun e => hg ?_⟩
  · rw [map_mul, map_mul, ginf_mp_iota, mE.1.eq]
  · rw [map_mul, map_mul, mPv_ι, (mV v).1.eq]
  · rw [map_nrm _ X.ginf_mp_s, ginf_mp_iota, mE.2.1]
  · rw [map_nrm _ (X.mPv_s v), mPv_ι, (mV v).2.1]
  · rw [tf, tf, ← smul_mul_assoc]
    congr 1
    · rw [map_mul, map_mul, map_inv, X.ginf_mp_s, map_mul glInfiniteComponent, ginf_mp_iota, mE.2.2.1 _ _ hc.1, map_mul, map_mul, map_inv]; rfl
    · refine finprod_congr fun v => ?_
      rw [map_mul, map_mul, map_inv, X.mPv_s, map_mul (mp (ProjectionToCompletionsAbove v)), mPv_ι, (mV v).2.2.1 _ _ (hc.2 v), map_mul, map_mul, map_inv]
      exact one_smul _ _
  · rw [tf, map_mul, map_mul, map_inv, X.ginf_mp_s, e, zero_mul]
  · rw [tf, finprod_eq_zero _ v (by rw [map_mul, map_mul, map_inv, X.mPv_s, e]) (s' _), mul_zero]

end GeneralLinearForms.TwistedTrace
