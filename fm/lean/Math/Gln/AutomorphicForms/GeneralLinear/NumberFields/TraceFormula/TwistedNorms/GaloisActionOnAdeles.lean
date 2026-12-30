import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleEmbedding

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


variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] [IsGalois k K] {X : Ext k K}
  {σ : Gal(K/k)} (g : ∀ ρ, ρ ∈ Subgroup.zpowers σ)
section
variable {v : Pl k} {π : Ov K v → Ov K v} {s : CompletionsAbove K v →+* CompletionsAbove K v} (h0 : ∀ x w, x (π w) = 0 → s x w = 0)
include h0
theorem pow_zero_at (x) (i : ℕ) (w) (h : x (π^[i] w) = 0) : (s ^ i) x w = 0 := by
  induction i generalizing w with
  | zero => exact h
  | succ i ih => rw [ringHom_pow_succ_apply]; exact h0 _ _ (ih _ h)
variable {b : k →+* v.adicCompletion k} {a : K →+* CompletionsAbove K v} (S : IsCyclicCompletion σ b a (lv X v) s)
include g S
theorem surjective_iterate_placesAbove (w : Ov K v) : Function.Surjective fun i : Fin (finrank k K) => π^[i] w := fun w' => by
  by_contra hc
  have z : ∀ x : CompletionsAbove K v, (∀ u ≠ w', x u = 0) → Tr s (finrank k K) x = 0 := fun x hx => by
    obtain ⟨c, e⟩ := S.tr g x
    have : X.loc w.1 v w.2 c = 0 := by
      rw [← localEmbedding_apply₃, e, Tr_apply, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => pow_zero_at h0 x i w (hx _ fun e => hc ⟨⟨i, Finset.mem_range.1 hi⟩, e⟩)
    rw [← e, (map_eq_zero _).1 this, map_zero]
  have := S.sum g (Module.finBasis k K) (Pi.single w' 1)
  rw [Finset.sum_eq_zero fun i _ => by rw [z _ fun u n => by rw [Pi.mul_apply, Pi.single_eq_of_ne n, zero_mul], zero_mul]] at this
  simpa using congrFun this w'
theorem existsUnique_iterate_eq_of_splits (h : Splits K v) (w w' : Ov K v) : ∃! i, i < finrank k K ∧ π^[i] w = w' := by
  have B := (surjective_iterate_placesAbove g h0 S w).bijective_of_nat_card_le (by simp [card_placesAbove_of_splits h])
  obtain ⟨i, hi⟩ := B.2 w'
  exact ⟨i, ⟨i.2, hi⟩, fun j hj => congrArg Fin.val (B.1 (a₁ := ⟨j, hj.1⟩) (hj.2.trans hi.symm))⟩
theorem tr_at (h : Splits K v) (w : Ov K v) (x : CompletionsAbove K v) (hx : ∀ u ≠ w, x u = 0) : Tr s (finrank k K) x w = x w := by
  rw [Tr_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 Module.finrank_pos) fun i hi n => pow_zero_at h0 x i w
    (hx _ fun e => n ((existsUnique_iterate_eq_of_splits g h0 S h w w).unique ⟨Finset.mem_range.1 hi, e⟩ ⟨Module.finrank_pos, rfl⟩))]
  rfl
end

include g in
theorem psi_tr {s : Ad K →+* Ad K} (S : IsCyclicCompletion σ (algebraMap k _) (algebraMap K _) X.ι s) (z c) (h : X.ι c = Tr s (finrank k K) z) : psi z = psi c := by
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨d, rfl, -⟩ := S.bas g (Module.finBasis k K) z
  simp only [map_sum, S.tl, S.ta g, ← map_mul] at h
  rw [← map_sum] at h
  rw [S.inj h]
  induction (Finset.univ : Finset (Fin (finrank k K))) using Finset.induction_on with
  | empty => simpa using Proofs₂.QuadraticExtensionData.psi_rel adelic_analysis_basis_statement adelic_analysis_strong_approximation adelic_analysis_additive_character X 0 0
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (adelic_analysis_additive_character k).1, (adelic_analysis_additive_character K).1, ih, mul_comm (X.ι _),
      Proofs₂.QuadraticExtensionData.psi_rel adelic_analysis_basis_statement adelic_analysis_strong_approximation adelic_analysis_additive_character, mul_comm (d i)]
theorem Tr_semi {A B : Type} [CommRing A] [CommRing B] {s : A →+* A} {t : B →+* B} (p : A →+* B) (h : ∀ x, p (s x) = t (p x)) (r : ℕ) (x) :
    p (Tr s r x) = Tr t r (p x) := by simp only [Tr_apply, map_sum, semiconj_ringHom_pow_apply p h]

variable (k K) in
omit [IsGalois k K] in
theorem s_ad : St_ad k K := by
  intro _ _
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  have B := adelic_analysis_basis_statement k
  have B' := adelic_analysis_basis_statement K
  obtain ⟨X⟩ := adelicAnalysis_aux_four_holds k K
  obtain ⟨σ, g⟩ := IsCyclic.exists_generator (α := Gal(K/k))
  obtain ⟨s, sE, π₀, t, cs, h1, h2, h3, h4, h5, h6⟩ := ex_map (σ : K →+* K)
  have S := isCyclicCompletion_adele X σ s sE cs h1 h2 h3
  have un : ∀ w, (π₀ w).under (𝓞 k) = w.under (𝓞 k) := fun w => HeightOneSpectrum.ext (Ideal.ext fun x =>
    h6 w (algebraMap _ _ x) (algebraMap _ _ x) (σ.commutes (x : k)))
  let π (v : Pl k) (w : Ov K v) : Ov K v := ⟨π₀ w.1, (un _).trans w.2⟩
  let sv (v : Pl k) : CompletionsAbove K v →+* CompletionsAbove K v := RingHom.pi fun w => (t w.1).comp (Pi.evalRingHom _ (π v w))
  have hv : ∀ v x, ProjectionToCompletionsAbove v (s x) = sv v (ProjectionToCompletionsAbove v x) := fun v x => funext fun w => h4 w.1 x
  have h0 : ∀ v x w, x (π v w) = 0 → sv v x w = 0 := fun v x w h => (congrArg (t w.1) h).trans (map_zero _)
  have cv : ∀ v, Continuous (sv v) := fun v => continuous_pi fun w => by
    have : ⇑(t w.1) = fun x => pv w.1 (s (ev _ x)) := funext fun x => by rw [h4, (B'.ev _ x).2.1]
    have c : Continuous (t w.1) := by rw [this]; exact (B'.cont.2.2 _).1.comp (cs.comp (B'.cont.2.2 _).2)
    exact c.comp (continuous_apply (π v w))
  have SV (v) := S.move (pv v) (ProjectionToCompletionsAbove v) (lv X v) (sv v) (continuous_Pv v) (pv_surjective v) (Pv_surjective₂ v) (Pv_iota_eq_lv_pv X v) (hv v) (cv v) (lv X v).injective (isClosedEmbedding_lv X v).isClosed_range
  have SE := S.move pinf pinf (X.ιE : EE k →+* EE K) (sE : EE K →+* EE K) B'.cont.1 pinf_surjective pinf_surjective X.inf h2 sE.toLinearMap.continuous_of_finiteDimensional
    (ιE_emb X).injective (ιE_emb X).isClosed_range
  let so (v : Pl k) : IntegersAbove K v →+* IntegersAbove K v := (sv v).restrict _ _ fun x h => mem_integersAbove_iff.2 fun w => h5 _ _ (mem_integersAbove_iff.1 h (π v w))
  let P := Field.powerBasisOfFiniteOfSeparable k K
  have : IsArtinianRing (EE K) := .of_finite ℝ _
  refine ⟨{ X with
    σ := σ, s := s, sE := sE, sv := sv, so := so, θ := P.gen, gal := inferInstance, gen := g, fib := fun _ => ⟨inferInstance, inferInstance⟩,
    cs := ⟨cs, cv⟩, emb := ⟨ι_emb X, isClosedEmbedding_lv X⟩, cmp := ⟨h1, h2, hv, fun _ _ => rfl⟩, pow := S.pow g,
    cyc := fun m => ⟨?_, SE.cyc g P.adjoin_gen_eq_top m, fun v => (SV v).cyc g P.adjoin_gen_eq_top m, ?_⟩,
    fix := ⟨S.fix g, SE.fix g, fun v => (SV v).fix g⟩, int := localEmbedding_mem_integersAbove_iff X, bas := ⟨P.adjoin_gen_eq_top, fun v x => ?_⟩, scal := embedding_realScalar_eq_finrank_mul X,
    iso' := fun v h w => ?_, rot := fun v h => ?_ }⟩
  · let : TopologicalSpace K := ⊥
    have : DiscreteTopology K := ⟨rfl⟩
    exact IsCyclicCompletion.cyc g (b := .id k) (a := .id K) (l := algebraMap k K) ⟨continuous_bot, fun _ => rfl, σ.commutes, fun _ => rfl, (algebraMap k K).injective,
      isClosed_discrete _, fun Q _ h x => by simpa using h 1 x⟩ P.adjoin_gen_eq_top m
  · filter_upwards [eventually_Pv_mem_OV (k := k) (algebraMap K (Ad K) P.gen), eventually_isUnit_OV (k := k) (K := K) (Nat.cast_ne_zero.2 (finrank k K * m * finrank k K).factorial_ne_zero),
      (Finset.eventually_all (Finset.Ioo 0 (finrank k K))).2 fun j hj =>
        eventually_isUnit_OV (k := k) (gen_ne g P.adjoin_gen_eq_top j (Finset.mem_Ioo.1 hj).1 (Finset.mem_Ioo.1 hj).2)] with v a1 a2 a3
    have e (i x) := semiconj_ringHom_pow_apply (s := so v) (t := sv v) Subtype.val (fun _ => rfl) i x
    refine ⟨Module.finrank_pos, RingHom.ext fun x => Subtype.ext (by rw [e, (SV v).pow g]; rfl), finrank k K, ⟨_, a1⟩, (encard_maximal_OV_le v).trans ?_, a2 _ (by simp),
      fun j j0 j1 => a3 j (Finset.mem_Ioo.2 ⟨j0, j1⟩) _ ?_⟩
    · simpa using Nat.card_le_card_of_surjective _ (surjective_iterate_placesAbove g (h0 v) (SV v) (Classical.arbitrary _))
    · rw [AddSubgroupClass.coe_sub, e, map_sub, map_sub]
      exact congrArg _ ((SV v).pa j _)
  · simpa [← map_pow] using (SV v).bas g (P.basis.reindex (finCongr P.finrank.symm)) x
  · have qq : Ideal.absNorm w.1.asIdeal = Ideal.absNorm v.asIdeal := by
      have := Proofs₂.AdelicExtensionEmbedding.lies w.1 v w.2
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal, (h w.1 w.2).2, pow_one]
    refine ⟨⟨RingHom.injective _, fun y => ?_⟩, congrArg Nat.cast qq, fun x => ⟨?_, psi_tr g S _ _ (adele_ext_pinf_Pv (k := k) ?_ fun u => ?_)⟩⟩
    · obtain ⟨c, e⟩ := (SV v).tr g (Pi.single w y)
      exact ⟨c, by simpa [tr_at g (h0 v) (SV v) h w (Pi.single w y) fun u n => Pi.single_eq_of_ne n _] using congrFun e w⟩
    · rw [Proofs₂.AdeleNormBasics.nrm_def, Proofs₂.AdeleNormBasics.nrm_def, X.val, (h w.1 w.2).1, pow_one]
      simp only [qq]
    · rw [Tr_semi (t := (sE : EE K →+* EE K)) pinf h2, X.inf, (B.ev _ _).1, (B'.ev _ _).1, map_zero, map_zero]
    · rw [Tr_semi _ (hv u), Pv_iota_eq_lv_pv]
      rcases eq_or_ne u v with rfl | n
      · obtain ⟨c, e⟩ := (SV u).tr g (ProjectionToCompletionsAbove u (ev w.1 (X.loc w.1 u w.2 x)))
        have := congrFun e w
        rw [tr_at g (h0 u) (SV u) h w (ProjectionToCompletionsAbove u (ev w.1 _)) fun w' n => (B'.ev _ _).2.2 _ fun e => n (Subtype.ext e), Pv_apply_eq_pv, (B'.ev _ _).2.1] at this
        rw [← e, (B.ev _ _).2.1, RingHom.injective _ this]
      · rw [(B.ev _ _).2.2 u n, show ProjectionToCompletionsAbove u (ev w.1 (X.loc w.1 v w.2 x)) = 0 from funext fun w' =>
          (B'.ev _ _).2.2 _ fun e => n (by rw [← w'.2, e, w.2]), map_zero, map_zero]
  · have o : Function.Surjective (π v) := fun w => by
      obtain ⟨i, e⟩ := surjective_iterate_placesAbove g (h0 v) (SV v) (π v w) w
      exact ⟨(π v)^[i] w, ((Function.Commute.refl _).iterate_right i w).trans e⟩
    refine ⟨.ofBijective _ o.bijective_of_finite, fun w w' => ?_, fun y => funext fun w => congrFun ((SV v).sl (y (π v w))) w⟩
    simp only [Equiv.Perm.coe_pow]
    exact existsUnique_iterate_eq_of_splits g (h0 v) (SV v) h w w'

end GeneralLinearForms.TwistedTrace
