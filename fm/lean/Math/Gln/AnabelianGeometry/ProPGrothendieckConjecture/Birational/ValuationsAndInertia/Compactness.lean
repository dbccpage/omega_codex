import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField MvPolynomial
open scoped Pointwise
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem sd_up {F : IntermediateField k Ω} {s : Set Ω} (e : adjoin k s = F) (σ : Ω ≃+* Ω) (c : ∀ a, σ (algebraMap k Ω a) = algebraMap k Ω a) (h : ∀ x ∈ s, σ x = x) : ∃ τ : Ω ≃ₐ[F] Ω, ∀ x, τ x = σ x :=
  ⟨.ofRingEquiv (f := σ) fun x => (e.ge.trans (adjoin_le_iff.2 h) : F ≤ (RingHom.eqLocusField σ.toRingHom (.id Ω)).toIntermediateField c) x.2, fun _ => rfl⟩
theorem sd_le {V : ValuationSubring Ω} (hk : ∀ a, algebraMap k Ω a ∈ V) {j : ℕ} {t : Fin j → Ω} (h : IsMulIndependentModulo t (V.valuation · = 1)) {P Q : MvPolynomial (Fin j) k} (s : P.support ⊆ Q.support) :
    V.valuation (aeval t P) ≤ V.valuation (aeval t Q) := by
  classical
  have u : ∀ (R : MvPolynomial (Fin j) k), ∀ m ∈ R.support, V.valuation (algebraMap k Ω (R.coeff m) * ∏ i, t i ^ m i) = V.valuation (∏ i, t i ^ m i) := fun R m o => by
    have a := (V.valuation_le_one_iff _).2 (hk (R.coeff m)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using o))] at a
    rw [map_mul, le_antisymm ((V.valuation_le_one_iff _).2 (hk _)) a, one_mul]
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine V.valuation.map_sum_le fun n o => ?_
  obtain ⟨m, a, b⟩ := Q.support.exists_max_image (fun m => V.valuation (∏ i, t i ^ m i)) ⟨n, s o⟩
  rw [V.valuation.map_sum_eq_of_lt a fun d w => ?_, u P n o, u Q m a]
  · exact b n (s o)
  obtain ⟨w1, w2⟩ := Finset.mem_sdiff.1 w
  rw [u Q d w1, u Q m a]
  refine (b d w1).lt_of_ne fun v => w2 (Finset.mem_singleton.2 (Finsupp.ext fun i => ?_))
  have := h.2 (fun i => (d i : ℤ) - m i) (by
    simp only [zpow_sub₀ (h.1 _), zpow_natCast, Finset.prod_div_distrib, map_div₀]
    rw [v, div_self ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h.1 i)))])
  exact_mod_cast sub_eq_zero.1 (congrFun this i)
theorem sd_ind {V : ValuationSubring Ω} (hk : ∀ a, algebraMap k Ω a ∈ V) {j : ℕ} {t : Fin j → Ω} (h : IsMulIndependentModulo t (V.valuation · = 1)) : AlgebraicIndependent k t := by
  refine algebraicIndependent_iff.2 fun P e => by_contra fun o => ?_
  obtain ⟨m, a⟩ := support_nonempty.2 o
  have := sd_le hk h (P := monomial m 1) (support_monomial_subset.trans (Finset.singleton_subset_iff.2 a))
  rw [e, map_zero, le_zero_iff, map_eq_zero, aeval_monomial, map_one, one_mul] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (h.1 i)) this
variable [CharZero Ω] [IsAlgClosed Ω] (xt : ValuationPreservingExtension) {ι : Type} {t : ι → Ω} (hb : IsTranscendenceBasis k t) {V : ValuationSubring Ω}
include xt hb
theorem sd_ext (hV : ∀ P Q P' Q' : MvPolynomial ι k, P.support = P'.support → Q.support = Q'.support → (aeval t P / aeval t Q ∈ V ↔ aeval t P' / aeval t Q' ∈ V)) (g : k ≃+* k) :
    ∃ τ : Ω ≃+* Ω, PreservesValuationSubring₂ V τ ∧ (∀ i, τ (t i) = t i) ∧ ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (g c) := by
  obtain ⟨γ, g1, g2⟩ := AbsoluteGenusZero.ex_core g t t (.refl ι) hb hb
  have e : ∀ P : MvPolynomial ι k, γ (aeval t P) = aeval t (map g.toRingHom P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [g2]
    | add P Q u w => simp only [map_add, u, w]
    | mul_X P i u => simp only [map_mul, u, aeval_X, map_X, g1, Equiv.refl_apply]
  have : Algebra.IsAlgebraic (adjoin k (Set.range t)).toSubfield Ω := hb.isAlgebraic_field
  obtain ⟨τ, u, w⟩ := xt Ω (adjoin k (Set.range t)).toSubfield V γ (fun x => ⟨fun m => by
      obtain ⟨r, s, o⟩ := (mem_adjoin_range_iff k t _).1 m
      obtain ⟨r, rfl⟩ := map_surjective g.toRingHom g.surjective r
      obtain ⟨s, rfl⟩ := map_surjective g.toRingHom g.surjective s
      exact (mem_adjoin_range_iff k t _).2 ⟨r, s, γ.injective (by rw [o, map_div₀, e, e])⟩, fun m => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff k t _).1 m
      exact (mem_adjoin_range_iff k t _).2 ⟨_, _, by rw [map_div₀, e, e]⟩⟩) fun x m => by
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff k t _).1 m
    rw [map_div₀, e, e]
    exact hV _ _ _ _ (support_map_of_injective _ g.injective) (support_map_of_injective _ g.injective)
  exact ⟨τ, u, fun i => (w _ (subset_adjoin k _ ⟨i, rfl⟩)).trans (g1 i), fun c => (w _ (IntermediateField.algebraMap_mem _ c)).trans (g2 c)⟩
theorem sd_cpt (hV : ∀ P Q P' Q' : MvPolynomial ι (algebraicClosure k Ω), P.support = P'.support → Q.support = Q'.support → (aeval t P / aeval t Q ∈ V ↔ aeval t P' / aeval t Q' ∈ V)) (T : Finset Ω) :
    ∃ S : Finset Ω, (∀ x ∈ S, IsAlgebraic k x) ∧ ∀ σ : Ω ≃ₐ[k] Ω, (∀ x ∈ S, σ x = x) → ∃ τ : Ω ≃+* Ω, PreservesValuationSubring₂ V τ ∧ (∀ x ∈ T, τ x = x) ∧ ∀ x, IsAlgebraic k x → τ x = σ x := by
  classical
  let E := adjoin k (Set.range t)
  have : Algebra.IsAlgebraic E Ω := hb.isAlgebraic_field
  have : IsAlgClosure E Ω := ⟨‹_›, ‹_›⟩
  have : CharZero E := RingHom.charZero (algebraMap E Ω)
  have : IsGalois E Ω := {}
  obtain ⟨S, hS⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (((SenTheoryCharts.ap_closed (F := E) fun x y : Ω => y ∈ V ↔ x ∈ V).inter (SenTheoryCharts.ap_open {u : Ω ≃ₐ[E] Ω | PreservesValuationSubring₂ V u ∧ ∀ x, IsAlgebraic k x → u x = x} T.finite_toSet).isClosed_compl).isCompact)
    (fun c : algebraicClosure k Ω => {s : Ω ≃ₐ[E] Ω | ∀ x : Ω, x = c.1 → s x = x}) (fun c => SenTheoryCharts.ap_closed fun x y => x = c.1 → y = x)
    (Set.eq_empty_iff_forall_notMem.2 fun s ⟨⟨a, b⟩, c⟩ => b ⟨s, ⟨a, fun x o => Set.mem_iInter.1 c ⟨x, mem_algebraicClosure_iff.2 o⟩ x rfl⟩, fun _ _ => rfl⟩)
  refine ⟨S.image (↑), fun x m => ?_, fun σ h => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 m
    exact mem_algebraicClosure_iff.1 c.2
  obtain ⟨τ, t1, t2, t3⟩ := sd_ext xt ((Algebra.IsAlgebraic.isTranscendenceBasis_iff k (algebraicClosure k Ω)).1 hb) hV σ.algebraicClosure.toRingEquiv
  have t4 : ∀ x, IsAlgebraic k x → τ x = σ x := fun x o => t3 ⟨x, mem_algebraicClosure_iff.2 o⟩
  obtain ⟨s, hs⟩ := sd_up (F := E) rfl τ (fun a => (t4 _ (isAlgebraic_algebraMap a)).trans (σ.commutes a)) (by rintro _ ⟨i, rfl⟩; exact t2 i)
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := of_not_not fun n => Set.eq_empty_iff_forall_notMem.1 hS s ⟨⟨fun x => (hs x).symm ▸ t1 x, n⟩, Set.mem_iInter₂.2 fun c m x e => by
    rw [hs, e, t4 _ (mem_algebraicClosure_iff.1 c.2), h _ (Finset.mem_image_of_mem _ m)]⟩
  refine ⟨τ.trans u.symm.toRingEquiv, fun x => (u1 _).symm.trans ((iff_of_eq (congrArg (· ∈ V) (u.apply_symm_apply _))).trans (t1 x)), fun x m => u.symm_apply_eq.2 ((hs x).symm.trans (u3 x m)),
    fun x o => u.symm_apply_eq.2 ((t4 x o).trans (u2 _ (o.algHom σ.toAlgHom)).symm)⟩
end
theorem sd_of (_ : ValuationIndependenceStatement) (_ : ResidueFieldValueGroupDimension) (xt : ValuationPreservingExtension) : DecompositionGroupOpenImage := fun X U V j t ⟨v1, v2, v3⟩ => by
  classical
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have al : ∀ (U : Finset X.Ω) a, X.IsAlgebraicOverAdjoin U (algebraMap X.L X.Ω a) := fun U a => isAlgebraic_algebraMap (⟨_, IntermediateField.algebraMap_mem _ a⟩ : adjoin X.L (U : Set X.Ω))
  have k : X.HasOpenImageInClosureGroup U (V.decompositionSubgroup X.F) := by
    obtain ⟨T, hT⟩ := X.fg
    rw [← adjoin_adjoin_left] at v3
    have hk : ∀ a : algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω, algebraMap _ X.Ω a ∈ V := fun a => v1 _ (mem_algebraicClosure_iff.1 a.2)
    obtain ⟨S, s1, s2⟩ := sd_cpt xt ((sd_ind (fun a => v1 _ (isAlgebraic_algebraMap a)) v2).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 v3)) (V := V) (fun P Q P' Q' a b => by
      rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀, le_antisymm (sd_le hk v2 a.subset) (sd_le hk v2 a.superset), le_antisymm (sd_le hk v2 b.subset) (sd_le hk v2 b.superset)]) T
    refine ⟨S, s1, fun σ a b => ?_⟩
    obtain ⟨σ', e⟩ := sd_up rfl σ.toRingEquiv σ.commutes a
    obtain ⟨τ, t1, t2, t3⟩ := s2 σ' fun x m => (e x).trans (b x m)
    obtain ⟨g, f⟩ := sd_up hT τ (fun c => (t3 _ (al U c)).trans ((e _).trans (σ.commutes c))) t2
    refine ⟨g, ?_, fun x o => (f x).trans ((t3 x o).trans (e x))⟩
    rw [← inv_mem_iff, MulAction.mem_stabilizer_iff, SetLike.ext_iff]
    exact fun x => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.trans ((iff_of_eq (congrArg (· ∈ V) (f x))).trans (t1 x))
  refine ⟨k, ?_⟩
  obtain ⟨S, -, s2⟩ := k
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis (adjoin X.L ((∅ : Finset X.Ω) : Set X.Ω)) X.Ω
  obtain ⟨S', r1, r2⟩ := sd_cpt xt hb (V := ⊤) (fun _ _ _ _ _ _ => iff_of_true (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)) (U ∪ S)
  refine ⟨S', r1, fun σ a c => ?_⟩
  obtain ⟨σ', e⟩ := sd_up rfl σ.toRingEquiv σ.commutes a
  obtain ⟨τ, -, t2, t3⟩ := r2 σ' fun x m => (e x).trans (c x m)
  obtain ⟨g, g1, g2⟩ := s2 (.ofRingEquiv (f := τ) fun c => (t3 _ (al ∅ c)).trans ((e _).trans (σ.commutes c))) (fun x m => t2 x (Finset.mem_union_left _ m)) fun x m => t2 x (Finset.mem_union_right _ m)
  exact ⟨g, g1, fun x o => (g2 x (o.tower_top_of_subalgebra_le (A := (adjoin X.L ((∅ : Finset X.Ω) : Set X.Ω)).toSubalgebra) (B := (adjoin X.L (U : Set X.Ω)).toSubalgebra)
    (adjoin.mono _ _ _ (by simp)))).trans ((t3 x o).trans (e x))⟩
end ProPGrothendieck.Birational₂
