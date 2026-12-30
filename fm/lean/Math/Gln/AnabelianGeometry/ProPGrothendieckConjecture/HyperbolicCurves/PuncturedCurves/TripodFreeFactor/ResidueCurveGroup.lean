import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TrivialOnInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurveFamilyReduction (Ine)
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
  {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {V : ValuationSubring Ω} {x u : Ω} {n : ℕ} {S B : Finset Ω}
variable (D) in
def mapsResidueCurveGroupOnto {N : IntermediateField K Ω} (E : Set (ValuationSubring N)) (I : Ω →+* Ω') (R : ValuationSubring Ω') (j : ProPGrothendieck.Ge N →* ProPGrothendieck.Ge M) : Prop :=
  (∀ s, SurfaceActionWeightCriterion.PreservesValuationSubring₃ (j s).1 R ∧ ∀ z, (j s).1 (I z) = I (s.1 z)) ∧ (∀ u : ProPGrothendieck.Ge M, SurfaceActionWeightCriterion.PreservesValuationSubring₃ u.1 R → ∃ s, j s = u) ∧ ∀ (Q : Type) [Group Q] (t : ProPGrothendieck.Ge M →* Q), openKernelUnramifiedOutside M D t → openKernelUnramifiedOutside N E (t.comp j)
variable (h : IsGenericPuncture L C F J M D) (G : djG C V x u n S B) {R R' W : ValuationSubring Ω'}
include h G
theorem pl_comap_of_valuation_lt_one (a : ∀ z ∈ V, algebraMap Ω Ω' z ∈ W) (b : W.valuation (J x) < 1) : IsPlaceTrivialOnConstants K (W.comap J) :=
  pl_comap_of_ne_top h G.pl a fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 ((u1_cm W J x).2 b)).elim G.x0 (· (o.ge trivial))
variable [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω]
theorem valuation_div_sub_pow_lt_one (c : ∀ z, algebraMap Ω Ω' z ∈ W ↔ z ∈ V) (m : J x / algebraMap Ω Ω' x ∈ W) :
    W.valuation (J x) < 1 ∧ J u / algebraMap Ω Ω' u ∈ W ∧ W.valuation (J x / algebraMap Ω Ω' x - (J u / algebraMap Ω Ω' u) ^ n) < 1 := by
  have x0 := (_root_.map_ne_zero (algebraMap Ω Ω')).2 G.x0
  have u0 := (_root_.map_ne_zero (algebraMap Ω Ω')).2 G.u0
  have u1 := (_root_.map_ne_zero J).2 G.u0
  have a : W.valuation (J x) < 1 := by
    rw [← div_mul_cancel₀ (J x) x0, map_mul]
    exact (mul_le_of_le_one_left' (valuation_le_one_of_mem_valuationSubring m)).trans_lt ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ c x).2 G.xv)
  obtain ⟨g, mg, hg⟩ := (G.g1 _ (pl_comap_of_valuation_lt_one h G (fun z => (c z).2) a) ((u1_cm W J x).2 a)).1
  have e1 : V.valuation (x / u ^ n) = 1 := by rw [map_div₀, map_pow, ← G.xu, div_self ((Valuation.ne_zero_iff _).2 G.x0)]
  obtain ⟨⟨b, o⟩, q⟩ := exists_valuation_sub_algebraicClosure_lt_one G.d G.pl _ (mem_valuationSubring_of_valuation_le_one e1.le)
  replace q : V.valuation (x / u ^ n - b) < 1 := q
  replace o := mem_algebraicClosure_iff.1 o
  have e2 := (SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ (e := (g : Ω →+* Ω)) hg _).2 q
  rw [map_sub, RingHom.coe_coe, show g _ = _ from geometric_fixes_closure_union_algebraic ⟨g, mg⟩ G.aS (div_mem G.mx (pow_mem G.mu n)), (hs_mem _).1 mg b o, u1_cm, map_sub, h.2.1 b o] at e2
  rw [← SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ c, map_sub] at q
  rw [← SurfaceActionWeightCriterion.valuation_map_eq_one_iff c] at e1
  have e3 := W.valuation.map_sub_lt e2 q
  rw [sub_sub_sub_cancel_right] at e3
  have e4 := (Valuation.map_eq_of_sub_lt _ (e3.trans_eq e1.symm)).trans e1
  have e5 : W.valuation (J u / algebraMap Ω Ω' u) ^ n ≤ 1 := by
    rw [← map_pow, show (J u / algebraMap Ω Ω' u) ^ n = J x / algebraMap Ω Ω' x * algebraMap Ω Ω' (x / u ^ n) / J (x / u ^ n) by
      have := (_root_.map_ne_zero J).2 G.x0
      simp only [map_div₀, map_pow, div_pow]; field_simp, map_div₀, map_mul, e1, e4, mul_one, div_one]
    exact valuation_le_one_of_mem_valuationSubring m
  refine ⟨a, mem_valuationSubring_of_valuation_le_one ((pow_le_one_iff G.n0).1 e5), ?_⟩
  rw [show J x / algebraMap Ω Ω' x - (J u / algebraMap Ω Ω' u) ^ n = (J u / algebraMap Ω Ω' u) ^ n * (J (x / u ^ n) - algebraMap Ω Ω' (x / u ^ n)) / algebraMap Ω Ω' (x / u ^ n) by
    simp only [map_div₀, map_pow, div_pow]; field_simp, map_div₀, map_mul, e1, div_one, map_pow]
  exact (mul_le_of_le_one_left' e5).trans_lt e3
theorem gs_div_and_valuation_lt_one (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x / algebraMap Ω Ω' x) R) : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J u / algebraMap Ω Ω' u) R ∧ R.valuation (J x) < 1 := by
  obtain ⟨a, b, c⟩ := valuation_div_sub_pow_lt_one h G g.1 (mem_valuationSubring_of_valuation_le_one (by simpa only [map_zero, sub_zero] using (g.2 0 V.zero_mem).le))
  refine ⟨⟨g.1, fun z m => (valuation_le_one_of_mem_valuationSubring (sub_mem b ((g.1 z).2 m))).antisymm (not_lt.1 fun o => (g.2 _ (pow_mem m n)).not_lt ?_)⟩, a⟩
  obtain ⟨y, e⟩ := sub_dvd_pow_sub_pow (⟨_, b⟩ : R) ⟨_, (g.1 z).2 m⟩ n
  replace e : _ ^ n - _ ^ n = (_ - _) * y.1 := congrArg Subtype.val e
  rw [← sub_add_sub_cancel _ (_ ^ n), map_pow, e]
  refine R.valuation.map_add_lt c ?_
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le o (valuation_le_one_of_mem_valuationSubring y.2)
theorem fixes_image_of_fixes_quotient (c : ∀ z ∈ V, algebraMap Ω Ω' z ∈ R') (γ : Ω' ≃ₐ[Ω] Ω') (f : γ (J u / algebraMap Ω Ω' u) = J u / algebraMap Ω Ω' u) (k : ∀ z, γ z ∈ R' ↔ z ∈ R)
    (a : R.valuation (J x) < 1) (b : R'.valuation (J x) < 1) : ∀ f ∈ L, γ (J f) = J f := fun z m => by
  rw [map_div₀, γ.commutes, div_left_inj' ((_root_.map_ne_zero _).2 G.u0)] at f
  obtain ⟨σ, s1, s2, s3⟩ := exists_ringEquiv_restrict_fixing_algebraic G.d h.2.1 G.tu γ f
  rw [s3, (G.g1 _ (pl_comap_of_valuation_lt_one h G c b) ((u1_cm _ J x).2 b)).2 σ s1 s2 ((u1_cm _ J _).2 (s3 x ▸ (SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ (e := (γ : Ω' →+* Ω')) k _).2 a)) z m]
variable [CharZero K] [IsAlgClosed Ω'] {I : Ω →+* Ω'} (i : ∀ x, IsAlgebraic K x → I x = algebraMap Ω Ω' x) {t : Ω} (it : I t = J u / algebraMap Ω Ω' u)
section
include i it
theorem exists_conj_of_gs_div (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x / algebraMap Ω Ω' x) R) (g' : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x / algebraMap Ω Ω' x) R') : ∃ q : ProPGrothendieck.Ge M, ∀ z, q.1 z ∈ R' ↔ z ∈ R := by
  obtain ⟨γ, a, b⟩ := (decompositionGroupSection_properties G.d h G.pl i (it ▸ (gs_div_and_valuation_lt_one h G g).1)).2.2.2.2 R' (it ▸ (gs_div_and_valuation_lt_one h G g').1)
  obtain ⟨q, e⟩ := exists_geometric_eq_of_genericPuncture h γ.toRingEquiv γ.commutes (fixes_image_of_fixes_quotient h G (fun z => (g'.1 z).2) γ (it ▸ a) b (gs_div_and_valuation_lt_one h G g).2 (gs_div_and_valuation_lt_one h G g').2)
  exact ⟨q, fun z => e z ▸ b z⟩
omit [CharZero K] [IsAlgClosed Ω'] i in
theorem galois_apply_embedding_eq_self (s : ProPGrothendieck.Ge M) : s.1 (I t) = I t := by rw [it, map_div₀, (fixes_constants_and_image_of_pu h s).1, fixes_map_of_mem_closure_of_pu h s G.aS G.mu]
theorem residue_curve_group_lemma (da : DJa) {E} (tp : IsThreePointSet (K := K) t E) (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x / algebraMap Ω Ω' x) R) : ∃ j, mapsResidueCurveGroupOnto D E I R j := by
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField L).trans G.d) t tp.1
  obtain ⟨g1, g2⟩ := gs_div_and_valuation_lt_one h G g
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_decomposition_group_section G.d h G.pl i (it ▸ g1) K⟮t⟯ (fun s => s.1.commutes (AdjoinSimple.gen K t))
    (fun γ k f => fixes_image_of_fixes_quotient h G (fun z => (g.1 z).2) γ (it ▸ f t (mem_adjoin_simple_self K t)) k g2 g2) fun s => ringHom_eq_on_adjoin (K := K) (S := {t}) (f := (s.1 : Ω' →+* Ω').comp I) (g := I)
      (fun c => show s.1 (I _) = _ by rw [i _ (isAlgebraic_algebraMap c), (fixes_constants_and_image_of_pu h s).1]) fun _ e => e ▸ galois_apply_embedding_eq_self h G it s
  refine ⟨j, j1, j2, fun Q _ φ a => ⟨j3 _ a.1, fun V₀ p o s ie => ?_⟩⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := j4 V₀ p
  obtain ⟨v1, v2⟩ := valuation_mul_one_sub_eq_one_iff.1 ((tp.2 V₀ p).1 o)
  rw [← SurfaceActionWeightCriterion.valuation_map_eq_one_iff w2, it] at v1
  rw [← SurfaceActionWeightCriterion.valuation_map_eq_one_iff w2, map_sub, map_one, it] at v2
  have v3 := valuation_lt_one_of_subring_le w1.le (valuation_div_sub_pow_lt_one h G g.1 (mem_valuationSubring_of_valuation_le_one (by simpa only [map_zero, sub_zero] using (g.2 0 V.zero_mem).le))).2.2
  have v4 : W.valuation (J x / algebraMap Ω Ω' x) = 1 := by rw [Valuation.map_eq_of_sub_lt _ (v3.trans_eq (by rw [map_pow, v1, one_pow])), map_pow, v1, one_pow]
  refine eq_one_of_openKernelUnramifiedOutside_of_fixes_two h G da (.inr ⟨rfl, fun _ => Iff.rfl⟩) g w1 ⟨w3, mem_valuationSubring_of_valuation_le_one v4.le⟩ (fun P W' c l y H => ?_) a (j1 s).1 (w4 s (kp_of_ine (s.1 : Ω →+* Ω) ie))
  have un : ∀ z ≠ 0, P.valuation (algebraMap Ω Ω' z) = 1 := fun z o => valuation_eq_one_of_mem_of_inv_mem ((_root_.map_ne_zero _).2 o) (c z) (map_inv₀ (algebraMap Ω Ω') z ▸ c _)
  rintro (⟨o, -⟩ | o)
  · refine v4.not_lt ((H _ (fun s => by rw [map_div₀, (fixes_constants_and_image_of_pu h s).1, fixes_map_of_mem_closure_of_pu h s G.aS G.mx]) fun _ o => o.2).2 (valuation_lt_one_of_subring_le l ?_))
    have sm := (valuation_div_sub_pow_lt_one h G (SetLike.ext_iff.1 y.1) y.2).1
    obtain ⟨⟨b, ob⟩, q⟩ := exists_valuation_sub_algebraicClosure_lt_one G.d (pl_comap_of_ne_top h G.pl (fun z _ => c z) o) x (l (mem_valuationSubring_of_valuation_le_one sm.le))
    replace ob := mem_algebraicClosure_iff.1 ob
    replace q : P.valuation (J (x - b)) < 1 := (u1_cm _ _ _).1 q
    have := W'.valuation.map_sub_lt sm (valuation_lt_one_of_subring_le l q)
    rw [← map_sub, sub_sub_cancel, h.2.1 b ob, SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ (SetLike.ext_iff.1 y.1)] at this
    rw [eq_zero_of_isAlgebraic_of_valuation_lt_one G.pl ob this, sub_zero] at q
    rwa [map_div₀, un _ G.x0, div_one]
  · refine v2.not_lt ((H _ (fun s => by rw [map_sub, map_one, ← it, galois_apply_embedding_eq_self h G it]) fun _ o => sub_mem (one_mem _) (valuation_div_sub_pow_lt_one h G (SetLike.ext_iff.1 o.1) o.2).2.1).2 (valuation_lt_one_of_subring_le l ?_))
    rw [one_sub_div ((_root_.map_ne_zero _).2 G.u0), map_div₀, un _ G.u0, div_one, Valuation.map_sub_swap]
    exact o u G.mu
end
theorem exists_conj_valuationSubring_pair (da : DJa) (vc : V.comap (algebraMap L Ω) ∈ C) : ∃ R W j, (SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x) R ∧ W ≤ R ∧ W.comap (algebraMap Ω Ω') = V ∧ W.valuation (J x) < 1) ∧ mapsResidueCurveGroupOnto D C J R j ∧ (∀ s, SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 V → SurfaceActionWeightCriterion.PreservesValuationSubring₃ (j s).1 W) ∧
    ∀ R' W' : ValuationSubring Ω', SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x) R' ∧ W' ≤ R' ∧ W'.comap (algebraMap Ω Ω') = V ∧ W'.valuation (J x) < 1 → ∃ q : ProPGrothendieck.Ge M, ∀ z, (q.1 z ∈ R' ↔ z ∈ R) ∧ (q.1 z ∈ W' ↔ z ∈ W) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨R, g⟩ := exists_gs_of_transcendental₂ V (fun m o => valuation_eq_one_of_isAlgebraic₄ G.pl (isAlgebraic_natCast m) (Nat.cast_ne_zero.2 o)) (transcendental_map_of_pu G.d h G.tx)
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_decomposition_group_section G.d h G.pl h.2.1 g L (fun s => geometric_fixes_closure_union_algebraic s G.aS G.mx) (fun _ _ f => f) fun s => (fixes_constants_and_image_of_pu h s).2
  obtain ⟨W, w1, w2, w3, w4⟩ := j4 V G.pl
  refine ⟨R, W, j, ⟨g, w1.le, w3, (SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ w2 x).2 G.xv⟩, ⟨j1, j2, fun Q _ φ a => ⟨j3 _ a.1, fun V₀ p o s ie => ?_⟩⟩, w4, fun R' W' ⟨g', l, c, b⟩ => ?_⟩
  · obtain ⟨W, w1, w2, w3, w4⟩ := j4 V₀ p
    have ns : ¬ V₀.valuation x < 1 := fun q => by
      obtain ⟨g, -, e⟩ := (G.g1 _ p q).1
      exact o ((SetLike.ext fun f : L => (e f).symm.trans (iff_of_eq (congrArg (· ∈ V₀) (g.commutes f))) : V.comap (algebraMap L Ω) = V₀.comap (algebraMap L Ω)) ▸ vc)
    refine eq_one_of_openKernelUnramifiedOutside_of_fixes_two h G da (.inl ⟨rfl, fun _ => Iff.rfl⟩) g w1 ⟨w3, mt (SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ w2 x).1 ns⟩ (fun P W' c l y H => ?_) a (j1 s).1 (w4 s (kp_of_ine (s.1 : Ω →+* Ω) ie))
    rintro (⟨t, m⟩ | t)
    · have p' := pl_comap_of_ne_top h G.pl (fun z _ => c z) t
      obtain ⟨f, f1, f2, f3, f4⟩ := G.g3 _ _ p p' ns (fun q => y.2 (valuation_lt_one_of_subring_le l ((u1_cm _ _ _).1 q))) fun q => o (q ▸ m)
      have := (H (J f) (fun s => fixes_map_of_mem_closure_of_pu h s (fun _ o => o) f1) fun U y => ?_).1 ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ w2 f).2 f3)
      · obtain ⟨⟨b, ob⟩, q⟩ := exists_valuation_sub_algebraicClosure_lt_one G.d p' f (l (mem_valuationSubring_of_valuation_le_one this.le))
        replace ob := mem_algebraicClosure_iff.1 ob
        replace q : P.valuation (J (f - b)) < 1 := (u1_cm _ _ _).1 q
        have := W'.valuation.map_sub_lt this (valuation_lt_one_of_subring_le l q)
        rw [← map_sub, sub_sub_cancel, h.2.1 b ob, SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ (SetLike.ext_iff.1 y.1)] at this
        rw [eq_zero_of_isAlgebraic_of_valuation_lt_one G.pl ob this, sub_zero] at q
        exact f4 ((u1_cm _ _ _).2 q)
      · by_cases t : U.comap J = ⊤
        · exact t.ge (ValuationSubring.mem_top f)
        · exact f2 _ (pl_comap_of_ne_top h G.pl (fun z m => y.1.ge m) t) (mt (u1_cm _ _ _).1 y.2)
    · exact y.2 (by simpa using W'.valuation.map_add_lt (valuation_lt_one_of_subring_le l (t x G.mx)) ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ (SetLike.ext_iff.1 y.1) x).2 G.xv))
  obtain ⟨a1, a2, a3, -, a5⟩ := decompositionGroupSection_properties G.d h G.pl h.2.1 g
  obtain ⟨γ, b1, b2⟩ := a5 R' g'
  obtain ⟨σ, s1, s2, s3⟩ := exists_ringEquiv_restrict_fixing_algebraic G.d h.2.1 G.tx γ b1
  obtain ⟨δ, d1, d2⟩ := a3 σ s1 s2
  have k : ∀ z, γ (δ.symm (J z)) = J z := fun z => by rw [← σ.apply_symm_apply z, ← d2, δ.symm_apply_apply, s3, d2]
  obtain ⟨q, e⟩ := exists_geometric_eq_of_genericPuncture h (δ.symm.trans γ).toRingEquiv (δ.symm.trans γ).commutes fun z _ => k z
  obtain ⟨s, ms, hs⟩ := (G.g1 _ (pl_comap_of_valuation_lt_one h G (fun z m => c.ge m) b) ((u1_cm _ J x).2 b)).1
  have r : ∀ z, (q * j ⟨s, ms⟩).1 z ∈ R' ↔ z ∈ R := fun z => by
    rw [← (j1 ⟨s, ms⟩).1, ← δ.apply_symm_apply ((j _).1 z), d1, ← b2]
    exact iff_of_eq (congrArg (· ∈ R') (e _))
  have r' : ∀ z, (q * j ⟨s, ms⟩).1 (J z) ∈ W' ↔ J z ∈ W := fun z => by
    rw [w2, ← hs]
    exact iff_of_eq (congrArg (· ∈ W') ((congrArg q.1 ((j1 ⟨s, ms⟩).2 z)).trans ((e _).trans (k _))))
  have l' : W'.comap ((q * j ⟨s, ms⟩).1 : Ω' →+* Ω') ≤ R := fun z m => (r z).1 (l m)
  exact ⟨_, fun z => ⟨r z, fun m => (le_of_comap_le_and_exists_comap_eq a1 a2).1 _ l' _ w1.le (fun z => (r' z).1) m, fun m => (le_of_comap_le_and_exists_comap_eq a1 a2).1 _ w1.le _ l' (fun z => (r' z).2) m⟩⟩
end ProPGrothendieck.HyperbolicCurves
