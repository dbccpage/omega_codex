import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.Discreteness

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem kf_mem {X : ClosedCurveField p} (Γ : Subgroup X.Au) (a : Qb p) : a ∈ Cu.Kf Γ ↔ ∀ s ∈ Γ, X.res s a = a := by
  refine ⟨fun h s hs => ?_, fun h => Subfield.subset_closure h⟩
  exact (Subfield.closure_le (t := RingHom.eqLocusField (X.res s : Qb p →+* Qb p) (RingHom.id _))).2 (fun b (hb : ∀ s ∈ Γ, X.res s b = b) => hb s hs) h

theorem exists_isDiscretelyValuedFullResidue {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} (hS : S.Finite) {r : Qb p} (hr : r ^ 2 = p)
    (h : ∀ s ∈ X.PointwiseFixingSubgroup S, X.res s r = r ∧ X.res s (X.ζ 1) = X.ζ 1) : ∃ ϖ, IsDiscretelyValuedFullResidue (Cu.Kf (X.PointwiseFixingSubgroup S ⊓ (padicInertiaSubgroup p).comap X.res)) ϖ := by
  obtain ⟨V, hV⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V hV.1).2.2.2 S hS
  obtain ⟨π, a1, a2, a3, a4⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.existsUniformizerFixedField_holds p (((X.PointwiseFixingSubgroup S).map X.res).subgroupOf (padicInertiaSubgroup p))
    ((Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := (X.PointwiseFixingSubgroup S).map X.res) (fun σ hσ => (hU σ hσ).imp fun s a => ⟨a.1, a.2.2⟩) U.isOpen).preimage continuous_subtype_val)
  have m : ∀ a, a ∈ Cu.Kf (X.PointwiseFixingSubgroup S ⊓ (padicInertiaSubgroup p).comap X.res) ↔ a ∈ AbsoluteGrothendieck.InertiaProjectiveLifting.InertiaFixedElements₂ p (((X.PointwiseFixingSubgroup S).map X.res).subgroupOf (padicInertiaSubgroup p)) := fun a => by
    rw [kf_mem]
    refine ⟨fun h => ?_, fun h s hs => h ⟨_, hs.2⟩ ⟨s, hs.1, rfl⟩⟩
    rintro ⟨_, hσ⟩ ⟨s, hs, rfl⟩
    exact h s ⟨hs, hσ⟩
  have d : ∀ a ∈ Cu.Kf (X.PointwiseFixingSubgroup S ⊓ (padicInertiaSubgroup p).comap X.res), ‖a‖ < 1 → ‖a‖ ≤ ‖π‖ := fun a ha l => by
    rcases eq_or_ne a 0 with rfl | n
    · simp
    obtain ⟨k, hk⟩ := a4 a ((m a).1 ha) n
    rw [hk] at l ⊢
    have := (zpow_lt_one_iff_right_of_lt_one₀ a2 a3).1 l
    simpa using zpow_le_zpow_right_of_le_one₀ a2 a3.le (show 1 ≤ k from this)
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have r2 : ‖r‖ ^ 2 = (p : ℝ)⁻¹ := by rw [← norm_pow, hr, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
  have r1 : ‖r‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (r2 ▸ inv_lt_one_of_one_lt₀ p1)
  have r0 : 0 < ‖r‖ := norm_pos_iff.2 fun e => (Fact.out : p.Prime).ne_zero (by simpa [e] using hr.symm)
  refine ⟨π, (m π).2 a1, lt_of_lt_of_le (by rw [← r2]; nlinarith) (d r ((kf_mem _ r).2 fun s hs => (h s hs.1).1) r1), a3, d, fun a ha => ?_, fun a ha => ?_⟩
  · rcases ha.lt_or_eq with l | l
    · exact ⟨0, zero_mem _, by simpa⟩
    · obtain ⟨b, hb, e⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.exists_primeToPRootOfUnity_norm_sub_lt_one p a l
      exact ⟨b, (kf_mem _ b).2 fun s hs => padicInertiaSubgroup_fix_K0 ⟨_, hs.2⟩ b (IntermediateField.subset_adjoin _ _ hb), e⟩
  · obtain ⟨i, -, rfl⟩ := (X.ep 1).1.eq_pow_of_pow_eq_one (ξ := a) (by rwa [pow_one])
    exact (kf_mem _ _).2 fun s hs => by rw [map_pow, (h s hs.1).2]

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem kf_open (O : OpenSubgroup Q) {n : ℕ} {x : Fin n → Q} (h1 : ∀ a : Fin n → ℤ_[p], ∃ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l u = ∑ i, zC p (a i) * l (x i))
    (h2 : ∀ u ∈ O, ∃ a : Fin n → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l u = ∑ i, zC p (a i) * l (x i)) :
    ∃ N : OpenSubgroup Q, ∀ u ∈ N, u ∈ O ∧ ∃ v ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l → l u = p * l v := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  let e : O.toSubgroup →* Multiplicative ({l // NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l} → ℂ_[p]) := MonoidHom.mk' (fun u => .ofAdd fun l => l.1 u) fun a b =>
    congrArg Multiplicative.ofAdd (funext fun l => by simpa using (l.2.2.2.2 _ a.2 _ b.2).2)
  have ce : Continuous e := continuous_ofAdd.comp (continuous_pi fun l => l.2.2.1.domRestrict)
  let N := (e ^ p).range.comap e
  have m : ∀ u, u ∈ N ↔ ∃ v ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l → l u.1 = p * l v := fun u => by
    refine ⟨fun ⟨v, hv⟩ => ⟨v, v.2, fun l hl => ?_⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, Multiplicative.toAdd.injective (funext fun l => ?_)⟩⟩
    · simpa [e] using (congrFun (congrArg Multiplicative.toAdd hv) ⟨l, hl⟩).symm
    · simpa [e] using (h l.1 l.2).symm
  have cl : IsClosed (N : Set O.toSubgroup) := (isCompact_range (ce.pow p)).isClosed.preimage ce
  choose w w1 w2 using h1
  have : Finite (O.toSubgroup ⧸ N) := Finite.of_surjective (fun a : Fin n → Fin p => ((⟨w fun i => (a i : ℕ), w1 _⟩ : O.toSubgroup) : O.toSubgroup ⧸ N)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha⟩ := h2 u u.2
    choose k k1 k2 using fun i => PadicInt.exists_mem_range (a i)
    simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at k2
    choose b hb using k2
    refine ⟨fun i => ⟨k i, k1 i⟩, QuotientGroup.eq.2 ((m _).2 ⟨w b, w1 b, fun l hl => ?_⟩)⟩
    refine (hl.2.2.2 _ (inv_mem (w1 _)) _ u.2).2.trans ?_
    rw [(dp_inv hl (w1 _)).2, w2 _ l hl, w2 _ l hl, ha l hl]
    simp only [Pi.one_apply, one_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (zC p) (hb i)
    rw [map_sub, map_mul, map_natCast (zC p) p] at this
    linear_combination this * l (x i)
  have := N.finiteIndex_of_finite_quotient
  refine ⟨⟨N.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ (N.isOpen_of_isClosed_of_finiteIndex cl)⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.2, (m u).1 hu⟩
end

theorem kf_of (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) : ExistsFixingSubPadicGaloisSubgroup := by
  obtain ⟨-, -, ga, -, zg⟩ := hR
  intro p _ X hp Q _ _ _ _ _ _ A O tg S hS m V fS
  obtain ⟨n, x, -, h1, h2⟩ := (zg p X hp Q A O tg).1
  obtain ⟨N, hN⟩ := kf_open O.toOpenSubgroup h1 h2
  have G := (ga p X hp Q A tg).2.2.1
  obtain ⟨T₁, f₁, g₁⟩ := nr_and₂ (G N).1 (nearOne_forall_mem_finite Set.finite_univ fun i => (G O.toOpenSubgroup).2.2 (V i))
  let J := co_sub A.mp O.toSubgroup
  have rc := co_rc0 A.mp O.toOpenSubgroup
  obtain ⟨T₂, f₂, g₂⟩ := rc.2.2.2.2.2.1 1 one_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) two_pos
  let D : Set X.Ω := insert A.t (S ∪ X.c '' (insert r (insert (X.ζ 1) A.B)))
  have fD : D.Finite := (fS.union (((rc.2.1.insert _).insert _).image _)).insert _
  have JD : J ≤ X.PointwiseFixingSubgroup D := fun s hs => mem_pointwiseFixer_iff.2 (by
    rintro y (rfl | hy | ⟨a, -, rfl⟩)
    · exact mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
    · exact hS hy s hs
    · exact mem_Fx_Cs_iff.1 (rc.2.2.1 hs) a)
  let T := X.PointwiseFixingSubgroup (D ∪ (T₁ ∪ T₂))
  have t₁ : T ≤ X.PointwiseFixingSubgroup T₁ := pointwiseFixer_antitone fun y h => .inr (.inl h)
  have ko : ∀ κ : MulAut Q, (∀ u, u⁻¹ * κ u ∈ N) → ∀ u ∈ O.toSubgroup, κ u ∈ O.toSubgroup := fun κ h u hu => by
    simpa using O.toSubgroup.mul_mem hu (hN _ (h u)).1
  have cj : ∀ s ∈ T, ∀ g ∈ J, s * g * s⁻¹ ∈ J := fun s hs g hg => by
    obtain ⟨κ, a, b⟩ := (g₁ s (t₁ hs)).1
    exact ⟨(a.2 g hg.1).1, by rw [(a.2 g hg.1).2.2]; exact ko κ b _ hg.2⟩
  let P : Subgroup X.Au := ⟨⟨⟨{s | ∃ g ∈ J, ∃ u ∈ T, s = g * u}, by
      rintro _ _ ⟨g, hg, u, hu, rfl⟩ ⟨g', hg', u', hu', rfl⟩
      exact ⟨_, mul_mem hg (cj u hu g' hg'), _, mul_mem hu hu', by group⟩⟩, 1, one_mem _, 1, one_mem _, by simp⟩, by
      rintro _ ⟨g, hg, u, hu, rfl⟩
      exact ⟨_, cj _ (inv_mem hu) _ (inv_mem hg), _, inv_mem hu, by group⟩⟩
  have PD : P ≤ X.PointwiseFixingSubgroup D := by
    rintro _ ⟨g, hg, u, hu, rfl⟩
    exact mul_mem (JD hg) (pointwiseFixer_antitone Set.subset_union_left hu)
  have pc : ∀ s ∈ P, ∀ a ∈ insert r (insert (X.ζ 1) A.B), X.res s a = a := fun s hs a ha =>
    c_injective₂ ((c_res_apply s a).trans (mem_pointwiseFixer_iff.1 (PD hs) _ (.inr (.inr ⟨a, ha, rfl⟩))))
  obtain ⟨T', f', e, -⟩ := exists_finite_eq_Fx_union ev_holds₂ hp rc.1 (Set.mem_insert _ _) (f₁.union f₂) (U := P) (fun u hu => ⟨1, one_mem _, u, hu, by simp⟩) PD
  refine ⟨P ⊓ (padicInertiaSubgroup p).comap X.res, inf_le_left.trans (PD.trans (pointwiseFixer_antitone fun y h => .inr (.inl h))),
    ⟨⟨_, fD.union f', by rw [e]⟩, Set.ext fun s => ⟨?_, fun h => ⟨⟨⟨s, h, 1, one_mem _, by simp⟩, ?_⟩, rc.2.2.1 h⟩⟩, ?_,
      fun a ha => (kf_mem _ a).2 fun s hs => pc s hs.1 a (.inr (.inr ha)), fun s hs => ⟨mem_pointwiseFixer_iff.1 (PD hs.1) _ (.inl rfl), ?_⟩⟩, fun i s hs => ?_⟩
  · rintro ⟨⟨⟨g, hg, u, hu, rfl⟩, -⟩, h⟩
    refine J.mul_mem hg (g₂ u ?_).1
    rw [Fx_union_eq_inf]
    exact ⟨pointwiseFixer_antitone (fun y h => .inr (.inr h)) hu, (Subgroup.mul_mem_cancel_left _ (rc.2.2.1 hg)).1 h⟩
  · show X.res s ∈ padicInertiaSubgroup p
    rw [res_eq_one_iff_mem_Fx_Cs.2 (rc.2.2.1 h)]
    exact one_mem _
  · rw [e] at pc ⊢
    exact exists_isDiscretelyValuedFullResidue hp rc.1 (fD.union f') hr fun s hs => ⟨pc s hs _ (.inl rfl), pc s hs _ (.inr (.inl rfl))⟩
  · obtain ⟨⟨g, hg, u, hu, rfl⟩, -⟩ := hs
    obtain ⟨κ, a, b⟩ := (g₁ u (t₁ hu)).1
    have c := a.1
    refine ⟨MulAut.conj (A.π g) * κ, ⟨show Continuous fun y => A.π g * κ y * (A.π g)⁻¹ by fun_prop, fun y hy => ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
    · have e1 : g * u * y * (g * u)⁻¹ = g * (u * y * u⁻¹) * g⁻¹ := by group
      have e2 : (g * u)⁻¹ * y * (g * u) = u⁻¹ * (g⁻¹ * y * g) * u := by group
      have k := mul_mem hg.1 (a.2 y hy).1
      rw [e1, e2, A.mp.mul _ k _ (inv_mem hg.1), A.mp.mul _ hg.1 _ (a.2 y hy).1, co_inv A.mp hg.1, (a.2 y hy).2.2]
      exact ⟨mul_mem k (inv_mem hg.1), (a.2 _ (mul_mem (mul_mem (inv_mem hg.1) hy) hg.1)).2.1, rfl⟩
    · exact mul_mem (mul_mem hg.2 (ko κ b y hy)) (inv_mem hg.2)
    · obtain ⟨w, v, hv, h⟩ := hN _ (b y)
      refine ⟨v, hv, fun l hl => ?_⟩
      show l (A.π g * κ y * (A.π g)⁻¹) = _
      have k := (hl.2.2.2 y hy _ w).2
      rw [mul_inv_cancel_left] at k
      rw [(hl.2.2.2 _ (mul_mem hg.2 (ko κ b y hy)) _ (inv_mem hg.2)).2, (hl.2.2.2 _ hg.2 _ (ko κ b y hy)).2, (dp_inv hl hg.2).2, k, h l hl]
      simp
  · obtain ⟨⟨g, hg, u, hu, rfl⟩, -⟩ := hs
    obtain ⟨g', a, b⟩ := (g₁ u (t₁ hu)).2 i trivial
    exact ⟨g * g', J.mul_mem hg a, by rw [mul_smul, mul_smul, b]⟩
end ProPGrothendieck.HyperbolicCurves
