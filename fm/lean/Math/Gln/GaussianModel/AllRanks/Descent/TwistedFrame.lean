import Gln.GaussianModel.AllRanks.Descent.GenericLine
import Gln.GaussianModel.AllRanks.Descent.TwistedLine

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Far Descent

namespace Descent
variable {k₀ k k' : Lin} [Tensor k₀] [Tensor k] [Tensor k'] {j : SitedFieldEmbedding k₀ k} {j' : SitedFieldEmbedding k₀ k'}

theorem sameCounts_of_rank [IsRich k₀] {B Λ : Type} {T : B → Λ → k.Sub Unit} {T'} (h : ∀ f : Formula k₀ B Λ Unit, f.rank j' T' = f.rank j T) : SameCounts j T j' T' := fun t => by
  obtain _ | _ := isEmpty_or_nonempty t.Slots
  · have : rk t.coeff ≤ 0 := by simpa using rk_mono (le_top (a := t.coeff))
    linarith [t.value_nonneg j T, t.value_nonneg j' T', t.value_le_rk j T, t.value_le_rk j' T']
  obtain ⟨S, c, o⟩ := Site.exists_large (eventually_on t.coeff)
  obtain ⟨Φ, p, -, off⟩ := (rich_top (Ω := k₀)).ample.exists_packing t.Slots c
  obtain ⟨R, r, on⟩ := Site.exists_large (eventually_on Φ)
  let f : Formula k₀ B Λ Unit := ⟨t.toLayout, Φ ⊓ t.coeff.comap .fst⟩
  have key {k : Lin} [Tensor k] (j : SitedFieldEmbedding k₀ k) (T) : f.rank j T = t.value j T * rk (packBase Φ) := by
    obtain ⟨g, a, b, placed⟩ := ((f.eventually_rank j T).and ((t.eventually_value j T).and (eventually_placed r t.frame (t.kernels T)))).exists
    rw [← a, ← b, ← j.rk_eq, Hom.map_packBase, ← (p.hom j.toHom).packs.rk_pack (X := t.input T g ⊓ j t.coeff)
      ((On.indep_compl (Class.packBase _ (j.on on)) (Class.directSumSub_mem _ placed.off)).symm.inf_left (On.indep_compl (j.on o) (Class.packBase _ (j.on off))))]
    congr 1; ext; simp [f, Formula.eval, Lin.Sub.mem_relImage, Lin.Sub.Rel, mem_pack, spread, and_assoc, and_comm (a := _ ∈ j Φ)]
  simpa [key, p.rk_base] using h f

variable [Complete k] [IsRich k] [Complete k'] [IsRich k'] {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasureSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [T2Space V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] [NoncompactSpace V] {C : Maass.Curve k (Shift V) V}

theorem IsModel.exists_rational {T} (h : IsModel C T) (f : C.IsFull) (r : (invariants j T).Rich) (o : ∀ w > 0, ∃ U ∈ C.frames, U.width = w ∧ U.Over (invariants j T) 0) (w) :
    ∃ K : Divisor (Shift V) V → k.Sub Unit, (∀ E, invariants j T (K E)) ∧ ∀ {D : Maass.Curve k' (Shift V) V} {T'}, IsModel D T' → ∀ (same : SameCounts j T j' T')
      (s : Finset _), ∀ ε > 0, ∃ Θ, IsPacking Θ ∧ ∀ E ∈ s, dist (turn Θ (T' w E)) (same.emb (K E)) ≤ ε := by
  have := r.isRich_lin
  let N : C.Ground := ⟨_, 0, r, fun w => let ⟨U, m, e, o⟩ := o (max w 1) (by simp); ⟨U, m, by simp [e], o⟩⟩
  have div E : N.Div E := fun y _ => by simpa [N] using N.rational_base.smul (shift y)
  obtain ⟨U, m, e, u, -⟩ := N.exists_frame_unit f w.2 (inv_pos.2 w.2) (inv_mul_cancel₀ w.2.ne').le Set.countable_empty
  refine ⟨U.K, fun E => Curve.Ground.const_K m (div E), fun {D T'} h' same s ε p => ?_⟩
  obtain ⟨C₀, -, -, mem⟩ := C.exists_descent (invariants j T) (.id _) Function.injective_id N.frames (fun w => (N.wide w).imp fun _ h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩)
    (fun _ m _ => Curve.Ground.sub_mem m (div _)) (fun _ => Curve.Ground.translate_mem) (fun _ => Curve.Ground.move_mem)
    (fun _ m _ _ => Curve.Ground.const_K m (div _)) fun _ m _ m' d ψ => ⟨_, Curve.Ground.const_D m m' d ψ, Curve.obeys_D m.1 m'.1 d ψ⟩
  obtain ⟨U₀, z⟩ := U.exists_descent (.id _) Function.injective_id (N := invariants j T) fun _ _ => Curve.Ground.const_K m (div _)
  simp only [Frame.restrict_id, exists_eq_right] at mem z
  subst z
  have full := Rescales.mem_full (C₀ := C₀) (fun M _ w => (h.rescales_one h' same.over M w).trans (by
    rw [Maass.Line.count_map _ fun U m => ((mem U).1 m).1]; simp [← Function.id_def])) ((mem U₀).2 m)
  obtain ⟨U', m', e', top, K⟩ := h' w
  have near := (D.full.isCopy ⟨_, m', .refl _⟩ full (e.trans e'.symm)).nearIso (Subtype.val : s → _) p
  rw [top, show (U₀.map same.emb.toSitedFieldEmbedding).K 0 = ⊤ from rk_eq_card.1 (by
    rw [Frame.rk_K]; simp [show U₀.width = w from e, show U₀.unit = _ from u, w.2.le, w.2.ne'])] at near
  exact (SteinbergRankThree.Turning.exists_turn rich_top near).imp fun _ h => ⟨h.2.1, fun E i => K ▸ h.2.2 ⟨E, i⟩⟩

end Descent

variable {τ : Scale} {L Ω Ω' : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] [Tensor Ω] [Complete Ω] [IsRich Ω]
  [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {D : Maass.Curve Ω (FarGroup n) (Fin n → 𝔸)}
  {C : Maass.Curve Ω' (FarGroup n) P} {e : D.Ext C} {v : C.Var} {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n}

theorem IsGeneric.exists_twisted_functions (h : IsGeneric W j T) (a : IsOver e v) {q : (Fin n → 𝔸) → Fin n → 𝔸} (proper : Tendsto q (cocompact _) (cocompact _))
    (votes : ∀ (f : TwistFormula L n) u S R, IsUniformDisjointLabel u S R → On S f.rel →
    ∃ A, v.field A ∧ Tendsto (fun ξ => dist (v.val (e.pt (q ξ)) A) (e.emb (f.formulaMixtureVote u S j (T.kernelsAtFrequency ξ)))) (cocompact _) (𝓝 0)) (w : Pos) :
    ∃ K : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋) → Ω'.Sub Unit, (∀ E, v.field (K E)) ∧ ∀ s : Finset _, ∀ δ > 0, ∀ᶠ ξ in cocompact _,
      ∃ Θ, IsPacking Θ ∧ ∀ E ∈ s, dist (v.val (e.pt (q ξ)) (K E)) (e.emb (turn Θ (T.kernelsAtFrequency ξ w E))) ≤ δ := by
  have rich := (Integers.rich (L := L) le_rfl).isRich_lin
  have : (cocompact (Fin n → 𝔸)).IsCountablyGenerated :=
    let K := CompactExhaustion.choice (Fin n → 𝔸)
    HasCountableBasis.isCountablyGenerated (p := fun _ : ℕ => True) (s := fun n => (K n)ᶜ) ⟨hasBasis_cocompact.to_hasBasis
      (fun _ c => by simpa using K.exists_superset_of_isCompact c) fun n _ => ⟨_, K.isCompact n, le_rfl⟩, Set.to_countable _⟩
  let 𝒰 := hyperfilter ℕ
  let Ξ := {ξ : ℕ → Fin n → 𝔸 // Tendsto ξ 𝒰 (cocompact _)}
  let J : SitedFieldEmbedding (Const L) (FieldUltrapower 𝒰 Ω) := .ulim 𝒰 fun _ => j
  let M (ξ : Ξ) w E := ulim 𝒰 fun i => T.kernelsAtFrequency (ξ.1 i) w E
  choose val hval using fun (A : {A : Ω'.Sub Unit // v.field A}) ξ => e.emb.range_apply.1 (a.const_eq ▸ v.const_val (a.rational (q ξ)) A.2)
  let lim (ξ : Ξ) A := ulim 𝒰 fun i => val A (ξ.1 i)
  have iso ξ : Isometry (lim ξ) := .of_dist_eq fun A B => tendsto_nhds_unique (tendsto_dist_ultralimit 𝒰 ..) (((v.tendsto_dist_val A.2 B.2).comp
    ((tendsto_far_of_injective e.pt e.injective).comp ((proper.comp ξ.2).mono_right (PointTopology.far_eq_cocompact (G := FarGroup n) (Fin n → 𝔸)).ge))).congr fun i => by simp [← hval])
  have vote (f : TwistFormula L n) {u S R} (b : IsUniformDisjointLabel u S R) (r : On S f.rel) : ∃ A, ∀ ξ, f.formulaMixtureVote u S J (M ξ) = lim ξ A :=
    let ⟨A, m, t⟩ := votes f u S R b r
    ⟨⟨A, m⟩, fun ξ => (Formula.vote_ulim_mixture b r 𝒰 _ _).symm.trans (ultralimit_eq_iff.2 ((t.comp ξ.2).congr fun i => by simp [← hval ⟨A, m⟩, dist_comm]))⟩
  obtain ⟨ξ₀⟩ : Nonempty Ξ := (cocompact _).exists_seq_tendsto.elim fun ξ t => ⟨ξ, t.mono_left Nat.hyperfilter_le_atTop⟩
  have same ξ : SameCounts J (M ξ₀) J (M ξ) := sameCounts_of_rank fun f => by
    obtain ⟨S, c, r⟩ := Site.exists_large (eventually_on f.rel)
    obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel rich.out.packings c
    obtain ⟨A, z⟩ := vote f b r
    have this ξ : rk (lim ξ A) = rk A.1 := tendsto_nhds_unique (tendsto_rk_ultralimit 𝒰 _) (tendsto_const_nhds.congr fun i => by
      rw [← e.emb.rk_eq, hval, (v.val _).rk_eq A.2])
    simp only [← Formula.rk_formulaMixtureVote b r, z, this]
  have key {X} (x : invariants J (M ξ₀) X) : ∃ A, ∀ ξ, (same ξ).emb X = lim ξ A := by
    have near ε (p : 0 < ε) : ∃ A, ∀ ξ, dist ((same ξ).emb X) (lim ξ A) < ε := by
      obtain ⟨f, near⟩ := x ε p
      obtain ⟨S, c, r, o⟩ := Site.exists_large ((eventually_on f.rel).and (eventually_on X))
      obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel rich.out.packings c
      refine (vote f b r).imp fun A z ξ => ?_
      rw [← z, ← Formula.vote_emb_mixture b r (same ξ), (same ξ).emb.dist_eq x (Formula.vote_invariants_mixture b r _ _)]
      exact (Formula.vote_dist_mixture_le_gap b r _ _ o).trans_lt near
    have : CompleteSpace {A : Ω'.Sub Unit // v.field A} := (v.field.closed Unit).completeSpace_coe
    obtain ⟨A, z⟩ := (iso ξ₀).isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_range_iff.2 fun ε p => (near ε p).imp fun _ h => h ξ₀)
    refine ⟨A, fun ξ => eq_of_forall_dist_le fun ε p => ?_⟩
    obtain ⟨B, d⟩ := near _ (half_pos p)
    have := d ξ₀
    rw [← z, (iso ξ₀).dist_eq, ← (iso ξ).dist_eq] at this
    linarith [d ξ, dist_triangle_right ((same ξ).emb X) (lim ξ A) (lim ξ B)]
  obtain ⟨K, inv, turns⟩ := (h.isModel_twisted ξ₀.2).exists_rational (j' := J) (Curve.isFull_twisted _ _) (invariants_rich_of_hasCopies J _)
    (fun _ => h.exists_twisted_frame ξ₀.2 fun f u S R b r => Formula.vote_ulim_mixture b r 𝒰 (fun _ => j) _ ▸ Formula.vote_invariants_mixture b r _ _) w
  choose A hA using fun E => key (inv E)
  refine ⟨(A ·), fun E => (A E).2, fun s δ p => by_contra fun no => ?_⟩
  obtain ⟨ξ, t, no⟩ := exists_seq_forall_of_frequently (not_eventually.1 no)
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Θ, pack, near⟩ := turns (h.isModel_twisted t) (same ⟨ξ, t⟩) s (δ / 3) (by positivity)
  obtain ⟨R, _, rfl⟩ := exists_ultralimit_eq Θ
  obtain ⟨i, ⟨Θ, -, pack, d⟩, near⟩ := ((SteinbergRankThree.Turning.eventually_packing rich_top (fun _ => trivial) pack (half_pos p)).and (s.eventually_all.2 fun E m =>
    (tendsto_dist_ultralimit 𝒰 (fun i => turn (R i) (T.kernelsAtFrequency (ξ i) w E)) fun i => val (A E) (ξ i)).eventually_le_const (u := δ / 2) (by
      have := near E m
      rw [hA E ⟨ξ, t⟩, ← ultralimit_turn] at this
      exact this.trans_lt (by linarith)))).exists
  refine no i ⟨Θ, pack, fun E m => ?_⟩
  have eq (Θ) (X : Ω.Sub Unit) : turn Θ X = Θ.relImage X := by ext; simp [mem_turn, Lin.Sub.mem_relImage, Lin.Sub.Rel, Unique.forall_iff]
  rw [← hval, Emb.dist_eq, ← add_halves δ]
  refine (dist_triangle_left ..).trans (add_le_add (near E m) ?_)
  rw [dist_comm, eq, eq]
  exact (GaussianFoundations.dist_relImage ..).trans (by simpa)

end Grand
