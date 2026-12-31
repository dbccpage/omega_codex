import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField MulAction Filter Topology
open ValuationSubring (pointwise_smul_le_pointwise_smul_iff)

section
variable {q : ℕ} [Fact q.Prime] {G Ω L L' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_openNormalSubgroup_mul {P : Subgroup G} {I : Type} [Finite I] (hP : IsClosed (P : Set G))
    {φ : I → P → Prop} (hφ : ∀ i, IsLocallyConstant (φ i)) :
    ∃ O : OpenNormalSubgroup G, ∀ g : P, g.1 ∈ O → ∀ i y, φ i (g * y) = φ i y := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have : ∀ᶠ g : P in 𝓝 1, ∀ i, ∀ y ∈ Set.univ, φ i (g * y) = φ i y :=
    eventually_all.2 fun i => isCompact_univ.eventually_forall_of_forall_eventually fun y _ => by
      filter_upwards [((hφ i).comp_continuous continuous_mul).eventually_eq (1, y),
        ((hφ i).comp_continuous continuous_snd).eventually_eq ((1 : P), y)] with p h h'
      exact h.trans ((congrArg (φ i) (one_mul y)).trans h'.symm)
  obtain ⟨_, H, ⟨U, hU, rfl⟩, one⟩ := eventually_nhds_iff.1 this
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU one
  exact ⟨O, fun g hg i y => H g (hO hg) i y trivial⟩

theorem DiscTree.nonempty_skeleton [T2Space G] [Field Ω] [Algebra (PadicAlgCl q) Ω] [MulSemiringAction G Ω]
    [Fintype L] (covers : ResidueCovers) (discs : DiscCovers) (annuli : AnnulusCovers)
    (zariski : Connectedness) {π : G →* LocalGalois q} {x : Ω} {α : L' → PadicAlgCl q} (T : DiscTree α)
    (A : IsArithmetic Ω π) (h : IsTameCover q π.ker x) (unr : ∀ a ∉ Set.range α, IsUnramified q π.ker x a)
    (C : L → Subgroup G) (cusp : L → T.Flag) (bij : (Sum.elim (Function.uncurry T.half) cusp).Bijective)
    (hC : ∀ l, ∃ V, IsEnd q (T.coordinate x (cusp l)) V ∧ IsStabilizerNearOne π (C l) V) :
    Nonempty (Skeleton π π.ker C (Fintype.card L - 2)) := by
  classical
  have tame := T.tame_coordinate h
  set flag := Sum.elim (Function.uncurry T.half) cusp
  choose R hR using fun v => exists_isGauss (T.tame_disc h v).transcendental
  choose Vc hVc using hC
  choose Ve hVe using fun e => exists_annulusEnds annuli A (fun i => tame (T.half e i)) (T.half_mul h e)
    (T.norm_ratio e) (T.unramified_edge unr e)
  let V := Sum.elim (Function.uncurry Ve) Vc
  have hV : ∀ b, IsEnd q (T.coordinate x (flag b)) (V b) ∧
      IsStabilizerNearOne π (Sum.elim (fun k => stabilizer G (Ve k.1 false)) C b) (V b) :=
    Sum.forall.2 ⟨fun b => ⟨(hVe b.1).isEnd b.2, (hVe b.1).stabilizer b.2⟩, hVc⟩
  choose t ht le using fun b => (tame _).exists_smul_le (hV b).1 (T.isGauss_coordinate.2 (hR _))
  have ends (b) := (tame _).smul_isEnd (ht b) (hV b).1
  refine ⟨{
    V := T.V, E := T.Edge, nonempty := ⟨T.root⟩, vertex := fun b => T.foot (flag b)
    N := fun v => stabilizer G (R v), M := fun e => stabilizer G (Ve e false), t := fun b => ⟨t b, ht b⟩
    weight := fun v => Nat.card {b // T.foot (flag b) = v} - 2, isClosed := h.isClosed, le_ker := le_rfl
    vertex_le := fun _ => inf_le_right, sum_weight := ?_, component := fun v => ?_, connected := ?_ }⟩
  · have : Fintype.card T.V = Fintype.card T.Edge + 1 :=
      (Fintype.card_congr (Equiv.optionSubtypeNe T.root)).symm.trans Fintype.card_option
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _),
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Finset.sum_const,
      Finset.card_univ, this]
    push_cast
    ring
  · refine isComponent covers A (T.tame_disc h v) (hR v) (fun b => t b.1 • V b.1) _
      (fun ⟨b, e⟩ => (le b).trans_eq (congrArg R e))
      (fun ⟨b, e⟩ => ⟨_, tame _, T.isGauss_coordinate.2 (by rw [e]; exact hR v), ends b⟩)
      (fun b => (hV b.1).2.conjugate (ht b.1))
      (fun b b' g hg e => Subtype.ext (bij.1 (T.eq_of_isEnd (b.2.trans b'.2.symm)
        (e ▸ (tame _).smul_isEnd hg (ends b)) (ends b')))) fun U lt hU => ?_
    refine (T.classify h unr (hR v) lt hU).imp (fun ⟨b, e, k⟩ => ?_)
      fun ⟨b, _, k, free⟩ => eq_one_of_smul_end discs A (T.tame_chart h b v) free k
    obtain ⟨b, rfl⟩ := bij.2 b
    exact ⟨⟨b, e⟩, (tame _).conj_isEnd (ends b) k⟩
  · intro φ locally vertex edge v w y z
    obtain ⟨O, hO⟩ := exists_openNormalSubgroup_mul h.isClosed locally
    have gauss (v) (y : π.ker) := (T.tame_disc h v).smul_isGauss y.2 (hR v)
    let ψ (U : ValuationSubring Ω) := ∃ (v : T.V) (y : π.ker), U ≤ y.1 • R v ∧ φ v y
    have key {U v} {y : π.ker} (k : U ≤ y.1 • R v) : ψ U ↔ φ v y := by
      refine ⟨fun ⟨w, z, k', H⟩ => ?_, fun H => ⟨v, y, k, H⟩⟩
      have e : y.1 • R v = z.1 • R w := (le_total (⟨_, k⟩ : {S // U ≤ S}) ⟨_, k'⟩).elim
        ((gauss v y).eq_of_le (T.tame_disc h v).isAlgebraic (gauss w z).constants)
        fun k => ((gauss w z).eq_of_le (T.tame_disc h w).isAlgebraic (gauss v y).constants k).symm
      obtain rfl := T.eq_of_isGauss (e ▸ gauss v y) (gauss w z)
      simpa using (vertex v z (z⁻¹ * y) (by simp [mul_smul, e])).2 H
    rw [← key le_rfl, ← key le_rfl]
    refine T.connected discs zariski h unr hVe ψ O (fun g hg mem U ⟨v, y, k, H⟩ => ?_)
      (fun {v R' U} hR' k => ?_) (fun e g hg => ?_) (gauss v y) (gauss w z)
    · exact ⟨v, ⟨g, hg⟩ * y, by simpa [mul_smul] using k, by rwa [hO _ mem]⟩
    · obtain ⟨g, hg, rfl⟩ := (T.tame_disc h v).conj_isGauss (hR v) hR'
      exact (key (y := ⟨g, hg⟩) k).trans (key (y := ⟨g, hg⟩) le_rfl).symm
    · have (b : T.Edge × Bool ⊕ L) :
          ψ (g • V b) ↔ φ (T.foot (flag b)) (⟨g, hg⟩ * (⟨t b, ht b⟩ : π.ker)⁻¹) :=
        key (by simpa [mul_smul] using ValuationSubring.pointwise_smul_subset_iff.1 (le b))
      exact (this (.inl (e, false))).trans ((edge e _).trans (this (.inl (e, true))).symm)

end

theorem lineSkeleton_of (covers : ResidueCovers) (discs : DiscCovers) (annuli : AnnulusCovers)
    (zariski : Connectedness) : LineSkeleton := by
  classical
  intro q _ G Ω L _ _ _ _ _ _ _ _ _ _ π x W cont isOpen prime smooth const faithful trans fix fixed place
    ⟨l₀, pole⟩ ⟨l₁, finite⟩ distinct all
  have A : IsArithmetic Ω π := ⟨cont, isOpen, const⟩
  have h : IsTameCover q π.ker x := ⟨isClosed_singleton.preimage cont, prime, smooth, faithful, trans,
    fun z => ⟨fixed z, fun hz g hg => rational_induction hz (by simp [const, π.mem_ker.1 hg])
      (by simp [smul_sub, const, fix, π.mem_ker.1 hg]) (fun f k hf hk => by rw [smul_mul', hf, hk])
      fun f hf => by rw [smul_inv'', hf]⟩⟩
  have same {s a l l'} (hs : IsTameCover q π.ker s) (k : HasValue q s a (W l)) (k' : HasValue q s a (W l')) :
      l = l' := (hs.conj_hasValue k k').elim fun g hg => distinct l l' g hg.1 hg.2
  have inv {s l} (k : s ∉ W l) : HasValue q s⁻¹ 0 (W l) :=
    ⟨place l, by rw [map_zero, sub_zero]; exact (W l).inv_mem_nonunits_iff.2 (.inr k)⟩
  choose α hα using fun l : {l // x ∈ W l} => exists_value h.isAlgebraic (place l) l.2
  have : Nonempty {l // x ∈ W l} := ⟨⟨l₁, finite⟩⟩
  obtain ⟨T⟩ := nonempty_discTree (α := α) fun l l' e =>
    Subtype.ext (same h ⟨place l, hα l⟩ ⟨place l', e ▸ hα l'⟩)
  have unr : ∀ a ∉ Set.range α, IsUnramified q π.ker x a := fun a ha V hV =>
    (all V hV.isPlace).resolve_left <| by
      rintro ⟨l, g, hg, rfl⟩
      have k : HasValue q x a (W l) :=
        ⟨place l, (smul_valuation_lt_one g).1 (by rw [(h.sub a).smul_self hg]; exact hV.lt_one)⟩
      have lt := (W l).valuation.map_sub_lt k.lt_one (hα ⟨l, k.mem⟩)
      rw [sub_sub_sub_cancel_left, ← map_sub] at lt
      exact lt.ne (valuation_const (place l).2 (sub_ne_zero.2 fun e => ha ⟨_, e⟩))
  refine T.nonempty_skeleton covers discs annuli zariski A h unr _
    (fun l => if k : x ∈ W l then .inl (.inr ⟨l, k⟩) else .inr T.root) ?_ fun l => ?_
  · refine Function.bijective_iff_has_inverse.2 ⟨Sum.elim (Sum.map (·, false) Subtype.val)
      fun v => if k : v = T.root then .inr l₀ else .inl (⟨v, k⟩, true), ?_, ?_⟩
    · rintro (⟨e, _ | _⟩ | l)
      · rfl
      · simp [DiscTree.half, e.2]
      · by_cases k : x ∈ W l
        · simp [k]
        · simpa [k] using same h.inv (inv pole) (inv k)
    · rintro ((e | l) | v)
      · rfl
      · simp [l.2]
      · by_cases k : v = T.root <;> simp [k, pole, DiscTree.half]
  · split_ifs with k
    · refine exists_end_of_point discs A (T.tame_coordinate h _) (T.unramified_leaf unr _) ⟨place l, ?_⟩
      simpa [DiscTree.coordinate, chart, valuation_const (place l).2 (T.radius_ne _)] using hα ⟨l, k⟩
    · exact exists_end_of_point discs A (T.tame_coordinate h _) (T.unramified_root unr)
        (inv (mt (chart_mem (place l) (T.radius_ne _)).1 k))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
