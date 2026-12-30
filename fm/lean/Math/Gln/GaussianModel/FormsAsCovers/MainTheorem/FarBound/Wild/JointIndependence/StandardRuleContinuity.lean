import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.EndomorphismRanksSample

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Lift.Worlds

open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout typeOf System keep Alike)
open scoped NNReal

variable {G B S K Λ α : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Fintype K] {μ : ℝ}

set_option maxHeartbeats 600000 in
theorem rule_alike {𝒰 : Ultrafilter α} {J : Type} {P : J → Part A} {π : α → J} (w : K → Λ → ℤ) (eq : ∀ i V, (P i).t V = (μ * lean (P i).D.h ·)) (tiny : |μ| ≤ 1 / 10 ^ 5) {Γ} {L : Layout Γ (Sym A) Λ} {m}
    {t t' : α → _} (a : ∀ i, L.IsType (t i)) (b : ∀ i, L.IsType (t' i)) (reg : Words.Regular L 𝒰 m t (goodTypes (fun i => (P (π i)).D) 𝒰.toFilter))
    (reg' : Words.Regular L 𝒰 m t' (goodTypes (fun i => (P (π i)).D) 𝒰.toFilter))
    (alike : ∀ z (p : System _), letI q i := p.subst (FreeRing.lift (Option.elim' z fun s : J → _ => .of (L.arr m (s (π i))))); Alike 𝒰 (fun i => t i (q i)) fun i => t' i (q i)) (y) :
    letI R i := ruleOf (fun _ => P (π i)) w; Alike 𝒰 (fun i => (R i).step L [m] (t i) (.image y)) fun i => (R i).step L [m] (t' i) (.image y) := by
  choose z hz using fun k => exists_end L m (w k) y
  let u (k) (X : Σ V, Words.Ops Γ V) := letI P := X.2.comap (L.arr m); Hall.act (poly fun g => FreeRing.lift (w k) (L.tag m g) • hom P P (X.2.op g)) y
  let ρ (i k X) := (P (π i)).family.limit.c _ (X.2.comap (L.arr m)).spaces - (P (π i)).family.limit.c _ (cokernel (u k X))
  let φ (k i) := FreeRing.lift (Option.elim' (z k) fun s : J → _ => .of (L.arr m (s (π i))))
  have sample {X : α → Σ V, Words.Ops Γ V} (v : ∀ i, L.Valid (X i).2) (reg : Words.Regular L 𝒰 m (X · |>.2.type) (goodTypes (fun i => (P (π i)).D) 𝒰.toFilter)) (k) : ∀ᶠ M in atTop,
      ∀ η > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ s : Sample (P (π i)).D, (s.e = η ∧ len s.Y ≤ M ∧ s.type (π i) = fun p => (X i).2.type (p.subst (φ k i))) ∧ dist (s.rank μ) (ρ i k (X i)) < ε := by
    obtain ⟨_, ⟨_, Z, ℓ, rfl, good, size⟩, _, ⟨_, Z', -, rfl, good', -⟩, s, s0, N, N0, soon, long, cover⟩ := reg
    lift s to ℝ≥0 using s0.le; lift N to ℝ≥0 using N0.le
    refine (eventually_gt_atTop (s * ℓ)).mono fun M lt η p ε pos => ?_
    filter_upwards [good (η / s) (by positivity), good' (η / N) (by positivity), soon (η / 3) (by positivity), Words.alike_iff.1 long (η / 3) (by positivity), cover,
      (Tendsto.add long (size.const_mul (s : ℝ))).eventually_le_const ((zero_add _).trans_lt lt)] with i ⟨F, ⟨n⟩⟩ ⟨F', ⟨n'⟩⟩ soon long cover bound
    obtain ⟨W, unit, ⟨c, c'⟩, ⟨⟨ψ, l⟩, q, zero, -⟩, close⟩ := ((eventually_unit (X i).1 1).and <| ((eventually_copy F s (NNReal.coe_pos.1 s0).ne').and (eventually_copy F' N (NNReal.coe_pos.1 N0).ne')).and
      (((eventually_near (X := Z i) (Y := (X i).2.comap (L.arr m)) (s := s) (δ := η / 3) ⟨by simpa only [← Words.Ops.type_comap] using soon, by simpa [add_comm] using long.2⟩).and
        (eventually_onto (X := Z' i) (Y := (X i).2.comap (L.arr m)) (s := N) (δ := 0) (by simpa only [← Words.Ops.type_comap] using cover))).and
        (Metric.tendsto_nhds.1 (((P (π i)).family.tendsto_one _ ((X i).2.comap (L.arr m)).spaces).sub ((P (π i)).family.tendsto_coker (u k (X i)))) ε pos))).exists
    have type : typeOf (X := ((W.ops _ 1).obj ((X i).2.comap (L.arr m)).spaces).obj) (Option.elim' ((W.ops _ 1).map (u k (X i))).f fun s : J → _ => ((W.ops _ 1).obj ((X i).2.comap (L.arr m)).spaces).e (s (π i))) =
        fun p => (X i).2.type (p.subst (φ k i)) := by
      refine .trans (congrArg _ (funext ?_)) (((W.carry (_, 1)).typeOf_J ((X i).2.subst (Option.elim' (z k) fun s : J → _ => .of (L.arr m (s (π i))))).spaces.e).trans
        (by rw [unit, typeOf_spaces]; exact (one_smul ..).trans (funext ((X i).2.subst_type _))))
      rintro (_ | a)
      exacts [congrArg (W.J _ 1).map ((hz k (v i)).trans (act_spaces ..)), congrArg ((W.J _ 1).map <| spaceMap ·) (Words.Ops.act_of (X := (X i).2) (L.arr m (a (π i)))).symm]
    refine ⟨⟨η, (W.ops _ 1).map (u k (X i)), mul_div_cancel₀ η s0.ne' ▸ c.near n, mul_div_cancel₀ η N0.ne' ▸ c'.near n', ψ, by linarith, q,
      Preadditive.epi_of_isZero_cokernel q (len_eq_zero_iff.1 (zero.antisymm (len_nonneg _)))⟩, ⟨rfl, ?_, type⟩, by simpa only [Sample.rank, ← eq] using! close⟩
    have := congrFun type (.image 1)
    rw [typeOf_one, System.image_subst, map_one] at this
    exact ((Ops.len_eq _).trans this).trans_le (by simpa using bound)
  choose X v e using a; choose X' v' e' using b
  obtain rfl := funext e; obtain rfl := funext e'
  have key (k) : Tendsto (fun i => ρ i k (X i) - ρ i k (X' i)) 𝒰 (𝓝 0) := Metric.tendsto_nhds.2 fun ε _ => by
    obtain ⟨M, x, x'⟩ := ((sample v reg k).and (sample v' reg' k)).exists
    have pos : 0 < ε / 3 := by positivity
    obtain ⟨η, p, h⟩ := eventually_sample (D := (P · |>.D)) (π := π) (M := M) (alike (z k)) tiny pos fun i V => eq i V ▸ (P i).test V
    filter_upwards [h, x η p _ pos, x' η p _ pos] with i h ⟨s, a, x⟩ ⟨s', b, x'⟩
    have := h s s' a b
    simp only [Real.dist_eq, abs_lt] at this x x' ⊢; constructor <;> linarith
  refine (Finset.sum_const_zero (M := ℝ) (s := Finset.univ (α := K)) ▸ tendsto_finsetSum .univ fun k _ => key k).congr fun i => ?_
  simp only [Pi.sub_apply, Words.Rule.step_type _ (v i), Words.Rule.step_type _ (v' i), rule_type, wordType, Finset.sum_apply, Finset.sum_sub_distrib, lifted_image, ρ, u]

end FormsAsCovers.Summit.Far.Lift.Worlds
