import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.EigenrowBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem frequently_rational_eval_ne_zero_on_line {F : Set (MvPolynomial (Fin n) (Qb p))} (c : F.Countable) (z : 0 ∉ F) (a : Fin n → Qb p) : ∃ h : Fin n → ℚ_[p],
    ∃ᶠ t in 𝓝 (0 : Qb p), t ∈ Set.range (algebraMap ℚ_[p] (Qb p)) ∧ ∀ f ∈ F, MvPolynomial.eval (a + t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f ≠ 0 := by
  have ca := continuous_algebraMap ℚ_[p] (Qb p)
  obtain ⟨h, hh⟩ := (dense_biInter_of_isOpen (f := fun f => {h : Fin n → ℚ_[p] | MvPolynomial.eval (a + algebraMap ℚ_[p] (Qb p) ∘ h) f ≠ 0})
    (fun f _ => isOpen_ne.preimage (f.continuous_eval.comp (continuous_const.add (continuous_pi fun i => ca.comp (continuous_apply i))))) c fun f m => Metric.dense_iff.2 fun x r r0 => by
      by_contra o
      refine z (MvPolynomial.funext_set (p := f) (q := 0) (fun i => (fun u => a i + algebraMap ℚ_[p] (Qb p) u) '' Metric.ball (x i) r) (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ r0)).image
        fun _ _ _ _ e => (algebraMap ℚ_[p] (Qb p)).injective (add_left_cancel e)) (fun w u => ?_) ▸ m)
      choose v v1 v2 using fun i => u i trivial
      rw [map_zero, ← funext v2]
      exact by_contra fun e => o ⟨v, by rw [ball_pi _ r0]; exact fun i _ => v1 i, e⟩).nonempty
  have d := (c.biUnion (t := fun f _ => {t : ℚ_[p] | MvPolynomial.eval (a + algebraMap ℚ_[p] (Qb p) t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f = 0}) fun f m => by
    have e : ∀ t, (MvPolynomial.aeval (fun i => .C (a i) + .C (algebraMap ℚ_[p] (Qb p) (h i)) * .X) f : Polynomial (Qb p)).eval t = MvPolynomial.eval (a + t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f := fun t => by
      clear m
      induction f using MvPolynomial.induction_on <;> simp [*, mul_comm t]
    simp only [← e]
    exact ((Polynomial.finite_setOfPred_isRoot fun o => Set.mem_iInter₂.1 hh f m (by simpa [o] using (e 1).symm)).preimage (algebraMap ℚ_[p] (Qb p)).injective.injOn).countable).dense_compl ℚ_[p]
  refine ⟨h, (ca.tendsto' 0 0 (map_zero _)).frequently ((mem_closure_iff_frequently.1 (d 0)).mono fun t o => ⟨⟨t, rfl⟩, fun f m e => o (Set.mem_biUnion m e)⟩)⟩
theorem exists_rational_dotProduct_of_notMem_span (K : Subfield (Qb p)) {v : Fin n → Qb p} {T : Set (Fin n → Qb p)} (k : ∀ w ∈ insert v T, ∀ i, w i ∈ K) (h : v ∉ Submodule.span (Qb p) T) :
    ∃ h : Fin n → Qb p, (∀ i, h i ∈ K) ∧ h ⬝ᵥ v ≠ 0 ∧ ∀ w ∈ T, h ⬝ᵥ w = 0 := by
  classical
  obtain ⟨φ, a, b⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨ψ, c⟩ := Module.Projective.exists_dual_ne_zero K a
  have e : ∀ w ∈ insert v T, (fun i => (ψ (φ (Pi.single i 1)) : Qb p)) ⬝ᵥ w = ψ (φ w) := fun w m => by
    rw [LinearMap.pi_apply_eq_sum_univ φ w, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show w i • φ _ = (⟨w i, k w m i⟩ : K) • φ (Pi.single i 1) from congrArg (w i * φ ·) (funext fun j => by simp [Pi.single_apply, eq_comm]), map_smul, mul_comm]
    rfl
  exact ⟨fun i => ψ (φ (Pi.single i 1)), fun i => Subtype.prop _, by simpa [e v (.inl rfl)] using c, fun w m => by rw [e w (.inr m), show φ w = 0 from b (Submodule.subset_span m)]; simp⟩
variable {I I' M S S' : Type} [AddCommGroup M] (K : Subfield (Qb p)) (R : ℕ → AddSubgroup M) (St : (Fin n → Qb p) → S → Prop) (y : S → I → Fin n → Qb p) (k : S → I → M)
def isSmallStateMove (a h : Fin n → Qb p) (v : S) (r : ℕ) (t : Qb p) (w : S) : Prop := St (a + t • h) w ∧ ∀ i, k w i - k v i ∈ R r ∧ (h ⬝ᵥ y v i = 0 → k w i - k v i ∈ ⨅ r, R r)
def statesAdmitSmallMoves (J : Set I) : Prop := ∀ a v, St a v → (∀ i j, y v i j ∈ K) ∧ ∀ h : Fin n → Qb p, (∀ i, h i ∈ K) → ∀ r, (∀ᶠ t in 𝓝 0, t ∈ K → ∃ w, isSmallStateMove R St y k a h v r t w) ∧
  ∀ j ∈ J, ∀ e : ℤ, e ≠ 0 → h ⬝ᵥ y v j ≠ 0 → ∃ᶠ t in 𝓝 0, t ∈ K ∧ ∃ w, isSmallStateMove R St y k a h v r t w ∧ e • (k w j - k v j) ∉ ⨅ r, R r
theorem statesAdmitSmallMoves_const (f : I → M) : statesAdmitSmallMoves K R (fun (_ : Fin n → Qb p) (_ : Unit) => True) 0 (fun _ => f) ∅ := fun _ _ _ =>
  ⟨fun _ _ => zero_mem _, fun _ _ _ => ⟨.of_forall fun _ _ => ⟨(), trivial, by simp⟩, by simp⟩⟩
variable {K R St y k} {J : Set I}
theorem statesAdmitSmallMoves_sum (P : statesAdmitSmallMoves K R St y k J) {St' : (Fin n → Qb p) → S' → Prop} {y' : S' → I' → Fin n → Qb p} {k' : S' → I' → M} {J' : Set I'} (P' : statesAdmitSmallMoves K R St' y' k' J') (D : (Fin n → Qb p) → Prop)
    (o : ∀ a h, D a → ∀ᶠ t in 𝓝 (0 : Qb p), D (a + t • h)) : statesAdmitSmallMoves K R (fun a (v : S × S') => D a ∧ St a v.1 ∧ St' a v.2) (fun v => Sum.elim (y v.1) (y' v.2)) (fun v => Sum.elim (k v.1) (k' v.2))
      {x | x.elim (· ∈ J) (· ∈ J')} := by
  rintro a ⟨v, v'⟩ ⟨d, s, s'⟩
  refine ⟨Sum.forall.2 ⟨(P a v s).1, (P' a v' s').1⟩, fun h m r => ?_⟩
  obtain ⟨b, c⟩ := (P a v s).2 h m r
  obtain ⟨b', c'⟩ := (P' a v' s').2 h m r
  refine ⟨((o a h d).and (b.and b')).mono fun t q u => ?_, Sum.forall.2 ⟨fun j i e e0 z => ((c j i e e0 z).and_eventually ((o a h d).and b')).mono fun t ⟨⟨u, w, x, g⟩, q, x'⟩ => ?_,
    fun j i e e0 z => ((c' j i e e0 z).and_eventually ((o a h d).and b)).mono fun t ⟨⟨u, w', x', g⟩, q, x⟩ => ?_⟩⟩
  · obtain ⟨w, x⟩ := q.2.1 u
    obtain ⟨w', x'⟩ := q.2.2 u
    exact ⟨(w, w'), ⟨q.1, x.1, x'.1⟩, Sum.forall.2 ⟨x.2, x'.2⟩⟩
  · obtain ⟨w', x'⟩ := x' u
    exact ⟨u, (w, w'), ⟨⟨q, x.1, x'.1⟩, Sum.forall.2 ⟨x.2, x'.2⟩⟩, g⟩
  · obtain ⟨w, x⟩ := x u
    exact ⟨u, (w, w'), ⟨⟨q, x.1, x'.1⟩, Sum.forall.2 ⟨x.2, x'.2⟩⟩, g⟩
theorem exists_generic_state_mem_span_of_relation [Finite I] [DecidableEq I] (P : statesAdmitSmallMoves K R St y k J) (hK : ∀ r, algebraMap ℚ_[p] (Qb p) r ∈ K) (an : Antitone R) {F : Set (MvPolynomial (Fin n) (Qb p))} (cF : F.Countable) (z : 0 ∉ F)
    {d : ℕ} (c : Fin d → ℤ) {a v} (s : St a v) : ∃ a v, St a v ∧ (∀ f ∈ F, MvPolynomial.eval a f ≠ 0) ∧ ∀ i : Fin d → I, ∑ r, c r • k v (i r) ∈ ⨅ r, R r →
      ∀ j ∈ J, (∑ r, if i r = j then c r else 0) ≠ 0 → y v j ∈ Submodule.span (Qb p) (y v '' (Set.range i \ {j})) := by
  let B := fun v => {i : Fin d → I | ∑ r, c r • k v (i r) ∈ ⨅ r, R r}
  have st : ∀ v, ∃ r, ∀ w, (∀ i, k w i - k v i ∈ R r) → B w ⊆ B v := fun v => by
    obtain ⟨r, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun u : i ∉ B v => show ∀ᶠ r in atTop, ∑ r, c r • k v (i r) ∉ R r from
      let ⟨r, e⟩ := not_forall.1 (mt AddSubgroup.mem_iInf.2 u); (eventually_ge_atTop r).mono fun _ l m => e (an l m)).exists
    refine ⟨r, fun w q i u => by_contra fun o => e i o ?_⟩
    simpa [smul_sub] using sub_mem (AddSubgroup.mem_iInf.1 u r) (sum_mem (t := Finset.univ) fun r _ => zsmul_mem (q (i r)) (c r))
  obtain ⟨_, ⟨a, v, s, rfl⟩, mn⟩ := exists_minimal_of_wellFoundedLT (fun T => ∃ a v, St a v ∧ B v = T) ⟨_, a, v, s, rfl⟩
  obtain ⟨h, g⟩ := frequently_rational_eval_ne_zero_on_line cF z a
  obtain ⟨r, e⟩ := st v
  obtain ⟨t, ⟨⟨u, rfl⟩, g⟩, q⟩ := (g.and_eventually ((P a v s).2 _ (fun i => hK (h i)) r).1).exists
  obtain ⟨w, s', q⟩ := q (hK u)
  refine ⟨_, w, s', g, fun i b j jJ e0 => by_contra fun o => ?_⟩
  obtain ⟨h', h1, h2, h3⟩ := exists_rational_dotProduct_of_notMem_span K (by rintro _ (rfl | ⟨j, -, rfl⟩) <;> exact (P _ w s').1 _) o
  obtain ⟨r', e'⟩ := st w
  obtain ⟨t, -, w', ⟨s'', q'⟩, x⟩ := (((P _ w s').2 h' h1 r').2 j jJ _ e0 h2).exists
  have l := e w fun i => (q i).1
  have := sub_mem (sub_mem (mn ⟨_, w', s'', rfl⟩ ((e' w' fun i => (q' i).1).trans l) (l b)) b) (sum_mem (t := Finset.univ) fun r _ =>
    show (if i r = j then 0 else c r • (k w' (i r) - k w (i r))) ∈ ⨅ r, R r from by
      split_ifs with o
      exacts [zero_mem _, zsmul_mem ((q' _).2 (h3 _ ⟨_, ⟨⟨r, rfl⟩, o⟩, rfl⟩)) _])
  refine x (Eq.mp (congrArg (· ∈ _) ?_) this)
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with o <;> simp [o, smul_sub]
end ProPGrothendieck.HyperbolicCurves
