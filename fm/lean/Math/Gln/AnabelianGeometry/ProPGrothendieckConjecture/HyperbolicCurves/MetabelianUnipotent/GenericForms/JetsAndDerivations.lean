import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Submodule
theorem span_jets_eq_top_of_linearIndependent {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (c : ∀ f, D f = 0 → ∃ a, algebraMap k F a = f) {n : ℕ} {y : Fin n → F}
    (li : LinearIndependent k y) : span F (Set.range fun j i => D^[j] (y i)) = ⊤ := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ l : Fin n → F, (∀ i ∉ s, l i = 0) → (∀ j, ∑ i, l i * D^[j] (y i) = 0) → l = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun l h _ => funext fun i => h i (by simp)
    | insert i s _ ih =>
      intro l h r
      by_cases o : l i = 0
      · exact ih l (fun m e => (eq_or_ne m i).elim (· ▸ o) fun q => h m (by simp [e, q])) r
      have r' : ∀ j, ∑ m, l m / l i * D^[j] (y m) = 0 := fun j => by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, r, zero_div]
      have z := ih (fun m => D (l m / l i)) (fun m e => (eq_or_ne m i).elim (fun q => by simp [q, o]) fun q => by simp [h m (by simp [e, q])]) fun j => by
        have := congrArg D (r' j)
        simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero, ← Function.iterate_succ_apply' D, r' j.succ, zero_add] at this
        simpa only [mul_comm] using this
      choose a ha using fun m => c _ (congrFun z m)
      have := Fintype.linearIndependent_iff.1 li a (by simpa [Algebra.smul_def, ha] using r' 0) i
      have := ha i
      simp_all
  refine eq_top_iff.2 fun x _ => by_contra fun o => ?_
  obtain ⟨f, f1, f2⟩ := exists_le_ker_of_notMem o
  have := key .univ (fun i => f fun j => if i = j then 1 else 0) (by simp) fun j => by
    have := f2 (subset_span ⟨j, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa only [mul_comm, smul_eq_mul] using this
  rw [LinearMap.pi_apply_eq_sum_univ] at f1
  simp [fun i => show (f fun j => if i = j then 1 else 0) = 0 from congrFun this i] at f1
theorem le_card_add_one_of_jet_relation {K κ : Type} [Field K] [Fintype κ] {n : ℕ} (a : Fin n → K) (v : Option κ → ℕ → Fin n → K) (c : κ → K) (z : ∀ m, ∑ i, a i * v m 0 i = 0)
    (H : ∀ b : Fin n → K, ∃ δ : intDerivation K, (∀ i, δ (a i) = b i) ∧ ∀ m, ∃ τ : K, ∀ j, δ ∘ v m j = τ • v m (j + 1)) (li : LinearIndependent K fun m => v (some m) 0)
    (r : ∑ m, c m • v (some m) 0 = v none 0) (sp : span K (Set.range (v none)) = ⊤) {k l : κ} (kl : k ≠ l) (ck : c k ≠ 0) (cl : c l ≠ 0) : n ≤ Fintype.card κ + 1 := by
  classical
  have H' : ∀ f : (Fin n → K) →ₗ[K] K, ∃ (δ : intDerivation K) (τ : Option κ → K), ∀ m, (∀ j, δ ∘ v m j = τ m • v m (j + 1)) ∧ f (v m 0) + τ m * ∑ i, a i * v m 1 i = 0 := fun f => by
    obtain ⟨δ, d, e⟩ := H fun i => f fun j => if i = j then 1 else 0
    choose τ e using e
    refine ⟨δ, τ, fun m => ⟨e m, ?_⟩⟩
    have := congrArg δ (z m)
    simp only [map_sum, Derivation.leibniz, map_zero, d, fun i => show δ (v m 0 i) = τ m * v m 1 i from congrFun (e m 0) i] at this
    rw [LinearMap.pi_apply_eq_sum_univ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul]; ring).trans this
  have du : ∀ k, ∃ f : (Fin n → K) →ₗ[K] K, f (v (some k) 0) ≠ 0 ∧ ∀ m ≠ k, f (v (some m) 0) = 0 := fun k => by
    obtain ⟨f, f1, f2⟩ := exists_le_ker_of_notMem (li.notMem_span_image (s := {k}ᶜ) (x := k) (by simp))
    exact ⟨f, f1, fun m o => f2 (subset_span ⟨m, o, rfl⟩)⟩
  have u : ∀ m, ∑ i, a i * v (some m) 1 i ≠ 0 := fun m o => by
    obtain ⟨f, f1, -⟩ := du m
    obtain ⟨δ, τ, e⟩ := H' f
    exact f1 (by simpa [o] using (e m).2)
  have L : ∀ (δ : intDerivation K) (e : K) (x : Fin n → K), δ ∘ (e • x) = e • δ ∘ x + δ e • x := fun δ e x => funext fun i => by simp [mul_comm]
  have mv : ∀ k, c k ≠ 0 → ∃ (δ : intDerivation K) (τ : Option κ → K), (∀ m j, δ ∘ v m j = τ m • v m (j + 1)) ∧ τ none ≠ 0 ∧ τ k ≠ 0 ∧ (∀ m ≠ k, τ (some m) = 0) ∧
      τ none • v none 1 = (c k * τ k) • v k 1 + ∑ m, δ (c m) • v (some m) 0 := fun k o => by
    obtain ⟨f, f1, f2⟩ := du k
    obtain ⟨δ, τ, e⟩ := H' f
    have t0 : ∀ m ≠ k, τ (some m) = 0 := fun m q => by simpa [f2 m q, u m] using (e m).2
    refine ⟨δ, τ, fun m => (e m).1, fun q => ?_, fun q => f1 (by simpa [q] using (e k).2), t0, ?_⟩
    · have := (e none).2
      rw [q, ← r, map_sum, Finset.sum_eq_single k (fun m _ q => by simp [f2 m q]) (by simp)] at this
      simp [o, f1] at this
    · rw [← (e none).1, ← r, show δ ∘ ∑ m, c m • v (some m) 0 = ∑ m, δ ∘ (c m • v (some m) 0) from funext fun i => by simp]
      simp only [L, Finset.sum_add_distrib, fun m => (e m).1 0]
      rw [Finset.sum_eq_single k (fun m _ q => by simp [t0 m q]) (by simp), smul_smul]
  let w : Option κ → Fin n → K := fun m => m.elim (v l 1) fun m => v m 0
  have w0 : ∀ e : κ → K, ∑ m, e m • v (some m) 0 ∈ span K (Set.range w) := fun e => sum_mem fun m _ => smul_mem _ _ (subset_span ⟨some m, rfl⟩)
  obtain ⟨_, σ, -, s1, -, -, s2⟩ := mv l cl
  have w1 : v none 1 ∈ span K (Set.range w) := (smul_mem_iff _ s1).1 (s2 ▸ add_mem (smul_mem _ _ (subset_span ⟨none, rfl⟩)) (w0 _))
  obtain ⟨δ, τ, e, t1, t2, t3, t4⟩ := mv k ck
  have w2 : v k 1 ∈ span K (Set.range w) := (smul_mem_iff _ (mul_ne_zero ck t2)).1 (eq_sub_of_add_eq t4.symm ▸ sub_mem (smul_mem _ _ w1) (w0 _))
  have st : ∀ x ∈ span K (Set.range w), δ ∘ x ∈ span K (Set.range w) := fun x m => by
    induction m using span_induction with
    | zero => exact (show δ ∘ (0 : Fin n → K) = 0 from funext fun i => map_zero δ).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (show δ ∘ (x + y) = δ ∘ x + δ ∘ y from funext fun i => map_add δ _ _) ▸ add_mem hx hy
    | smul e x m hx => exact L δ e x ▸ add_mem (smul_mem _ _ hx) (smul_mem _ _ m)
    | mem x m =>
      obtain ⟨_ | m, rfl⟩ := m
      · simp [w, e, t3 l kl.symm]
      · rcases eq_or_ne m k with rfl | q
        · exact (e m 0).symm ▸ smul_mem _ _ w2
        · simp [w, e, t3 m q]
  have al : ∀ j, v none j ∈ span K (Set.range w) := fun j => by
    induction j with
    | zero => exact r ▸ w0 c
    | succ j ih => exact (smul_mem_iff _ t1).1 (e _ j ▸ st _ ih)
  have := finrank_range_le_card (R := K) w
  rw [Set.finrank, show span K (Set.range w) = ⊤ from eq_top_iff.2 (sp ▸ span_le.2 (Set.range_subset_iff.2 al))] at this
  simpa using this
theorem exists_countable_hypersurfaces_derivationValuesFree {K : Type} [Field K] [CharZero K] (n : ℕ) {C : Set K} (f : C.Countable) :
    ∃ F : Set (MvPolynomial (Fin n) K), F.Countable ∧ 0 ∉ F ∧ ∀ a : Fin n → K, (∀ f ∈ F, MvPolynomial.eval a f ≠ 0) → derivationValuesFree C a := by
  let k := IntermediateField.adjoin ℚ C
  have : Countable k := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le _ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.le_aleph0_iff_set_countable.2 f)) le_rfl))
  have : Countable (MvPolynomial (Fin n) k) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  refine ⟨MvPolynomial.map (algebraMap k K) '' {0}ᶜ, (Set.to_countable _).image _, fun ⟨q, o, e⟩ => o (MvPolynomial.map_injective _ (algebraMap k K).injective (by simpa using e)), fun a h b => ?_⟩
  obtain ⟨ε, e⟩ := exists_derivation_of_algebraicIndependent (k := k) (x := a) (algebraicIndependent_iff.2 fun q z => by_contra fun o => h _ ⟨q, o, rfl⟩ (by rwa [MvPolynomial.eval_map])) b
  exact ⟨ε.restrictScalars ℤ, fun c m => ε.map_algebraMap ⟨c, IntermediateField.subset_adjoin _ _ m⟩, e⟩
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2)
include hp
theorem finite_values_at_zeros_and_poles {u : X.Ω} (o : u ≠ 0) (f : X.Ω) : {c | ∃ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V ∧ f ∈ V ∧ V.valuation u ≠ 1 ∧ X.ev V f = c}.Finite := by
  by_cases a : IsAlgebraic (Qb p) f
  · obtain ⟨c, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
    exact (Set.finite_singleton c).subset fun _ ⟨V, v, _, _, e⟩ => e.symm.trans (placeValue_const v c)
  · exact (mem_cofinite.1 (((ev_holds₂ p X hp).2 f a).2.2 u o)).subset fun _ ⟨V, v, m, q, e⟩ h => q (h V ⟨v, m, e⟩)
theorem values_countable_or_jets_span {n : ℕ} {y : Fin n → X.Ω} (li : LinearIndependent (Qb p) y) : ∃ C : Set (Qb p), C.Countable ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ i, y i ∈ V) → (∀ i, X.ev V (y i) ∈ C) ∨
    ∃ v : ℕ → Fin n → Qb p, (v 0 = fun i => X.ev V (y i)) ∧ span (Qb p) (Set.range v) = ⊤ ∧ ∀ δ : intDerivation (Qb p), (∀ c ∈ C, δ c = 0) → ∃ τ : Qb p, ∀ j, δ ∘ v j = τ • v (j + 1) := by
  classical
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (X.dim ▸ one_ne_zero : Algebra.trdeg (Qb p) X.Ω ≠ 0)).transcendental
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  have sp := span_jets_eq_top_of_linearIndependent D (fun f z => isAlgebraic_Qb_iff_mem_Cs.1 (by_contra fun a => by
    obtain ⟨Ψ, e, o⟩ := exists_aevalAeval_eq_zero_derivative_ne_zero X.dim a t
    obtain ⟨Θ, S, -, h⟩ := derivation_aevalAeval_chain_rule Ψ
    have := h _ (D.restrictScalars ℤ) f t fun c _ => D.map_algebraMap c
    simp only [e, map_zero, Derivation.restrictScalars_apply, d, z, mul_zero, mul_one, zero_add] at this
    exact o this.symm)) li
  choose M hM using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (sp.ge (mem_top (x := (Pi.single i 1 : Fin n → X.Ω))))
  choose S fS hf using derivation_eval_cofinite hp d
  obtain ⟨Z, cZ, hZ⟩ : ∃ Z : Set (Qb p), Z.Countable ∧ ∀ z ∉ Z, ∀ j i, ∀ V ∈ X.PP t {z}, D (D^[j] (y i)) ∈ V ∧ (D^[j] (y i) ∈ V → ∀ δ : intDerivation (Qb p), (∀ c ∈ S (D^[j] (y i)), δ c = 0) →
      δ (X.ev V (D^[j] (y i))) = X.ev V (D (D^[j] (y i))) * δ (X.ev V t)) :=
    ⟨_, Set.countable_iUnion fun j => Set.countable_iUnion fun i => (mem_cofinite.1 (hf (D^[j] (y i)))).countable, fun z h j i => by_contra fun o => h (Set.mem_iUnion₂.2 ⟨j, i, o⟩)⟩
  let U : Set X.Ω := (insert t ((fun z => t - X.c z) '' Z) ∪ Set.range fun q : Fin n × ℕ => M q.1 q.2) \ {0}
  have cU : U.Countable := (((cZ.image _).insert t).union (Set.countable_range _)).mono Set.sdiff_subset
  refine ⟨_, (Set.countable_iUnion fun j => Set.countable_iUnion fun i => (fS (D^[j] (y i))).countable).union
    (cU.biUnion fun u m => Set.countable_iUnion fun i => (finite_values_at_zeros_and_poles hp m.2 (y i)).countable), fun V v m => or_iff_not_imp_left.2 fun o => ?_⟩
  obtain ⟨i₀, o⟩ := not_forall.1 o
  have un : ∀ u ∈ U, V.valuation u = 1 := fun u q => by_contra fun e => o (.inr (Set.mem_iUnion₂.2 ⟨u, q, Set.mem_iUnion.2 ⟨i₀, V, v, m _, e, rfl⟩⟩))
  have tz : ∀ z, t - X.c z ≠ 0 := fun z e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, (sub_eq_zero.1 e).symm⟩)
  have tV := ((valuation_eq_one_iff_mem_and_ev_ne_zero v).1 (un t ⟨.inl (.inl rfl), by simpa using tz 0⟩)).1
  have g := fun j i => hZ _ (fun q => (valuation_sub_placeValue_lt_one v tV).ne (un _ ⟨.inl (.inr ⟨_, q, rfl⟩), tz _⟩)) j i V ⟨v, tV, rfl⟩
  simp only [← Function.iterate_succ_apply' D] at g
  have mj : ∀ j i, D^[j] (y i) ∈ V := fun j i => by
    cases j
    exacts [m i, (g _ i).1]
  have mM : ∀ i j, M i j ∈ V := fun i j => (eq_or_ne (M i j) 0).elim (· ▸ zero_mem V) fun q => ((valuation_eq_one_iff_mem_and_ev_ne_zero v).1 (un _ ⟨.inr ⟨(i, j), rfl⟩, q⟩)).1
  refine ⟨fun j i => X.ev V (D^[j] (y i)), rfl, eq_top_iff.2 ((Pi.basisFun _ _).span_eq.ge.trans (span_le.2 ?_)), fun δ h => ⟨δ (X.ev V t), fun j => funext fun i =>
    ((g j i).2 (mj j i) δ fun c q => h c (.inl (Set.mem_iUnion₂.2 ⟨j, i, q⟩))).trans (mul_comm _ _)⟩⟩
  rintro _ ⟨i, rfl⟩
  rw [show Pi.basisFun (Qb p) (Fin n) i = ∑ j ∈ (M i).support, X.ev V (M i j) • fun l => X.ev V (D^[j] (y l)) from funext fun l => by
    have := congrArg (X.ev V) (congrFun (hM i) l)
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [place_ev_sum v _ _ fun j _ => mul_mem (mM i j) (mj j l)] at this
    simp only [place_ev_mul v (mM i _) (mj _ l)] at this
    rw [this, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    split_ifs
    exacts [(placeValue_one v).symm, (place_ev_zero v).symm]]
  exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
end
theorem genericZerosParallelPair_holds : GenericZerosParallelPair := by
  classical
  intro p _ X hp n g G n6 lg lG
  obtain ⟨C, c1, h1⟩ := values_countable_or_jets_span hp lg
  obtain ⟨C', c2, h2⟩ := values_countable_or_jets_span hp lG
  obtain ⟨F, f1, f2, f3⟩ := exists_countable_hypersurfaces_derivationValuesFree n (c1.union c2)
  refine ⟨F, f1, f2, fun a ha V y h m => by_contra fun no => ?_⟩
  have fr := f3 a ha
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → Fin n → Qb p, ∀ k i, X.ev (V k) (y k i) = x k i := ⟨_, fun _ _ => rfl⟩
  have J : ∀ k, x k ≠ 0 → ∃ v : ℕ → Fin n → Qb p, v 0 = x k ∧ span (Qb p) (Set.range v) = ⊤ ∧ ∀ δ : intDerivation (Qb p), (∀ c ∈ C ∪ C', δ c = 0) → ∃ τ : Qb p, ∀ j, δ ∘ v j = τ • v (j + 1) := fun k o => by
    obtain ⟨v, e, m, z⟩ := h k
    have nc : ¬ ∀ i, X.ev (V k) (y k i) ∈ C ∪ C' := fun q => o (funext fun i => by
      obtain ⟨δ, d1, d2⟩ := fr (Pi.single i 1)
      have := congrArg δ z
      simp only [map_sum, Derivation.leibniz, d2, fun i => d1 _ (q i)] at this
      simpa [Pi.single_apply, hx] using this)
    rw [← show (fun i => X.ev (V k) (y k i)) = x k from funext (hx k)]
    rcases e with e | e <;> rw [e] at m nc ⊢
    · exact ((h1 _ v m).resolve_left fun q => nc fun i => .inl (q i)).imp fun _ q => ⟨q.1, q.2.1, fun δ d => q.2.2 δ fun c m => d c (.inl m)⟩
    · exact ((h2 _ v m).resolve_left fun q => nc fun i => .inr (q i)).imp fun _ q => ⟨q.1, q.2.1, fun δ d => q.2.2 δ fun c m => d c (.inr m)⟩
  simp only [hx] at h m no
  choose! v v0 v1 v2 using J
  obtain ⟨κ, e, inj, sp, li⟩ := exists_linearIndependent' (Qb p) fun (k : Fin 3) i => x k.succ i
  have := Fintype.ofInjective e inj
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (sp.ge m)
  have x0 : x 0 ≠ 0 := fun o => no ⟨0, 0, by simp [o]⟩
  obtain ⟨k, ck⟩ : ∃ k, c k ≠ 0 := not_forall.1 fun o => x0 (by simpa [o] using hc.symm)
  obtain ⟨l, kl, cl⟩ : ∃ l, l ≠ k ∧ c l ≠ 0 := by_contra fun o => no ⟨e k, c k, fun i => by
    rw [Finset.sum_eq_single k (fun l _ q => by rw [not_not.1 fun r => o ⟨l, q, r⟩, zero_smul]) (by simp)] at hc
    exact (congrFun hc i).symm⟩
  let ι : Option κ → Fin 4 := fun m => m.elim 0 fun m => (e m).succ
  have nz : ∀ m, x (ι m) ≠ 0 := fun m => by
    cases m
    exacts [x0, li.ne_zero _]
  have := le_card_add_one_of_jet_relation a (fun m => v (ι m)) c (fun m => by rw [v0 _ (nz m)]; exact (h _).2.2.2) (fun b => (fr b).imp fun δ d => ⟨d.2, fun m => v2 _ (nz m) δ d.1⟩)
    (by simp only [v0 _ (nz _)]; exact li) (by simp only [v0 _ (nz _)]; exact hc) (v1 _ x0) kl cl ck
  have := Fintype.card_le_of_injective e inj
  simp at this
  omega
end ProPGrothendieck.HyperbolicCurves
