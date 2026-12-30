import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
open Filter Topology Set
open scoped Nat TensorProduct
namespace ArtinSoluble.Z.K.Katz
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]

theorem exists_linear {G K : Type} [Field K] [CharZero K] (μ : (G → ℂ) →+ K) :
    ∃ ν : (G → K) →ₗ[K] K, ∀ A : Set G, ν (A.indicator 1) = μ (A.indicator 1) := by
  classical
  obtain ⟨s, hs⟩ := (TensorProduct.piScalarRightHom ℚ K K G).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun x h => by
    obtain ⟨I, b⟩ := Module.Free.exists_basis ℚ K
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [show c i = 0 from funext fun g => linearIndependent_iff'.1 b.linearIndependent c.support (c · g)
      (by simpa [Finsupp.sum] using congrFun h g) i hi]
    simp
  refine ⟨(μ.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft G)).toRatLinearMap.liftBaseChange K ∘ₗ s, fun A => ?_⟩
  have : s (A.indicator 1) = 1 ⊗ₜ A.indicator 1 :=
    (congrArg s (by ext g; by_cases h : g ∈ A <;> simp [h])).trans (LinearMap.congr_fun hs (1 ⊗ₜ A.indicator 1))
  rw [LinearMap.comp_apply, this, LinearMap.liftBaseChange_tmul, one_smul]
  exact congrArg μ (by ext g; by_cases h : g ∈ A <;> simp [h])

theorem finite_classes {H : AddSubgroup (n → Af k)} (o : IsOpen (H : Set (n → Af k))) {K : Set (n → Af k)} (c : IsCompact K) :
    (QuotientAddGroup.mk (s := H) '' K).Finite :=
  have := QuotientAddGroup.discreteTopology o
  (c.image QuotientAddGroup.continuous_mk).finite_of_discrete

abbrev bx (j : ℕ) (x : n → Af k) : Set (n → Af k) := box univ x (j ! : k)

theorem box_dvd {a b : ℕ} (h : a ∣ b) (x : n → Af k) : box univ x (b : k) ⊆ box univ x (a : k) :=
  fun _ m i w hw => (m i w hw).trans (Ad.v_dvd (Nat.cast_dvd_cast h))

theorem eventually_forall_mem_box_of_isOpen {K : Set (n → Af k)} (c : IsCompact K) {P : (n → Af k) → (n → Af k) → Prop}
    (o : IsOpen {z : _ × _ | P z.1 z.2}) (h : ∀ a ∈ K, P a a) : ∀ᶠ j in atTop, ∀ a ∈ K, ∀ y ∈ bx j a, P a y := by
  obtain ⟨m, m0, H⟩ := (hasBasis_box (0 : n → Af k)).eventually_iff.1 <|
    c.eventually_forall_of_forall_eventually (P := fun z a => P a (z + a)) fun a ha =>
      (o.preimage (continuous_snd.prodMk continuous_add)).mem_nhds (by simpa using h a ha)
  filter_upwards [eventually_ge_atTop m] with j le a ha y hy
  simpa using H (Ad.sub_mem_box.2 (box_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero m0) le) a hy)) a ha

theorem eventually_norm_sub_lt_on_box {K : Set (n → Af k)} (c : IsCompact K) {f : _ → ℂ_[p]} (hf : Continuous f) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ j in atTop, ∀ a ∈ K, ∀ y ∈ bx j a, ‖f y - f a‖ < ε :=
  eventually_forall_mem_box_of_isOpen c (isOpen_lt (by fun_prop) continuous_const) (by simp [h])

variable (k p n) in
theorem exists_centre (j : ℕ) : ∃ r : (n → Af k) → n → Af k, (∀ x y, y ∈ bx j x ↔ r y = r x) ∧ (∀ x, r (r x) = r x) ∧
    ∀ K, IsCompact K → ∃ F : Finset _, ↑F ⊆ K ∧ ∀ f : _ → ℂ_[p], f.support ⊆ K → f ∘ r = ∑ a ∈ F, f a • (bx j a).indicator 1 := by
  obtain ⟨r, e, rr, fin⟩ : ∃ r : (n → Af k) → n → Af k, (∀ x y, y ∈ bx j x ↔ r y = r x) ∧ (∀ x, r (r x) = r x) ∧
      ∀ K, IsCompact K → (r '' K).Finite :=
    ⟨Quotient.out ∘ QuotientAddGroup.mk (s := Ad.boxGrp n univ (j ! : k)),
      fun x y => (Quotient.out_inj.trans (QuotientAddGroup.eq_iff_sub_mem.trans Ad.sub_mem_box)).symm,
      fun x => congrArg Quotient.out (Quotient.out_eq _), fun K c => ((finite_classes (H := Ad.boxGrp n univ (j ! : k))
        (isClopen_box _ _ (Nat.cast_ne_zero.2 j.factorial_ne_zero)).2 c).image _).subset (image_comp _ _ _).subset⟩
  refine ⟨r, e, rr, fun K c => ⟨((fin K c).inter_of_left K).toFinset, by simp, fun f s => funext fun y => ?_⟩⟩
  rw [Finset.sum_apply, Finset.sum_eq_single (r y)]
  · simp [indicator_of_mem ((e _ _).2 (rr y).symm)]
  · intro a ha ne
    obtain ⟨⟨a, -, rfl⟩, -⟩ := (Finite.mem_toFinset _).1 ha
    rw [Pi.smul_apply, indicator_of_notMem (by rw [e, rr]; exact ne.symm), smul_zero]
  · intro h
    rw [show f (r y) = 0 from by_contra fun ne => h ((Finite.mem_toFinset _).2 ⟨⟨_, s ne, rr y⟩, s ne⟩), zero_smul]; rfl

theorem exists_dist (ν₀ : AdelicDistribution k p n) (W : ∀ j x, ν₀ ((bx j x).indicator 1) ∈ Witt p) : ∃ ν : AdelicDistribution k p n, IsDist ν ∧
    ∀ (B : Set _) (Q : _ → ℂ_[p]) (ν₁ : AdelicDistribution k p n), IsCompact B → IsOpen B →
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ a ∈ B, ‖ν₁ ((bx j a).indicator 1) - Q a * ν₀ ((bx j a).indicator 1)‖ ≤ ε) →
      ν (B.indicator Q) = ν₁ (B.indicator 1) := by
  choose r e rr step using exists_centre k p n
  obtain ⟨ν, lim⟩ : ∃ ν : AdelicDistribution k p n, ∀ f a, Tendsto (fun j => ν₀ (f ∘ r j)) atTop (𝓝 a) → ν f = a := by
    let G : Submodule ℂ_[p] (((n → Af k) → ℂ_[p]) × ℂ_[p]) :=
      { carrier := {z | Tendsto (fun j => ν₀ (z.1 ∘ r j)) atTop (𝓝 z.2)}
        zero_mem' := by simp
        add_mem' a b := (Tendsto.add a b).congr fun _ => (ν₀.map_add _ _).symm
        smul_mem' c _ a := (Tendsto.const_smul a c).congr fun _ => (ν₀.map_smul _ _).symm }
    obtain ⟨ν, h⟩ := G.toLinearPMap.toFun.exists_extend
    refine ⟨ν, fun f a t => ?_⟩
    obtain ⟨y, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 ((G.toLinearPMap_graph_eq fun z h z0 =>
      tendsto_nhds_unique h (by simp [z0])).ge (show (f, a) ∈ G from t))
    exact LinearMap.congr_fun h y
  have bd : ∀ j (f : _ → ℂ_[p]) c, HasCompactSupport f → (∀ x, ‖f x‖ ≤ c) → ‖ν₀ (f ∘ r j)‖ ≤ c := fun j f c s h => by
    obtain ⟨F, -, eq⟩ := step j _ s
    rw [eq f subset_closure, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0)) fun a _ => ?_
    rw [map_smul]; exact (norm_mul_le_of_le (h a) (Witt.norm_le ⟨_, W j a⟩)).trans (mul_one c).le
  have cv : ∀ f, Continuous f → HasCompactSupport f → Tendsto (fun j => ν₀ (f ∘ r j)) atTop (𝓝 (ν f)) := fun f c s => by
    suffices CauchySeq fun j => ν₀ (f ∘ r j) by
      obtain ⟨a, h⟩ := cauchySeq_tendsto_of_complete this; rwa [lim f a h]
    refine Metric.uniformity_basis_dist_le.cauchySeq_iff'.2 fun ε pos => (eventually_norm_sub_lt_on_box s c pos).exists.imp fun j h i le => ?_
    rw [mem_setOf, dist_eq_norm, ← map_sub, show f ∘ r i - f ∘ r j = (f - f ∘ r j) ∘ r i from funext fun y => by
      simp [(e j _ _).1 (box_dvd (Nat.factorial_dvd_factorial le) _ ((e i _ _).2 (rr i y)))]]
    refine bd _ _ _ (s.sub (.intro (IsCompact.add s (isCompact_box 0 (j ! : k))) fun y m => image_eq_zero_of_notMem_tsupport (f := f) fun h =>
      m ⟨_, h, _, Ad.sub_mem_box.2 ((e j _ _).2 (rr j y).symm), add_sub_cancel _ _⟩)) fun y => ?_
    by_cases a : y ∈ tsupport f
    · exact (norm_sub_rev _ _).trans_le (h y a _ ((e j _ _).2 (rr j y))).le
    by_cases b : r j y ∈ tsupport f
    · exact (h _ b _ ((e j _ _).2 (rr j y).symm)).le
    simp [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport b, pos.le]
  refine ⟨ν, ⟨fun f c s b h => le_of_tendsto' (cv f c s).norm fun j => bd j f b s h,
    fun f c s h => (Subring.isClosed_topologicalClosure _).mem_of_tendsto (cv f c s) (.of_forall fun j => ?_)⟩,
    fun B Q ν₁ c o h => lim _ _ (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_)⟩
  · obtain ⟨F, -, eq⟩ := step j _ s
    simp only [eq f subset_closure, map_sum, map_smul]
    exact (Witt p).sum_mem fun a _ => mul_mem (h a) (W j a)
  filter_upwards [h ε pos, eventually_forall_mem_box_of_isOpen c (P := fun _ y => y ∈ B) (o.preimage continuous_snd) fun _ => id] with j h sub
  obtain ⟨F, le, eq⟩ := step j _ c
  rw [show B.indicator (1 : (n → Af k) → ℂ_[p]) = B.indicator 1 ∘ r j from funext fun y =>
      indicator_const_eq_indicator_const ⟨fun m => sub _ m _ ((e j _ _).2 (rr j y)), fun m => sub _ m _ ((e j _ _).2 (rr j y).symm)⟩,
    eq _ support_indicator_subset, eq _ support_indicator_subset, mem_closedBall_iff_norm', map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos.le fun a m => by simpa [indicator_of_mem (le m)] using h a (le m)

end ArtinSoluble.Z.K.Katz
