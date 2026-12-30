import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.ScalarDeterminant

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem e1_fix (a : Qb p) : ∀ᶠ s in nearOneFilter₂ X, X.res s a = a :=
  ⟨{X.c a}, Set.finite_singleton _, fun s m => X.c.injective ((c_res_eq_apply_c s a).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl))⟩
theorem e1_root (k : ℕ) : ∀ᶠ s in nearOneFilter₂ X, ∀ z : ℂ_[p], z ^ p ^ k = 1 → X.res s • z = z := (e1_fix (X.ζ k)).mono fun s e z hz => by
  obtain ⟨a, rfl, ha⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one k z hz
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, rfl⟩ := (X.ep k).1.eq_pow_of_pow_eq_one ha
  rw [padicAbsGalois_smul_coe, map_pow, e]
theorem e1_U (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {R : X.Au → Prop} (h : ∀ᶠ s in nearOneFilter₂ X, R s) : ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, ∃ s, R s ∧ X.res s = σ := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  exact ⟨U, fun σ m => let ⟨s, a, _, b⟩ := hU σ m; ⟨s, h s a, b⟩⟩
theorem e1_app {b : ℂ_[p]} (b0 : b ≠ 0) : ∃ a : Qb p, a ≠ 0 ∧ ‖b / a - 1‖ ≤ (p : ℝ)⁻¹ := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have c : ContinuousAt (fun z => ‖b / z - 1‖) b := ((continuousAt_const.div continuousAt_id b0).sub continuousAt_const).norm
  obtain ⟨a, a1, a2⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).mem_nhds
    ((eventually_ne_nhds b0).and (c.tendsto.eventually_le_const (u := (p : ℝ)⁻¹) (by rwa [div_self b0, sub_self, norm_zero])))
  exact ⟨a, fun z => a1 (by rw [z]; rfl), a2⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (A : Cu X Q)
theorem form_of_linear_combination_cocycles (co : RestrictionCompositionFormRules) (hp : p ≠ 2) (N : OpenSubgroup Q) {I : Type} [Fintype I] {e : I → Q → ℂ_[p]} (h : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (e i)) (a : I → ℂ_[p]) :
    A.bz 1 (fun u => ∑ i, a i * e i u) = ∑ i, a i • A.bz 1 (e i) := by
  classical
  have C := (co p X hp _ _ _ Q _ A.mp N).2
  have : ∀ s : Finset I, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (∑ i ∈ s, a i • e i) ∧ A.bz 1 (∑ i ∈ s, a i • e i) = ∑ i ∈ s, a i • A.bz 1 (e i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨d1_zero _, by simpa using (C 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)⟩
    | insert i s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, ← ih.2]; exact ⟨d1_lin _ (h i) ih.1, (C 1 _ (h i)).2.1 _ _ ih.1⟩
  rw [← (this _).2]
  congr 1
  funext u
  simp
theorem exists_weighted_cocycle_basis_form_kernel (co : RestrictionCompositionFormRules) (zz : InfiniteZerosVanishing) (we : WeightsZeroAndOne₂) (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) (N : OpenNormalSubgroup Q) : ∃ (I : Type) (_ : Fintype I) (e : I → Q → ℂ_[p]) (w : I → ℕ),
    (∀ i, w i ≤ 1 ∧ A.HasWeight₂ N.toSubgroup (w i) (e i)) ∧ (∀ a : I → ℂ_[p], (∀ u ∈ N, ∑ i, a i * e i u = 0) → a = 0) ∧
    (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c → ∃ a : I → ℂ_[p], ∀ u ∈ N, c u = ∑ i, a i * e i u) ∧ ∀ a : I → ℂ_[p], A.bz 1 (fun u => ∑ i, a i * e i u) = 0 ↔ ∀ i, w i = 1 → a i = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, u⟩ := we p X hp Q A tg N
  have W : ∀ i, Sum.elim (fun _ => 0) (fun _ => 1) i ≤ 1 ∧ A.HasWeight₂ N.toSubgroup (Sum.elim (fun _ => 0) (fun _ => 1) i) (Sum.elim e l i) := by
    rintro (i | i)
    exacts [⟨zero_le_one, (he i).1⟩, ⟨le_rfl, (hl i).1⟩]
  refine ⟨Fin m ⊕ Fin n, inferInstance, Sum.elim e l, _, W, fun a h => ?_, fun c z => ?_, fun a => ?_⟩
  · have := (u 0 (d1_zero _)).unique (y₁ := (a ∘ .inl, a ∘ .inr)) (y₂ := 0) (fun v hv => by simpa using (h v hv).symm) (by simp)
    funext i
    rcases i with i | i
    exacts [congrFun (congrArg Prod.fst this) i, congrFun (congrArg Prod.snd this) i]
  · obtain ⟨a, h, -⟩ := u c z
    exact ⟨Sum.elim a.1 a.2, fun v hv => by simpa using h v hv⟩
  · rw [form_of_linear_combination_cocycles A co hp N.toOpenSubgroup fun i => (W i).2.1]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fun i => (he i).2, smul_zero, Finset.sum_const_zero, zero_add, Sum.forall, zero_ne_one, false_imp_iff, implies_true, true_and, true_imp_iff]
    refine ⟨fun h => congrFun (e1_ev hp zz A.mp.rc.1 A.mp.rc.2.1 li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) (a ∘ .inr) fun V => ?_), fun h => by simp [h]⟩
    simpa [fun i => (hl i).2 V] using congrFun h V
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem e1_k {O N : Subgroup Q} {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {κ : MulAut Q} (k : Continuous κ) (h : ∀ u, u⁻¹ * κ u ∈ N) (e : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) : E1k O ψ κ :=
  ⟨k, fun u hu => by
    rw [← mul_inv_cancel_left u (κ u), (z.2.2.2 _ hu _ (e _ (h u)).1).1, (e _ (h u)).2]
    exact ⟨mul_mem hu (e _ (h u)).1, mul_one _⟩⟩
theorem e1_wt (tt : TT) (co : RestrictionCompositionFormRules) (zz : InfiniteZerosVanishing) (we : WeightsZeroAndOne₂) (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} (h : E1c p O x) {ψ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {j : ℕ}
    (o : ∀ u ∈ O, ψ u ^ p ^ j = 1) {u₀ : Q} (m : u₀ ∈ O) (ne : ψ u₀ ≠ 1) {k : X.Au → MulAut Q} (hk : ∀ N : OpenSubgroup Q, ∀ᶠ s in nearOneFilter₂ X, A.IsCompatibleAutomorphismPair s (k s) ∧ ∀ u, u⁻¹ * k s u ∈ N) :
    ∃ β : ℂ_[p], ∀ᶠ s in nearOneFilter₂ X, ∀ e : ℤ_[p], ‖e‖ < 1 → exp (zC p e) = e1χ (X.res s) →
      padicLogNearOne (cocycleActionMatrix₂ O x ψ u₀ (k s)).det = (r + 1 - Module.finrank ℂ_[p] (A.Fi O x ψ) : ℂ_[p]) * zC p e - (X.res s • β - β) := by
  obtain ⟨N, hN⟩ := d1_ker ⟨O, h.1.1⟩ z o
  obtain ⟨I, _, e, w, W, ind, sp, bz⟩ := exists_weighted_cocycle_basis_form_kernel A co zz we hp tg N
  have le : N.toSubgroup ≤ O := fun u hu => (hN u hu).1
  have zn : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := fun c y => d1_mono le y fun u hu => (hN u hu).2.symm
  choose g hg using fun b => sp _ (zn _ (e1_y h z b).1)
  have rp : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ u ∈ N, c u = ∑ i, ((g · i) ⬝ᵥ (c ∘ x)) * e i u := fun c y u hu => by
    simp only [e1_rep h y u (le hu), hg _ u hu, dotProduct, Finset.mul_sum, Finset.sum_mul, Function.comp]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have r0 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (basisCocycle O x ψ · u₀) ⬝ᵥ (c ∘ x) = c u₀ := fun c y => by rw [e1_rep h y _ m, dotProduct_comm]; rfl
  let f : Option I → Fin (r + 1) → ℂ_[p] := fun i => i.elim (basisCocycle O x ψ · u₀) fun i => (g · i)
  let w' : Option I → ℕ := fun i => i.elim 0 w
  have eq : ∀ᶠ s in nearOneFilter₂ X, ∀ i, (X.res s • f i) ᵥ* cocycleActionMatrix₂ O x ψ u₀ (k s) = e1χ (X.res s) ^ w' i • f i := by
    filter_upwards [hk N.toOpenSubgroup, e1_root j, (eventually_all (l := nearOneFilter₂ X)).2 fun i => (W i).2.2] with s ⟨ga, n⟩ fx wt i
    have K := e1_k z ga.1 n hN
    have fi : ∀ u ∈ O, ψ u = X.res s • ψ u := fun u hu => (fx _ (o u hu)).symm
    funext b
    have T := isCocycle_normalisedCocycleAction (u₀ := u₀) (e1_y h z b).1 K
    rcases i with _ | i
    · rw [show X.res s • f none = f none from funext fun a => (basisCocycle_galois_smul h _ z fi a _ m).symm]
      refine (r0 _ T).trans ?_
      simp only [normalisedCocycleAction, f, w', div_mul_cancel₀ _ (sub_ne_zero.2 ne)]
      simp
    · have T' := e1_gal (X.res s)⁻¹ T fun u hu => eq_inv_smul_iff.2 (fi u hu).symm
      have := congrFun (ind (fun i => (g · i) ⬝ᵥ (((X.res s)⁻¹ • normalisedCocycleAction ψ (basisCocycle O x ψ b) u₀ (k s)) ∘ x) - (X.res s)⁻¹ • (e1χ (X.res s) ^ w i * g b i)) fun u hu => ?_) i
      · refine .trans ?_ (eq_inv_smul_iff.1 (sub_eq_zero.1 this))
        show _ = galoisExtendCompletion _ _
        simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
        exact Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) rfl (smul_inv_smul (X.res s) (_ : ℂ_[p])).symm
      · simp only [sub_mul, Finset.sum_sub_distrib, ← rp _ T' u hu, sub_eq_zero, Pi.smul_apply]
        refine inv_smul_eq_iff.2 ?_
        show _ = galoisExtendCompletion _ _
        rw [normalisedCocycleAction, (hN u hu).2, sub_self, mul_zero, add_zero, hg b _ (mul_inv_cancel_left u (k s u) ▸ mul_mem hu (n u)), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, show ∀ y : ℂ_[p], galoisExtendCompletion (X.res s) ((X.res s)⁻¹ • y) = y from smul_inv_smul (X.res s), wt i _ ga u hu, mul_left_comm, mul_assoc]
        rfl
  obtain ⟨U, hU⟩ := e1_U hp A.mp.rc.1 eq
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨b, n, b0, d, q⟩ := e1_lin tt hp f w' (by rintro (_ | i); exacts [zero_le_one, (W i).1]) (fun v hv => by
      obtain ⟨y1, y2⟩ := h.2 ψ v z
      rw [← y2] at hv ⊢
      exact funext fun a => e1_inj y1 N.toSubgroup (fun u hu => (rp _ y1 u hu).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hv (some i)) _)) m ne
        ((r0 _ y1).symm.trans (hv none)) _ (generator_mem_of_isFreeProPOn h.1 a))
    U (fun σ hσ => let ⟨s, a, b⟩ := hU σ hσ; ⟨_, b ▸ a⟩) (A.Fi O x ψ) fun v => by
      have t : ∀ v, A.bz ψ (ec O x ψ v) = 0 ↔ ∀ i, w' i = 1 → f i ⬝ᵥ v = 0 := fun v => by
        obtain ⟨y1, y2⟩ := h.2 ψ v z
        rw [Cu.bz, ((co p X hp _ _ _ Q _ A.mp N.toOpenSubgroup).2 ψ _ (d1_mono le y1 fun _ _ => rfl)).1 1 _ (fun u hu => (hN u hu).2) (rp _ y1), y2]
        exact (bz _).trans ⟨fun a => by rintro (_ | i); exacts [nofun, a i], fun a i => a (some i)⟩
      refine ⟨fun hv i hi => ?_, fun hv => Submodule.subset_span ((t v).2 hv)⟩
      induction hv using Submodule.span_induction with
      | mem v hv => exact (t v).1 hv i hi
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]
      | smul _ _ _ a => simp [a]
  obtain ⟨a, a0, ha⟩ := e1_app b0
  refine ⟨padicLogNearOne (b / a), (eq.and (e1_fix a)).mono fun s ⟨s1, s2⟩ e e1 e2 => (padicLogNearOne_wt hp a0 ha s2 e1 e2 (q _ _ s1)).trans ?_⟩
  rw [show (r + 1 : ℂ_[p]) = Module.finrank ℂ_[p] (A.Fi O x ψ) + n by exact_mod_cast d.symm, add_sub_cancel_left]
end ProPGrothendieck.HyperbolicCurves
