import Gln.GaussianModel.ArthurParameters.SquareIntegrable.MeanSquare
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.VectorClasses
import Gln.GaussianModel.Ramanujan.Averaging.UnipotentFactors
import Gln.GaussianModel.Ramanujan.Cycles.ChangeOfCovering

noncomputable section

namespace ArthurParameters.Square

open RamanujanBound Variety MeasureTheory Filter Topology Finsupp Function Lift Colours
open scoped RealInnerProductSpace

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ Ω M M' α β : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ}
  {𝒞 : Colours Ω} [𝒞.Invariant Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {σ : Representation ℂ Γ M} {s : ℕ} {g : Fin s → P.G}

theorem integral_step {f : Ω → α} (s : 𝒞.IsStep f) {t : Finset α} (m : ∀ ω, f ω ∈ t) (u : α → ℝ) :
    ∫ ω, u (f ω) ∂𝒞.μ = ∑ a ∈ t, 𝒞.mass (s.colour {a}) * u a := by
  classical
  have := integral_finsetSum t fun a _ => integrable_step (IsStep.indicator (s.colour {a}) (u a))
  simp only [integral_indicator_const _ (𝒞.measurable _ (s.colour _).2)] at this
  simpa [Set.indicator_apply, m, mass] using this

def pair (ν : α → 𝒞 → ℝ) (f : Ω → α) (s : 𝒞.IsStep f) : ℝ := ∑ v ∈ s.finite.toFinset, ν v (s.colour {v})

theorem pair_comp {ν : α → 𝒞 → ℝ} (h : ∀ v, IsCharge (ν v)) {f : Ω → β} (s : 𝒞.IsStep f) (u : β → α) :
    pair ν _ (s.comp u) = pair (ν ∘ u) f s := by
  classical
  refine .trans (Finset.sum_congr rfl fun v _ => ?_) (Finset.sum_fiberwise_of_maps_to (g := u) (by simp) _)
  rw [show (s.comp u).colour {v} = s.colour (s.finite.toFinset.filter (u · = v)) from Subtype.ext (by ext; simp), ← (h v).sum_colour]
  exact Finset.sum_congr rfl (by simp +contextual)

theorem colour_shift {f : Ω → α} (s : 𝒞.IsStep f) {γ : Γ} (s' : 𝒞.IsStep fun ω => f (γ⁻¹ • ω)) (t) : s'.colour t = γ • s.colour t :=
  Subtype.ext (Set.preimage_smul_inv γ (f ⁻¹' t))

namespace Model
variable (Φ : Model 𝒞 σ)

theorem exists_eval {b S} (h : IsVectorClass π (𝒞 := 𝒞) b S) : ∃ φ : π.Test σ →+ ℝ, ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ m,
    φ (π.symbol σ x V m) = pair (fun v A => ⟪v, S x V A⟫) _ (Φ.step m) := by
  refine Test.exists_addHom (fun c => ⟨fun d o n => Finset.sum_eq_zero fun v _ => congrFun ((h.1 v).null d.1 o n) _, fun f g d o i e s =>
    (Finset.sum_congr rfl fun v _ => congrFun ((h.1 v).exact f g d.1 o i e s) _).trans Finset.sum_add_distrib, fun {x y V} d l o => ?_⟩) fun x z V o m n => ?_
  · simp only [d.2 y l, Φ.comm]
    exact Finset.sum_congr (Set.Finite.toFinset_inj.2 ((MulAction.surjective _).range_comp _)) fun v _ => by
      rw [colour_shift (Φ.step _)]; exact (h.1 v).spec _ d.1 l o
  · have e := pair_comp (ν := fun v A => ⟪v, S x V A⟫) (fun v _ _ => (h.1 v).sup z o) ((Φ.step m).pair (Φ.step n))
    simp only [map_add]
    exact (e fun v => v.1 + v.2).trans (.trans (by simp [pair, inner_add_left, Finset.sum_add_distrib]) congr($(e Prod.fst) + $(e Prod.snd)).symm)

theorem integral_inner (m : M) (c : Γ →₀ ℝ) {f : Ω → α} (s : 𝒞.IsStep f) (u : α → _) : ∫ ω, ⟪Φ.map (linearCombination ℝ (σ · m) c) ω, u (f ω)⟫ ∂𝒞.μ =
    ∑ v ∈ (Φ.step m).finite.toFinset, ∑ i ∈ s.finite.toFinset, overlap ((Φ.step m).colour {v}) c (s.colour {i}) * ⟪v, u i⟫ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b =>
    have this (m) := integrable_step ((Φ.step m).comp₂ s (⟪·, u ·⟫))
    simp only [map_add, Pi.add_apply, inner_add_left, integral_add (this _) (this _), a, b, add_mul, Finset.sum_add_distrib]
  | single γ r =>
    have s' := step_comap (Φ.step m) (preimage_smul_mem γ⁻¹)
    simp only [overlap, linearCombination_single, map_smul, Φ.comm, Pi.smul_apply, real_inner_smul_left, ← colour_shift _ s', smul_eq_mul, mul_assoc,
      mul_left_comm r]
    exact (integral_step (s'.pair s) (t := (Φ.step m).finite.toFinset ×ˢ s.finite.toFinset) (by simp) fun x => r * ⟪x.1, u x.2⟫).trans
      ((Finset.sum_product ..).trans (by simp only [inf_comm (s.colour _), ← Set.singleton_prod_singleton]; rfl))

end Model

omit [P.Projective] in
theorem abs_pair_le {N b S} (h : IsVectorClass π (𝒞 := 𝒞) (N := N) b S) {x} {V : P.Mod} (z : x ∈ π.Z) (o : V.Over x) {f} (s : 𝒞.IsStep f) {c}
    (l : ∀ ω, ‖f ω‖ ≤ c) : |pair (fun v A => ⟪v, S x V A⟫) f s| ≤ b x V * c := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure 𝒞.μ
  have pos := (norm_nonneg _).trans (l ω)
  grw [← h.bounded (fun v : s.finite.toFinset => s.colour {v.1}) z o fun _ _ n => disjoint_iff.2 (Subtype.ext (by ext; simp; grind))]
  rw [pair, ← Finset.sum_coe_sort, Finset.sum_mul]
  refine norm_sum_le_of_le (E := ℝ) _ fun ⟨v, m⟩ _ => ?_
  obtain ⟨ω, rfl⟩ := s.finite.mem_toFinset.1 m
  grw [norm_inner_le_norm, l, mul_comm]

variable (π σ) in
def sums (N : Submodule ℂ M) : AddSubgroup (π.Test σ) where
  carrier := {t | ∃ (κ : Type) (_ : Fintype κ) (x : κ → _) (V : κ → P.Mod) (m : κ → M), (∀ j, x j ∈ π.Z ∧ (V j).Over (x j) ∧ m j ∈ N) ∧
    ∑ j, π.symbol σ (x j) (V j) (m j) = t}
  zero_mem' := ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, by simp⟩
  add_mem' := fun ⟨κ, _, x, V, m, h, e⟩ ⟨κ', _, x', V', m', h', e'⟩ =>
    ⟨κ ⊕ κ', inferInstance, Sum.elim x x', Sum.elim V V', Sum.elim m m', Sum.rec h h', (Fintype.sum_sum_type _).trans congr($e + $e')⟩
  neg_mem' := fun ⟨κ, _, x, V, m, h, e⟩ => ⟨κ, ‹_›, x, V, -m, by simpa, by simpa⟩

omit [P.Projective] in
theorem symbol_mem {N : Submodule ℂ M} {x} {V : P.Mod} (z : x ∈ π.Z) (o : V.Over x) {m} (h : m ∈ N) : π.symbol σ x V m ∈ sums π σ N :=
  ⟨Unit, inferInstance, _, _, _, fun _ => ⟨z, o, h⟩, by simp⟩

theorem mem_sums_ker {ρ : Representation ℂ Γ M'} (q : M →ₗ[ℂ] M') (onto : Surjective q) (comm : ∀ γ m, q (σ γ m) = ρ γ (q m)) {t : π.Test σ}
    (h : Test.recolour (C' := π) (ρ' := ρ) ⟨fun _ => q.toAddMonoidHom, subset_rfl, fun _ _ _ => comm ..⟩ t = 0) : t ∈ sums π σ q.ker := by
  choose u hu using onto
  let Q := QuotientAddGroup.mk' (sums π σ q.ker)
  have key {x} {V : P.Mod} (z : x ∈ π.Z) (o : V.Over x) (m) : Q (π.symbol σ x V (u (q m))) = Q (π.symbol σ x V m) :=
    QuotientAddGroup.eq_iff_sub_mem.2 (by rw [← map_sub]; exact symbol_mem z o (by simp [hu]))
  obtain ⟨φ, e⟩ := Test.exists_addHom (C := π) (ρ := ρ) (l := fun x V m => Q (π.symbol σ x V (u m))) (fun c => ⟨fun _ _ n => by simp only [Covering.symbol_null n, map_zero],
    fun f g _ o i e s => by simp only [Covering.symbol_ext o ⟨f, g, i, e, s⟩, map_add], fun d l o => by
      rw [← Covering.symbol_spec d.1 l o, ← key d.1 (o.mono l) (σ _ _), comm, hu, ← d.2 _ l]⟩)
    fun x z V o m n => by simpa only [map_add, hu] using key z o (u m + u n)
  refine (QuotientAddGroup.eq_zero_iff _).1 (show Q t = 0 from .trans ?_ ((congrArg φ h).trans φ.map_zero))
  refine Test.symbol_induction (by simp) (fun _ _ a b => by simp only [map_add, a, b]) (fun x z V o m => ?_) t
  rw [Test.recolour_symbol _ z o, e x z V o]; exact (key z o m).symm

theorem twist_symbol {x} {V : P.Mod} (z : x ∈ π.Z) (o : V.Over x) (g m) : Test.twist g (π.symbol σ x V m) = π.symbol σ x (V.twist g) m := by
  rw [← Covering.of_spread z o, Test.twist_of (o.on_dom (Covering.mem_dom_spread z m)), Covering.of_spread z (o.twist g)]

variable (g) in
def twists (t : π.Test σ) : π.Test σ := ∑ J : Finset (Fin s), (-1 : ℂ) ^ J.card • Test.twist (∑ i ∈ J, g i) t

omit [P.Projective] in
theorem twists_eq (t : π.Test σ) : twists g t = ∑ J : Finset (Fin s), (-1 : ℤ) ^ J.card • Test.twist (∑ i ∈ J, g i) t := by
  simp [twists, ← Int.cast_smul_eq_zsmul ℂ]

theorem _root_.ArthurParameters.NearFibres.bound {I} (h : NearFibres π 𝒞 g I) {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → _} {V : κ → P.Mod} {y : κ' → _}
    {U : κ' → P.Mod} (hx : ∀ j, x j ∈ π.Z) (hV : ∀ j, (V j).Over (x j)) (hy : ∀ l, y l ∈ π.Z) (hU : ∀ l, (U l).Over (y l)) {m : κ → M} {r : κ' → M}
    (rel : ∑ l, π.symbol σ (y l) (U l) (r l) = twists g (∑ j, π.symbol σ (x j) (V j) (m j))) :
    ∃ K, ∀ δ > 0, ∃ W, Bound 𝒞 σ (∑ j, linearCombination ℝ (σ · (m j)) (I (x j) (V j))) m r (δ * K) W := by
  obtain ⟨b, h⟩ := h
  refine ⟨∑ j, b (x j) (V j), fun δ pos => ?_⟩
  obtain ⟨W, h⟩ := h δ pos
  refine ⟨W * ∑ l, b (y l) (U l), fun Φ c c' hc hc' => ?_⟩
  have t := Φ.step (∑ j, linearCombination ℝ (σ · (m j)) (I (x j) (V j)))
  let u (v : EuclideanSpace ℝ (Fin Φ.N)) := ‖v‖⁻¹ • v
  rw [mul_assoc, mul_assoc]
  refine le_of_eq_of_le ?_ (le_of_abs_le <| h (ι := t.finite.toFinset) (κ := Σ j, (Φ.step (m j)).finite.toFinset) (t.colour {·.1}) (u ·)
    (fun _ _ n => disjoint_iff.2 (Subtype.ext (by ext; simp [-map_sum]; grind))) (fun _ => by simpa [u, norm_smul] using inv_mul_le_one)
    (x ·.1) (V ·.1) (fun j => (Φ.step (m j.1)).colour {j.2.1}) (·.2) (fun _ => ⟨hx _, hV _⟩) _ _ fun S is => ⟨?_, ?_⟩)
  · have e (v) : ‖v‖ = ⟪v, u v⟫ := by simp [u, real_inner_smul_right, sq, ← mul_assoc]
    have := integral_finsetSum .univ fun j _ => integrable_step ((Φ.step (linearCombination ℝ (σ · (m j)) (I (x j) (V j)))).comp₂ t (⟪·, u ·⟫))
    simp only [← _root_.sum_inner, ← Finset.sum_apply, ← map_sum, ← e, Φ.integral_inner _ _ t] at this
    rw [this, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_coe_sort ..).symm.trans (Finset.sum_congr rfl fun _ _ => (Finset.sum_coe_sort ..).symm)
  · rw [Fintype.sum_sigma, Finset.sum_mul]
    exact norm_sum_le_of_le (E := ℝ) _ fun j _ => le_of_eq_of_le (by rw [pair, ← Finset.sum_coe_sort (Set.Finite.toFinset _)]; rfl)
      (abs_pair_le is (hx j) (hV j) (Φ.step _) (hc j))
  obtain ⟨φ, e⟩ := Φ.exists_eval is
  have := congrArg φ rel
  simp only [twists_eq, map_sum, map_zsmul, twist_symbol (hx _) (hV _), e _ (hy _) _ (hU _), e _ (hx _) _ ((hV _).twist _)] at this
  rw [Finset.sum_mul]
  refine le_of_eq_of_le (congrArg _ (.trans ?_ this.symm)) (norm_sum_le_of_le (E := ℝ) _ fun l _ => abs_pair_le is (hy l) (hU l) (Φ.step _) (hc' l))
  simp only [Fintype.sum_sigma, pair, ← Finset.sum_coe_sort (Set.Finite.toFinset _), zsmul_eq_mul]; push_cast; rfl

theorem _root_.ArthurParameters.NearFibres.dot_eq_zero [π.Smooth] [IsSymmetric 𝒞 Γ] {w z} (h : NearFibres π 𝒞 g (cross π w z)) (hw : IsWeight π.Z w) (hz : z ∈ π.Z)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ Γ H} (weak : WeaklyContained 𝒞 ρ) {ζ : π.Test ρ}
    (zero : twists g ζ = 0) : Average.dot π w z ρ ζ = 0 := by
  obtain ⟨M, _, _, σ, q, onto, comm, key⟩ : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (σ : Representation ℂ Γ M) (q : M →ₗ[ℂ] H), Surjective q ∧
      (∀ γ m, q (σ γ m) = ρ γ (q m)) ∧ ∀ {κ κ'} [Fintype κ] [Fintype κ'] {a} {m : κ → M} {r : κ' → M} {δ W}, Bound 𝒞 σ a m r δ W →
        ‖q a‖ ^ 2 ≤ 2 * δ ^ 2 * ∑ j, ‖q (m j)‖ ^ 2 + 2 * W ^ 2 * ∑ l, ‖q (r l)‖ ^ 2 :=
    ⟨_, _, _, free Γ H, row ρ id, fun v => ⟨single (1, v) 1, by simp⟩, fun γ m => by induction m using Finsupp.induction_linear <;> simp [*],
      fun b => b.weak weak id⟩
  obtain ⟨κ, _, x, V, v, o, rfl⟩ : ζ ∈ sums π ρ ⊤ := Test.symbol_induction (zero_mem _) (fun _ _ => add_mem) (fun _ z _ o _ => symbol_mem z o trivial) ζ
  choose m e using fun j => onto (v j)
  choose hx hV _ using o
  obtain ⟨κ', _, y, U, r, o, rel⟩ := mem_sums_ker q onto comm (t := twists g (∑ j, π.symbol σ (x j) (V j) (m j))) <| by
    rw [← zero]; simp only [twists_eq, map_sum, map_zsmul, Test.recolour_twist, Test.recolour_symbol _ (hx _) (hV _), ← e]; rfl
  choose hy hU hr using o
  obtain ⟨K, b⟩ := h.bound hx hV hy hU rel
  suffices ‖Average.dot π w z ρ (∑ j, π.symbol ρ (x j) (V j) (v j))‖ ^ 2 ≤ 0 by simpa [-map_sum] using this
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => 2 * (δ * K) ^ 2 * ∑ j, ‖v j‖ ^ 2) ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ pos => ?_)
  obtain ⟨W, b⟩ := b δ pos
  simpa [LinearMap.mem_ker.1 (hr _), Average.dot_symbol hz hw (hx _) (hV _), linearCombination_apply, Finsupp.sum, comm, e] using key b

end ArthurParameters.Square
