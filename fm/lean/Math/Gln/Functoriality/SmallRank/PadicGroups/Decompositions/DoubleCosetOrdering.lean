import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.Main
import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.SubgroupHaarMeasures
section
open Set Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] {P Q : Subgroup G}
theorem mem_doubleCoset_iff_exists_mul {w g : G} : g ∈ (P : Set G) * {w} * (Q : Set G) ↔ ∃ a ∈ P, ∃ b ∈ Q, g = a * w * b := by
  constructor
  · rintro ⟨_, ⟨a, ha, w', hw', rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, by rw [show w' = w from hw']⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact mul_mem_mul (mul_mem_mul ha rfl) hb
theorem open_cell (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G)) (S : Finset G) {O : Set G}
    (hO : IsOpen O) (st : ∀ p ∈ P, ∀ q ∈ Q, ∀ g ∈ O, p * g * q ∈ O) (ne : Oᶜ.Nonempty)
    (cov : ∀ g ∉ O, ∃ s ∈ S, g ∈ (P : Set G) * {s} * (Q : Set G)) :
    ∃ s ∈ S, s ∉ O ∧ IsOpen (O ∪ (P : Set G) * {s} * (Q : Set G)) := by
  have : LocallyCompactSpace (Oᶜ : Set G) := hO.isClosed_compl.locallyCompactSpace
  have := ne.to_subtype
  let K := compactCovering G
  have hK : ∀ n, IsCompact (K n) := isCompact_compactCovering G
  obtain ⟨⟨n, s⟩, z0, hz0⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : ℕ × S => (Subtype.val ⁻¹' ((K x.1 ∩ P) * {x.2.1} * (K x.1 ∩ Q)) : Set (Oᶜ : Set G)))
    (fun x => ((((hK _).inter_right hP).mul isCompact_singleton).mul
      ((hK _).inter_right hQ)).isClosed.preimage continuous_subtype_val) (by
      refine eq_univ_of_forall fun z => ?_
      obtain ⟨s, hs, h⟩ := cov z.1 z.2
      obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset_iff_exists_mul.1 h
      obtain ⟨i, hi⟩ := exists_mem_compactCovering a
      obtain ⟨j, hj⟩ := exists_mem_compactCovering b
      refine mem_iUnion.2 ⟨(max i j, ⟨s, hs⟩), ?_⟩
      show z.1 ∈ (K (max i j) ∩ P) * {s} * (K (max i j) ∩ Q)
      rw [e]
      exact mul_mem_mul (mul_mem_mul ⟨compactCovering_subset G (le_max_left _ _) hi, ha⟩ rfl)
        ⟨compactCovering_subset G (le_max_right _ _) hj, hb⟩)
  have sub : (K n ∩ P) * {s.1} * (K n ∩ Q) ⊆ (P : Set G) * {s.1} * (Q : Set G) :=
    mul_subset_mul (mul_subset_mul_right inter_subset_right) inter_subset_right
  obtain ⟨a0, ha0, b0, hb0, e0⟩ := mem_doubleCoset_iff_exists_mul.1 (sub (interior_subset hz0 : z0 ∈ _))
  rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap, mem_comap] at hz0
  obtain ⟨U, hU, hUS⟩ := hz0
  refine ⟨s, s.2, fun h => z0.2 (e0 ▸ st _ ha0 _ hb0 _ h), isOpen_iff_mem_nhds.2 ?_⟩
  rintro z (hz | hz)
  · exact mem_of_superset (hO.mem_nhds hz) subset_union_left
  obtain ⟨a1, ha1, b1, hb1, e1⟩ := mem_doubleCoset_iff_exists_mul.1 hz
  let φ : G → G := fun g => a0 * a1⁻¹ * g * (b1⁻¹ * b0)
  have hφ : Continuous φ := by fun_prop
  have hφz : φ z = z0.1 := by simp only [φ]; rw [e0, e1]; group
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (hφz ▸ hU)] with g hg
  have e : g = (a0 * a1⁻¹)⁻¹ * φ g * (b1⁻¹ * b0)⁻¹ := by simp only [φ]; group
  have m1 := P.inv_mem (P.mul_mem ha0 (P.inv_mem ha1))
  have m2 := Q.inv_mem (Q.mul_mem (Q.inv_mem hb1) hb0)
  by_cases h : φ g ∈ O
  · exact .inl (e ▸ st _ m1 _ m2 _ h)
  · obtain ⟨a, ha, b, hb, e'⟩ := mem_doubleCoset_iff_exists_mul.1 (sub (hUS (show (⟨φ g, h⟩ : (Oᶜ : Set G)) ∈ _ from hg)))
    exact .inr (mem_doubleCoset_iff_exists_mul.2 ⟨_, P.mul_mem m1 ha, _, Q.mul_mem hb m2, by
      rw [e, show φ g = a * s * b from e']; group⟩)
theorem order_cells (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G)) (S : Finset G) : ∀ O : Set G,
    IsOpen O → (∀ p ∈ P, ∀ q ∈ Q, ∀ g ∈ O, p * g * q ∈ O) →
    (∀ g ∉ O, ∃ s ∈ S, g ∈ (P : Set G) * {s} * (Q : Set G)) → ∃ (N : ℕ) (w : Fin N → G),
      (∀ j, w j ∈ S ∧ w j ∉ O) ∧ (∀ i j, i ≠ j → w i ∉ (P : Set G) * {w j} * (Q : Set G)) ∧
      (∀ g ∉ O, ∃ j, g ∈ (P : Set G) * {w j} * (Q : Set G)) ∧
      ∀ j : ℕ, IsOpen (O ∪ ⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, (P : Set G) * {w i} * (Q : Set G)) := by
  classical
  induction S using Finset.strongInduction with | H S ih => ?_
  intro O hO st cov
  rcases Oᶜ.eq_empty_or_nonempty with e | ne
  · exact ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun g hg => (e ▸ hg : g ∈ (∅ : Set G)).elim,
      fun j => by simpa using hO⟩
  obtain ⟨s, hs, h0, op⟩ := open_cell hP hQ S hO st ne cov
  obtain ⟨N, w, a, b, c, d⟩ := ih (S.erase s) (Finset.erase_ssubset hs) _ op (by
      rintro p hp q hq g (h | h)
      · exact .inl (st p hp q hq g h)
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset_iff_exists_mul.1 h
        exact .inr (mem_doubleCoset_iff_exists_mul.2 ⟨_, P.mul_mem hp hx, _, Q.mul_mem hy hq, by group⟩))
    fun g hg => by
      obtain ⟨t, ht, h⟩ := cov g fun h => hg (.inl h)
      exact ⟨t, Finset.mem_erase.2 ⟨fun e => hg (.inr (e ▸ h)), ht⟩, h⟩
  refine ⟨N + 1, Fin.cons s w, fun j => ?_, fun i j => ?_, fun g hg => ?_, fun j => ?_⟩
  · refine Fin.cases ⟨hs, h0⟩ (fun j => ⟨Finset.mem_of_mem_erase (a j).1, fun h => (a j).2 (.inl h)⟩) j
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro _ h
      obtain ⟨x, hx, y, hy, e⟩ := mem_doubleCoset_iff_exists_mul.1 h
      simp only [Fin.cons_zero, Fin.cons_succ] at e
      exact (a j).2 (.inr (mem_doubleCoset_iff_exists_mul.2 ⟨_, P.inv_mem hx, _, Q.inv_mem hy, by rw [e]; group⟩))
    · exact fun _ h => (a i).2 (.inr h)
    · exact fun h => b i j fun e => h (by rw [e])
  · by_cases h : g ∈ (P : Set G) * {s} * (Q : Set G)
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := c g fun k => k.elim hg h
      exact ⟨j.succ, hj⟩
  · rcases j with _ | j
    · simpa using hO
    · convert d j using 1
      ext x; simp [Fin.exists_fin_succ, or_assoc]
end WhittakerFunctionals
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] (μ : Measure G) [μ.IsHaarMeasure]
theorem quad' {M : Type} {φ : G → M} (hφ : IsLocallyConstant φ) {h : G → ℂ} (hl : IsLocallyConstant h)
    (hc : HasCompactSupport h) : ∃ (s : Finset (ℂ × M)) (r : ℂ × M → G) (c : ℂ × M → ℂ),
      ∀ L : M → ℂ, ∫ x, h x * L (φ x) ∂μ = ∑ m ∈ s, c m * L (φ (r m)) := by
  obtain ⟨s, r, c, -, e⟩ := quad _ (hl.prodMk hφ) μ _ hc
  refine ⟨s, r, fun m => c m * h (r m), fun L => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport h) fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]]
  simpa [mul_assoc] using e fun m => m.1 * L m.2
theorem int_cs {h f : G → ℂ} (hl : Continuous h) (hc : HasCompactSupport h) (hf : Continuous f) :
    Integrable (fun x => h x * f x) μ := (hl.mul hf).integrable_of_hasCompactSupport hc.mul_right
theorem hasCompactSupport_translate {ε : G → ℂ} (h : HasCompactSupport ε) (y : G) : HasCompactSupport (rt y ε) :=
  h.comp_homeomorph (Homeomorph.mulRight y)
theorem conv_fin [μ.IsMulRightInvariant] {ε h : G → ℂ} (h1 : FSmooth ε) (h2 : HasCompactSupport ε)
    (hl : IsLocallyConstant h) (hc : HasCompactSupport h) :
    ∃ h' ∈ Submodule.span ℂ (range fun y => rt y ε), ∀ f : G → ℂ, Continuous f →
      ∫ x, h' x * f x ∂μ = ∫ x, ε x * ∫ y, h y * f (x * y) ∂μ ∂μ := by
  obtain ⟨s, r, c, e⟩ := quad' μ ((isLocallyConstant_rt_of_fSmooth h1).comp_continuous continuous_inv) hl hc
  refine ⟨∑ m ∈ s, c m • rt (r m)⁻¹ ε, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl⟩), fun f hf => ?_⟩
  have c1 := h1.isLocallyConstant.continuous
  have c2 := hl.continuous
  calc _ = ∑ m ∈ s, c m * ∫ x, rt (r m)⁻¹ ε x * f x ∂μ := by
        simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_finsetSum _ fun m _ => (int_cs μ (h1.rt _).isLocallyConstant.continuous
          (hasCompactSupport_translate h2 _) hf).const_mul _]
        simp only [integral_const_mul]
    _ = ∫ y, h y * ∫ x, ε (x * y⁻¹) * f x ∂μ ∂μ := (e fun m => ∫ x, m x * f x ∂μ).symm
    _ = ∫ y, ∫ x, h y * (ε x * f (x * y)) ∂μ ∂μ := by
        congr 1; ext y
        rw [integral_const_mul, ← integral_mul_right_eq_self _ y]; simp
    _ = ∫ x, ∫ y, h y * (ε x * f (x * y)) ∂μ ∂μ := by
        refine integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
          (HasCompactSupport.intro (hc.prod h2) fun p hp => ?_)
        by_contra k
        simp only [Function.uncurry, mul_eq_zero, not_or] at k
        exact hp ⟨subset_tsupport _ k.1, subset_tsupport _ k.2.1⟩
    _ = _ := by congr 1; ext x; rw [← integral_const_mul]; simp only [mul_left_comm]
theorem smooth_lc {π : Representation ℂ G V} (h : Smooth π) (a : V) : IsLocallyConstant fun g => π g a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : G => x⁻¹ * y := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((h a).mem_nhds (by simp))] with y hy
  conv_rhs => rw [← show π (x⁻¹ * y) a = a from hy, ← Module.End.mul_apply, ← map_mul]
  simp
open Classical in
def cf (π : Representation ℂ G V) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (G0 : Subgroup G) (b a : V) (g : G) : ℂ :=
  if g ∈ G0 then starRingEnd ℂ (ip b (π g a)) else 0
variable {π : Representation ℂ G V} {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {G0 J : Subgroup G}
theorem fSmooth_coefficient (hs : Smooth π) (h0 : IsOpen (G0 : Set G)) (b a) : FSmooth (cf π ip G0 b a) := by
  refine smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [(hs a).mem_nhds (show π 1 a = a by simp), h0.mem_nhds G0.one_mem] with j h1 h2
  ext g
  have := G0.mul_mem_cancel_right (x := j) (y := g) h2
  simp only [rt, cf, map_mul, Module.End.mul_apply, show π j a = a from h1]
  by_cases k : g ∈ G0
  · rw [if_pos k, if_pos (this.2 k)]
  · rw [if_neg k, if_neg (mt this.1 k)]
theorem exists_eps (hs : Smooth π) (h0 : IsOpen (G0 : Set G)) (hJ : J ≤ G0)
    (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y)
    (cs : ∀ b a, HasCompactSupport (cf π ip G0 b a))
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : ∀ x, (∀ j ∈ J, π j x = x) → x ∈ W) :
    ∃ ε ∈ Submodule.span ℂ {c | ∃ b a, c = cf π ip G0 b a}, ∀ x, (∀ j ∈ J, π j x = x) →
      ∀ ℓ : V →ₗ[ℂ] ℂ, ∫ g, ε g * ℓ (π g x) ∂μ = ℓ x := by
  classical
  let X : Submodule ℂ V := ⨅ j : J, LinearMap.eqLocus (π j) 1
  have hX : ∀ x, x ∈ X ↔ ∀ j ∈ J, π j x = x := fun x => by simp [X]
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le fun x hx => hW x ((hX x).1 hx)
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional X).2 this
  have bX : ∀ b : S, b.1 ∈ X := fun b => hS ▸ Submodule.subset_span b.2
  let C : S × S → G → ℂ := fun p => cf π ip G0 p.1 p.2
  have lc : ∀ a : S × S → ℂ, IsLocallyConstant (∑ p, a p • C p) := fun a =>
    (smoothFunction_finset_sum _ _ fun p _ => (fSmooth_coefficient hs h0 _ _).smul _).isLocallyConstant
  have hc : ∀ a : S × S → ℂ, HasCompactSupport (∑ p, a p • C p) := fun a =>
    Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero
      fun p _ => (cs _ _).smul_left
  have it : ∀ (a : S × S → ℂ) (ℓ : V →ₗ[ℂ] ℂ) x, Integrable (fun g => (∑ p, a p • C p) g * ℓ (π g x)) μ :=
    fun a ℓ x => int_cs μ (lc a).continuous (hc a) (lc_cont (smooth_lc hs x) ℓ)
  let T : (S × S → ℂ) →ₗ[ℂ] (S × S → ℂ) :=
    { toFun := fun a q => ∫ g, (∑ p, a p • C p) g * ip q.1 (π g q.2) ∂μ
      map_add' := fun a a' => funext fun q => by
        rw [Pi.add_apply, ← integral_add (it a _ _) (it a' _ _)]
        simp [add_smul, Finset.sum_add_distrib, add_mul]
      map_smul' := fun c a => funext fun q => by
        simp [← integral_const_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc] }
  obtain ⟨a, ha⟩ : (fun q : S × S => ip q.1 q.2) ∈ LinearMap.range T := by
    by_contra k
    obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem k inferInstance
    let a : S × S → ℂ := fun p => starRingEnd ℂ (φ (Pi.single p 1))
    have eφ : ∀ x, φ x = ∑ p, x p * starRingEnd ℂ (a p) := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [a]
    have z : φ (T a) = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) (LinearMap.mem_range_self T a)
      rwa [h2, Submodule.mem_bot] at this
    have z' : ∫ g, ‖(∑ p, a p • C p) g‖ ^ 2 ∂μ = 0 := by
      rw [eφ] at z
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, ← integral_mul_const] at z
      rw [← integral_finsetSum _ fun q _ => (it a _ _).mul_const _] at z
      rw [← Complex.ofReal_eq_zero, ← z, ← integral_complex_ofReal]
      congr 1; ext g
      simp only [mul_assoc, ← Finset.mul_sum]
      by_cases m : g ∈ G0
      · rw [show ∑ q : S × S, ip q.1 (π g q.2) * starRingEnd ℂ (a q) = starRingEnd ℂ ((∑ p, a p • C p) g) by
          simp [C, cf, m, mul_comm], Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [C, cf, m]
    have c1 : Continuous fun g => ‖(∑ p, a p • C p) g‖ ^ 2 := (lc a).continuous.norm.pow 2
    rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (c1.integrable_of_hasCompactSupport
      ((hc a).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))), c1.ae_eq_iff_eq μ continuous_zero] at z'
    have := congrFun z' 1
    refine h1 ?_
    rw [eφ, ← map_eq_zero (starRingEnd ℂ)]
    simpa [C, cf, mul_comm] using this
  have key : ∀ b : S, ∀ ℓ : V →ₗ[ℂ] ℂ, ∫ g, (∑ p, a p • C p) g * ℓ (π g b) ∂μ = ℓ b := fun b => by
    obtain ⟨s, r, c, e⟩ := quad' μ (smooth_lc hs b.1) (lc a) (hc a)
    have e' : ∀ ℓ : V →ₗ[ℂ] ℂ, ∫ g, (∑ p, a p • C p) g * ℓ (π g b) ∂μ = ℓ (∑ m ∈ s, c m • π (r m) b) :=
      fun ℓ => by rw [e]; simp
    generalize ∑ m ∈ s, c m • π (r m) b = u at e'
    have uX : u ∈ X := (hX u).2 fun j hj => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by
      rw [map_sub, ← e', ← integral_mul_left_eq_self _ j, sub_eq_zero]
      refine (e' (ℓ ∘ₗ π j)).symm.trans ?_
      congr 1; ext g
      have : ∀ p, C p (j * g) = C p g := fun p => by
        simp only [C, cf, G0.mul_mem_cancel_left (hJ hj), map_mul, Module.End.mul_apply]
        rw [← inv j p.1 (π g p.2), (hX _).1 (bX _) j hj]
      simp [this])
    have : u - b = 0 := by
      by_contra k
      have h1 : ∀ x ∈ X, ip x (u - b) = 0 := fun x hx => by
        rw [← hS] at hx
        induction hx using Submodule.span_induction with
        | mem x hx => rw [map_sub, ← e', sub_eq_zero]; exact congrFun ha (⟨x, hx⟩, b)
        | zero => simp
        | add x y _ _ a b => rw [map_add, LinearMap.add_apply, a, b, add_zero]
        | smul c x _ a => rw [map_smulₛₗ, LinearMap.smul_apply, a, smul_zero]
      have := pos _ k
      rw [h1 _ (X.sub_mem uX (bX b))] at this; simp at this
    intro ℓ; rw [e', sub_eq_zero.1 this]
  refine ⟨∑ p, a p • C p, Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, _, rfl⟩), fun x hx ℓ => ?_⟩
  rw [← hX, ← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact key ⟨x, hx⟩ ℓ
  | zero => simp
  | add x y _ _ a' b => rw [map_add ℓ, ← a', ← b, ← integral_add (it _ _ _) (it _ _ _)]; simp [mul_add]
  | smul c x _ a' => rw [map_smul ℓ, ← a', smul_eq_mul, ← integral_const_mul]; simp [mul_left_comm]
end WhittakerFunctionals
end
end
