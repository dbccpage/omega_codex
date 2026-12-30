import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GenericCharacters.DualGraphNoCutVertex
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GenericCharacters.FoxCalculusOnCusps
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Function MulAction

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  {G : GraphOfGroups p P} {V : OpenNormalSubgroup P} {v : G.Vertex}

namespace Generic

theorem exists_flow {R B W : Type} [CommRing R] [Fintype B] [AddCommGroup W] [Module R W] {rev : B → B}
    (involutive : Involutive rev) {star : B → Prop} (origin : B → W) (no_loop : ∀ d, star d → ¬star (rev d))
    (no_cut : ∀ N : Submodule R W, (∀ d, ¬star d → ¬star (rev d) → origin d - origin (rev d) ∈ N) →
      ∃ w, ∀ d, star d → N.mkQ (origin d - origin (rev d)) = w)
    {a : B → R} (support : ∀ d, ¬star d → a d = 0) (sum : ∑ d, a d = 0) :
    ∃ m : B → R, (∀ d, m (rev d) = -m d) ∧ (∀ d, star d → m d = a d) ∧ ∑ d, m d • origin d = 0 := by
  let N := Submodule.span R ((fun d => origin d - origin (rev d)) '' {d | ¬star d ∧ ¬star (rev d)})
  obtain ⟨w, hw⟩ := no_cut N fun d h h' => Submodule.subset_span ⟨d, ⟨h, h'⟩, rfl⟩
  have mem : ∑ d, a d • (origin d - origin (rev d)) ∈ N := by
    rw [← N.ker_mkQ, LinearMap.mem_ker, map_sum, ← zero_smul R w, ← sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : star d
    · rw [map_smul, hw d h]
    · simp [support d h]
  obtain ⟨φ, away, eq⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 mem
  rw [Finsupp.mem_supported'] at away
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), eq_comm, ← sub_eq_zero] at eq
  refine ⟨fun d => a d - φ d - (a (rev d) - φ (rev d)), fun d => by simp [involutive d], fun d h => ?_, ?_⟩
  · simp [support _ (no_loop d h), away d (·.1 h), away (rev d) (·.2 ((involutive d).symm ▸ h))]
  have swap (f : B → R) : ∑ d, f (rev d) • origin d = ∑ d, f d • origin (rev d) :=
    Fintype.sum_bijective rev involutive.bijective _ _ fun d => by rw [involutive]
  simpa only [sub_smul, smul_sub, Finset.sum_sub_distrib, swap, sub_sub_sub_comm (∑ d, a d • origin d) (∑ d, φ d • origin d)]
    using eq

omit [CompactSpace P] in
theorem isBasePiece_smul {w : G.Vertex} (x : G.group w) (ξ : P ⧸ V.toSubgroup) : G.IsBasePiece V v w (x • ξ) ↔ G.IsBasePiece V v w ξ :=
  and_congr_right <| by
    rintro rfl
    rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]

open Classical in
omit [CompactSpace P] in
theorem exists_isBalanced [Fintype G.Edge] [Fintype (P ⧸ V.toSubgroup)] (h : G.IsDeepAt V v)
    {a : G.Edge × Bool → P ⧸ V.toSubgroup → ℤ_[p]} (support : ∀ b ξ, ¬G.IsBasePiece V v (G.vertex b) ξ → a b ξ = 0)
    (sum : ∑ b, ∑ ξ, a b ξ = 0) : ∃ m : G.Edge × Bool → P ⧸ V.toSubgroup → ℤ_[p],
      (∀ e ξ, m (e, true) (G.letter e • ξ) = -m (e, false) ξ) ∧ (∀ b ξ, G.IsBasePiece V v (G.vertex b) ξ → m b ξ = a b ξ) ∧
      ∀ w, IsBalanced (G.group w) fun b : {b // G.vertex b = w} => m b := by
  let rev (d : (G.Edge × Bool) × P ⧸ V.toSubgroup) :=
    ((d.1.1, !d.1.2), (bif d.1.2 then (G.letter d.1.1)⁻¹ else G.letter d.1.1) • d.2)
  have involutive : Involutive rev := by rintro ⟨⟨e, _ | _⟩, ξ⟩ <;> simp [rev]
  have no_loop : ∀ d, G.IsBasePiece V v (G.vertex d.1) d.2 → ¬G.IsBasePiece V v (G.vertex (rev d).1) (rev d).2 := by
    rintro ⟨⟨e, _ | _⟩, ξ⟩ h₁ h₂
    exacts [h.no_loop e ξ h₁ h₂, h.no_loop e _ h₂ (by simpa [rev] using h₁)]
  let origin (w ξ) (f : {f : G.Vertex → P ⧸ V.toSubgroup → ℤ_[p] // ∀ w (x : G.group w) ξ, f w (x • ξ) = f w ξ}) := f.1 w ξ
  have invariant (w) (x : G.group w) (ξ) : origin w (x • ξ) = origin w ξ := funext (·.2 w x ξ)
  obtain ⟨m, odd, eq, flow⟩ := exists_flow involutive (fun d => origin (G.vertex d.1) d.2) no_loop (fun N hN => by
    obtain ⟨w, hw⟩ := h.no_cut (fun w ξ => N.mkQ (origin w ξ)) (by simp only [invariant, implies_true])
      fun e ξ h₁ h₂ => (Submodule.Quotient.eq N).2 (hN ((e, false), ξ) h₁ h₂)
    refine ⟨N.mkQ (origin v 1) - w, fun d hd => ?_⟩
    obtain ⟨x, hx⟩ := mem_orbit_iff.1 hd.2
    rw [map_sub, hw _ _ (no_loop d hd), hd.1, ← hx, invariant])
    (a := uncurry a) (fun d => support d.1 d.2) ((Fintype.sum_prod_type _).trans sum)
  refine ⟨curry m, fun e ξ => odd ((e, false), ξ), fun b ξ => eq (b, ξ), fun w f hf => ?_⟩
  have := congrFun flow ⟨fun w' ξ => if w' = w then f ξ else 0, fun w' x ξ =>
    ite_congr rfl (by rintro rfl; exact hf x ξ) fun _ => rfl⟩
  rw [Finset.sum_apply, Fintype.sum_prod_type] at this
  rw [← Finset.sum_subtype {b | G.vertex b = w} (by simp) fun b => ∑ ξ, f ξ * curry m b ξ, Finset.sum_filter]
  simpa [origin, mul_comm] using this

theorem eventually_conj_ne_one {y : V.toSubgroup} {ε : V.toSubgroup →ₜ* Multiplicative ℤ_[p]} (hy : ε y ≠ 1) :
    ∀ᶠ t in generic p V.toSubgroup, ∀ γ : P, t (MulAut.conjNormal γ y) ≠ 1 := by
  have (γ : P) : ∀ᶠ t in generic p V.toSubgroup, t (MulAut.conjNormal γ y) ≠ 1 :=
    eventually_apply_ne_one ⟨ε.comp ⟨(MulAut.conjNormal γ⁻¹).toMonoidHom,
      ((IsTopologicalGroup.continuous_conj γ⁻¹).comp continuous_subtype_val).subtype_mk _⟩,
      show ε (MulAut.conjNormal γ⁻¹ (MulAut.conjNormal γ y)) ≠ 1 by simpa using hy⟩
  filter_upwards [eventually_all.2 fun ξ : P ⧸ V.toSubgroup => this ξ.out] with t ht γ
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup γ
  simpa [hu, MulAut.conjNormal_val] using ht γ

variable [TotallyDisconnectedSpace P]

theorem exists_extension (h : G.IsDeepAt V v) (ε : (G.level V v).toSubgroup →ₜ* Multiplicative ℤ_[p]) :
    ∃ η : V.toSubgroup →ₜ* Multiplicative ℤ_[p], ∀ x, η (G.piece V v 1 x) = ε x := by
  classical
  have := Fintype.ofFinite G.Vertex
  have := Fintype.ofFinite G.Edge
  have := Fintype.ofFinite (P ⧸ V.toSubgroup)
  have fixes (x : P) : x ∈ V.toSubgroup ↔ x • (1 : P ⧸ V.toSubgroup) = 1 := by
    rw [← QuotientGroup.eq_one_iff, ← mul_one (x : P ⧸ V.toSubgroup)]
    rfl
  obtain ⟨c₀, value, hc₀⟩ : ∃ c₀ : ∀ w, G.group w → P ⧸ V.toSubgroup → ℤ_[p], (∀ x, c₀ v x.1 1 = (ε x).toAdd) ∧
      ∀ w, IsCocycle (c₀ w) ∧ ∀ x ξ, ¬G.IsBasePiece V v w ξ → c₀ w x ξ = 0 := by
    obtain ⟨c, hc, value, support⟩ := exists_isCocycle (1 : P ⧸ V.toSubgroup) (K := (G.level V v).toSubgroup)
      (fixes ·.1) (φ := fun x => (ε x).toAdd) (map_continuous ε) (map_mul ε)
    refine ⟨Pi.single v c, by rwa [Pi.single_eq_same], fun w => ?_⟩
    obtain rfl | ne := eq_or_ne w v
    · rw [Pi.single_eq_same]
      exact ⟨hc, fun x ξ h => support x ξ (h ⟨rfl, ·⟩)⟩
    · rw [Pi.single_eq_of_ne ne]
      exact ⟨.zero, fun _ _ _ => rfl⟩
  obtain ⟨m, odd, base, balanced⟩ := exists_isBalanced h (a := fun b => c₀ _ ⟨_, G.gen_mem b⟩) (fun b => (hc₀ _).2 _) <| by
    rw [← Fintype.sum_fiberwise G.vertex]
    refine Finset.sum_eq_zero fun w _ => .trans (Fintype.sum_congr _ _ ?_)
      ((hc₀ w).1.isBalanced (G.isPuncturedGroup w) 1 fun _ _ => rfl)
    rintro ⟨b, rfl⟩
    simp
  choose c₁ hc₁ n hn using fun w => (balanced w).exists_isCocycle (G.isPuncturedGroup w)
  let c (w x ξ) := if G.IsBasePiece V v w ξ then c₀ w x ξ else c₁ w x ξ
  have hc (w) : IsCocycle (c w) := by
    refine ⟨continuous_pi fun ξ => .if_const _ (continuous_pi_iff.1 (hc₀ w).1.1 ξ) (continuous_pi_iff.1 (hc₁ w).1 ξ),
      fun x y ξ => ?_⟩
    simp only [c, isBasePiece_smul, (hc₀ w).1.2, (hc₁ w).2, ite_add_ite]
  have cusp (b) : ∃ s : P ⧸ V.toSubgroup → ℤ_[p], ∀ ξ, c _ ⟨_, G.gen_mem b⟩ ξ = m b ξ + (s (G.gen b • ξ) - s ξ) := by
    refine ⟨fun ξ => if G.IsBasePiece V v (G.vertex b) ξ then 0 else n _ ⟨b, rfl⟩ ξ, fun ξ => ?_⟩
    simp only [c, show G.IsBasePiece V v _ (G.gen b • ξ) ↔ _ from isBasePiece_smul ⟨_, G.gen_mem b⟩ ξ]
    split_ifs with hb
    exacts [by simp [base b ξ hb], hn _ ⟨b, rfl⟩ ξ]
  choose s hs using cusp
  obtain ⟨C, hC, eq⟩ := G.exists_isCocycle_of_coboundary (fun a => by simpa using (ProP.Generic.tendsto_pow p).mul_const a) hc
    fun e => ⟨fun ξ => s (e, false) ξ - m (e, false) ξ - s (e, true) (G.letter e • ξ), fun ξ => by
      have : G.gen (e, true) • G.letter e • G.gen (e, false) • ξ = G.letter e • ξ := by
        simp [eq_inv_of_mul_eq_one_right (G.relation e), mul_smul]
      rw [hs, hs, odd, this]
      ring⟩
  refine ⟨⟨.mk' (fun x => .ofAdd (C x 1)) fun x y => ?_, (continuous_pi_iff.1 hC.1 1).comp continuous_subtype_val⟩, fun x => ?_⟩
  · rw [Subgroup.coe_mul, hC.2, (fixes _).1 y.2, ofAdd_add]
  change C (1 * x.1.1 * 1⁻¹) 1 = (ε x).toAdd
  rw [one_mul, inv_one, mul_one, eq v x.1 1 ((fixes _).1 x.2), ← value]
  exact ite_eq_left ⟨rfl, mem_orbit_self _⟩

theorem eventually_piece_ne_one (h : G.IsDeepAt V v) {y : (G.level V v).toSubgroup}
    (hy : ∃ ε : _ →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) : ∀ᶠ t in generic p V.toSubgroup, ∀ γ, t (G.piece V v γ y) ≠ 1 := by
  obtain ⟨ε, hy⟩ := hy
  obtain ⟨η, hη⟩ := exists_extension h ε
  have (γ : P) : MulAut.conjNormal γ (G.piece V v 1 y) = G.piece V v γ y := Subtype.ext (by simp [GraphOfGroups.piece])
  simpa only [this] using eventually_conj_ne_one ((hη y).trans_ne hy)

variable (v) in
theorem tendsto_level : Tendsto (G.level · v) atBot atBot := tendsto_atBot.2 fun U => by
  obtain ⟨O, hO, eq⟩ := isOpen_induced_iff.1 U.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (eq.superset U.one_mem)
  exact (eventually_le_atBot N).mono fun V le x hx => eq.subset (hN (le hx))

end Generic

theorem generic_character_ramified_at_nodes_and_generic_on_pieces : GenericOnPieces p := by
  intro P _ _ _ _ _ G
  filter_upwards [G.eventually_isDeepAt, eventually_all.2 fun b => (Generic.tendsto_level (G.vertex b)).eventually
    ((G.isPuncturedGroup _).eventually_exists_padicCharacter ⟨b, rfl⟩)] with V deep cusps
  refine ⟨fun v => (deep v).ne_top, eventually_all.2 fun b => ?_, fun v S hS => ?_⟩
  · obtain ⟨x, n, ε, eq, ne⟩ := cusps b
    exact (Generic.eventually_piece_ne_one (deep _) ⟨ε, ne⟩).mono fun t ht γ =>
      ⟨_, n, congrArg (fun y : G.group _ => γ * y.1 * γ⁻¹) eq, ht γ⟩
  obtain ⟨T, hT, le⟩ := hasBasis_generic.mem_iff.1 hS
  filter_upwards [eventually_isOpen_ker,
    (eventually_all_finset T).2 fun y hy => Generic.eventually_piece_ne_one (deep v) (hT y hy)] with t ht ne γ
  have : Continuous (G.piece V v γ) :=
    ((IsTopologicalGroup.continuous_conj γ).comp continuous_subtype_val.subtype_val).subtype_mk _
  exact le ⟨ht.preimage this, fun y hy => ne y hy γ⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
