import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ThinOrders
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorRules

noncomputable section
open Filter Topology Function Set

namespace ArtinSoluble.L.Vec.OverconvergentVectorExistence
open C.Rec Loc

theorem biUnion_induction_of_laminar {X : Type} {P : Set X → Prop} (h0 : P ∅) (add : ∀ A B, Disjoint A B → P A → P B → P (A ∪ B)) {ι : Type}
    {A : ι → Set X} (hA : ∀ i, P (A i)) (nest : ∀ i j, ∀ x ∈ A i, x ∈ A j → A i ⊆ A j ∨ A j ⊆ A i) (s : Finset ι) :
    P (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.strongInduction with | H s ih =>
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa
  obtain ⟨i, hi, min⟩ := s.exists_minimalFor A ne
  specialize ih _ (s.erase_ssubset hi)
  rw [← s.insert_erase hi, Finset.set_biUnion_insert]
  by_cases d : Disjoint (A i) (⋃ j ∈ s.erase i, A j)
  · exact add _ _ d (hA i) ih
  obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 d
  obtain ⟨j, hj, h2⟩ := mem_iUnion₂.1 h2
  rwa [union_eq_right.2 (subset_iUnion₂_of_subset j hj ((nest i j x h1 h2).elim id (min (s.mem_of_mem_erase hj))))]

theorem equivalence {G : Type} [Group G] (U : Subgroup (G × G)) {V : Set (G × G)} (h : ∀ u, u ∈ U ↔ (u.1, u.2⁻¹) ∈ V) :
    Equivalence fun k l : G × G => (k.1⁻¹ * l.1, l.2 * k.2⁻¹) ∈ V := by
  convert (QuotientGroup.leftRel U).iseqv.comap fun k : G × G => (k.1, k.2⁻¹) using 1
  ext k l; simp [onFun, QuotientGroup.leftRel_apply, h]

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

theorem cen_comm (z) (g : GL (Fin N) K) : Commute (cen N F z) g := Units.ext (Algebra.commutes (ofUnramifiedQuadraticIntegers F z) g.1)

def Invt {X : Type} (f : GG K N → X) : Prop := ∀ z (k : GG K N), f (cen N F z * k.1, cen N F z⁻¹ * k.2) = f k

structure Adm (W : Set (GG K N)) : Prop where
  clopen : IsClopen W
  sub : W ⊆ cpt K N ×ˢ cpt K N
  inv : Invt F (· ∈ W)

variable (K N) in
def compactSubgroupGL : Subgroup (GL (Fin N) K) :=
  (exists_subgroup_cpt (K := K) (N := N)).choose.copy (cpt K N) exists_subgroup_cpt.choose_spec.1.symm

theorem isCompact_sq : IsCompact (cpt K N ×ˢ cpt K N) := (exists_subgroup_cpt (K := K) (N := N)).elim fun _ h => h.2.2.prod h.2.2

theorem adm_sq (𝔉 : Frame N F) : Adm F (cpt K N ×ˢ cpt K N) := by
  obtain ⟨_, -, o, -⟩ := exists_subgroup_cpt (K := K) (N := N)
  obtain ⟨j, U, e, -, -, sub, h⟩ := 𝔉.eventually_subgroup.exists
  refine ⟨⟨isCompact_sq.isClosed, o.prod o⟩, subset_rfl, fun z k => ?_⟩
  have m (z) : cen N F z ∈ compactSubgroupGL K N := (prodMk_mem_set_prod_eq.mp (sub ((e _).1 (h z)))).1
  simp only [mem_prod, show cpt K N = compactSubgroupGL K N from rfl, SetLike.mem_coe, mul_mem_cancel_left (m _)]

theorem exists_nhds {g : GL (Fin N) K} {V} (h : V ∈ 𝓝 g) : ∃ U ⊆ V, IsOpen U ∧ IsCompact U ∧ g ∈ U := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : LocallyCompactSpace (Mat K N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → K))
  have : TotallyDisconnectedSpace (Mat K N) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → K))
  have : TotallyDisconnectedSpace (GL (Fin N) K) := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
    Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨C, h1, h2, c⟩ := local_compact_nhds h
  obtain ⟨U, cl, m, sub⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 h1
  exact ⟨U, sub.trans h2, cl.2, c.of_isClosed_subset cl.1 sub, m⟩

theorem continuous_scalar : Continuous fun z => algebraMap K (Mat K N) (ofUnramifiedQuadraticIntegers F z) :=
  (continuous_algebraMap K _).comp (continuous_subtype_val.subtype_mk _)

theorem eventually_sum_mem {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℚ_[p] V] (b : I → V) {B : Set V} (hB : B ∈ 𝓝 0) :
    ∀ᶠ c : ℚ_[p] in 𝓝 0, ∀ k ∈ (univ : Set (I → ℤ_[p])), ∑ i, (k i : ℚ_[p]) • c • b i ∈ B := by
  have v : Continuous fun x : ℤ_[p] => (x : ℚ_[p]) := continuous_subtype_val
  have c : Continuous fun x : ℚ_[p] × (I → ℤ_[p]) => ∑ i, (x.2 i : ℚ_[p]) • x.1 • b i :=
    continuous_finsetSum _ fun i _ => (v.comp ((continuous_apply i).comp continuous_snd)).smul (continuous_fst.smul continuous_const)
  exact isCompact_univ.eventually_forall_of_forall_eventually fun k _ => (c.tendsto' (0, k) 0 (by simp)).eventually_mem hB

theorem shrink (hp : 7 ≤ p) (hN : 0 < N) {O : Set (GG K N)} (o : IsOpen O) (h : ∀ z, (cen N F z, cen N F z⁻¹) ∈ O) :
    ∃ 𝔉 : Frame N F, ∀ᶠ j in atTop, 𝔉.U j ⊆ O := by
  have bad := (isCompact_sq.diff o).image (f := fun k : GG K N => (k.1.1, k.1.1 * k.2.1 - 1)) (by fun_prop)
  obtain ⟨V, hV, sep⟩ := compact_open_separated_add_right
    (isCompact_range ((continuous_scalar (N := N) F).prodMk (continuous_const (y := (0 : Mat K N))))) bad.isClosed.isOpen_compl (by
    rintro _ ⟨z, rfl⟩ ⟨⟨a, b⟩, ⟨c, n⟩, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have z1 : ‖z.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 (by
      have : ‖a.1.det‖ = 1 := c.1.2
      rwa [e1, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow] at this)
    obtain ⟨z, rfl⟩ : IsUnit z := .of_mul_eq_one ⟨z.1⁻¹, inv_mem z.2.1, by simp [z1]⟩
      (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one z1))))
    obtain rfl : a⁻¹ = b := inv_eq_of_mul_eq_one_right (Units.ext (sub_eq_zero.1 e2))
    obtain rfl : a = cen N F z := Units.ext e1
    exact n (map_inv (cen N F) z ▸ h z))
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨ε, ε0, hε⟩ := (Metric.nhds_basis_closedBall (x := (0 : Fin N → Fin N → K))).mem_iff.1 hA
  obtain ⟨𝔉, small⟩ := exists_frame F hp hN ε0
  have lim := eventually_sum_mem (p := p) 𝔉.b₀ hB
  refine ⟨𝔉, ?_⟩
  filter_upwards [𝔉.eventually_subgroup, (tendsto_id.const_mul_atTop' two_pos).eventually
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).eventually lim)] with j ⟨_, _, _, _, c, _⟩ hj k hk
  by_contra n
  have ⟨h1, _, y, hy⟩ := hk
  refine sep (add_mem_add (b := (∑ i ∈ .erase .univ 𝔉.o, IntermediateField.inclusion F.le (𝔉.co k.1.1 i) • 𝔉.B i, _))
    (mem_range_self (⟨(𝔉.co k.1.1 𝔉.o).1, (𝔉.co k.1.1 𝔉.o).2, h1 _⟩ : Z2 p)) (sub ⟨hε ?_, hj y trivial⟩))
    ⟨k, ⟨c hk, n⟩, Prod.ext ?_ (hy.symm.trans (zero_add _).symm)⟩
  · refine (mem_closedBall_zero_iff (E := Fin N → Fin N → K)).2
      ((pi_norm_le_iff_of_nonneg ε0.le).2 fun r => (pi_norm_le_iff_of_nonneg ε0.le).2 fun c => ?_)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε0.le fun i hi => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 i)).trans (small i (Finset.ne_of_mem_erase hi) r c)
  · refine (𝔉.sum_co k.1.1).symm.trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 𝔉.o), 𝔉.B_o, ← Algebra.algebraMap_eq_smul_one]; rfl

variable {F} {W : Set (GG K N)} {P : Set (GG K N) → Prop}

theorem antitone_U (𝔉 : Frame N F) : Antitone 𝔉.U := antitone_nat_of_succ_le fun j k ⟨h1, h2, y, hy⟩ =>
  ⟨h1, h2, fun i => y i * p ^ 2, .trans (Fintype.sum_congr _ _ fun i => by
    simp only [Frame.b, smul_smul]; exact congrArg (· • _) (by push_cast; ring)) hy⟩

theorem Adm.tile (hW : Adm F W) (hp : 7 ≤ p) (hN : 0 < N) (h0 : P ∅) (add : ∀ A B, Disjoint A B → P A → P B → P (A ∪ B))
    (h : ∀ (𝔉 : Frame N F), ∀ k ∈ W, ∀ᶠ j in atTop, P {l | (k.1⁻¹ * l.1, l.2 * k.2⁻¹) ∈ 𝔉.U j}) : P W := by
  have c := isCompact_sq.of_isClosed_subset hW.clopen.1 hW.sub
  obtain ⟨𝔉, ev⟩ := shrink F hp hN (O := {u | ∀ k ∈ W, (k.1 * u.1, u.2 * k.2) ∈ W})
    (isOpen_iff_mem_nhds.2 fun u hu => c.eventually_forall_of_forall_eventually fun k hk =>
      (Continuous.tendsto (by fun_prop) _).eventually_mem (hW.clopen.2.mem_nhds (hu k hk)))
    fun z k hk => by simpa only [(cen_comm F z k.1).eq] using (hW.inv z k).mpr hk
  choose j hP sub U e o _ using fun k : W => ((h 𝔉 k k.2).and (ev.and 𝔉.eventually_subgroup)).exists
  let R (j) (k l : GG K N) := (k.1⁻¹ * l.1, l.2 * k.2⁻¹) ∈ 𝔉.U j
  have eq (k) : Equivalence (R (j k)) := equivalence (U k) (e k)
  obtain ⟨s, hs⟩ := c.elim_finite_subcover (fun k : W => {l | R (j k) k l}) (fun k => (o k).preimage (by fun_prop))
    fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, (eq _).refl _⟩
  rw [hs.antisymm (iUnion₂_subset fun k _ l hl => by simpa using sub k hl k k.2)]
  have nest {a b : W} {x} (ha : R (j a) a x) (hb : R (j b) b x) (le : j b ≤ j a) (l) (hl : R (j a) a l) : R (j b) b l :=
    (eq b).trans hb (antitone_U 𝔉 le ((eq a).trans ((eq a).symm ha) hl))
  exact biUnion_induction_of_laminar h0 add hP (fun a b x ha hb => (le_total _ _).imp (nest ha hb) (nest hb ha)) s

variable (F) in
def around (k : GG K N) : Filter (Set (GG K N)) where
  sets := {P | ∃ V ∈ 𝓝 k, ∀ W, Adm F W → (∀ l ∈ W, ∃ z, (cen N F z * l.1, cen N F z⁻¹ * l.2) ∈ V) → W ∈ P}
  univ_sets := ⟨_, univ_mem, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨V, m, h⟩ s => ⟨V, m, fun W a b => s (h W a b)⟩
  inter_sets := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, inter_mem m m', fun W a b =>
    ⟨h W a fun l hl => (b l hl).imp fun _ => And.left, h' W a fun l hl => (b l hl).imp fun _ => And.right⟩⟩

theorem eventually_around {Q : GG K N → Prop} {k} (h : ∀ᶠ l in 𝓝 k, Q l) (inv : Invt F Q) :
    ∀ᶠ W in around F k, Adm F W ∧ ∀ l ∈ W, Q l :=
  ⟨_, h, fun _ a b => ⟨a, fun l hl => (b l hl).elim fun z => (inv z l).mp⟩⟩

theorem Adm.glue (hW : Adm F W) (h0 : P ∅) (add : ∀ A B, Disjoint A B → P A → P B → P (A ∪ B))
    (h : ∀ k, ∀ᶠ W in around F k, P W) : P W := by
  have loc (k) : ∃ V, IsClopen V ∧ Invt F (· ∈ V) ∧ k ∈ V ∧ ∀ W, Adm F W → W ⊆ V → P W := by
    obtain ⟨V, hV, h⟩ := h k
    obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.1 hV
    obtain ⟨A', sa, oa, ca, ma⟩ := exists_nhds hA
    obtain ⟨B', sb, ob, cb, mb⟩ := exists_nhds hB
    have c : Continuous (cen N F) := .units_map _ (continuous_scalar F)
    have cl := IsClopen.preimage ⟨(ca.prod cb).isClosed, oa.prod ob⟩
      (f := fun x : (Z2 p)ˣ × GG K N => (cen N F x.1 * x.2.1, cen N F x.1⁻¹ * x.2.2)) (by fun_prop)
    refine ⟨{l | ∃ z, cen N F z * l.1 ∈ A' ∧ cen N F z⁻¹ * l.2 ∈ B'}, ?_, fun z l => ?_, ⟨1, by simpa, by simpa⟩,
      fun W a b => h W a fun l hl => (b hl).imp fun z h => sub ⟨sa h.1, sb h.2⟩⟩
    · convert @id (IsClopen _) ⟨isClosedMap_snd_of_compactSpace _ cl.1, isOpenMap_snd _ cl.2⟩ using 1
      ext l; exact ⟨fun ⟨z, h⟩ => ⟨(z, l), h, rfl⟩, fun ⟨x, h, e⟩ => e ▸ ⟨x.1, h⟩⟩
    · exact propext ((Equiv.mulRight z).exists_congr fun y => by simp only [Equiv.coe_mulRight, mul_inv, map_mul, mul_assoc])
  choose V cl inv mem hV using loc
  obtain ⟨s, hs⟩ := isCompact_sq.elim_finite_subcover V (fun k => (cl k).2) fun k _ => mem_iUnion.2 ⟨k, mem k⟩
  replace hs := hW.sub.trans hs
  classical
  induction s using Finset.induction generalizing W with
  | empty => rwa [show W = ∅ by simpa using hs]
  | insert k s _ ih =>
    rw [← inter_union_diff W (V k)]
    exact add _ _ disjoint_inf_sdiff
      (hV k _ ⟨hW.1.inter (cl k), fun _ h => hW.2 h.1, fun z l => congrArg₂ And (hW.3 z l) (inv k z l)⟩ inter_subset_right)
      (ih ⟨hW.1.diff (cl k), fun _ h => hW.2 h.1, fun z l => congrArg₂ (· ∧ ¬ ·) (hW.3 z l) (inv k z l)⟩
        (diff_subset_iff.2 (by rwa [Finset.set_biUnion_insert] at hs)))

variable (𝒱 : Weight N) (C C' : 𝒱.End K ℂ_[p])

def cf : GL (Fin N) K → ℂ_[p] := coef 𝒱 fun _ => C

theorem matrixCoeff_add (g) : cf 𝒱 (C + C') g = cf 𝒱 C g + cf 𝒱 C' g := by simp only [cf, coef, add_mul, Matrix.trace_add]
theorem matrixCoeff_zero (g : GL (Fin N) K) : cf 𝒱 0 g = 0 := by simp only [cf, coef, zero_mul, Matrix.trace_zero]
theorem matrixCoeff_smul (c : ℂ_[p]) (g) : cf 𝒱 (c • C) g = c * cf 𝒱 C g := by
  simp only [cf, coef, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
theorem matrixCoeff_one_eq_trace : cf 𝒱 C 1 = C.trace := by simp only [cf, coef, inv_one, map_one, mul_one]
theorem continuous_matrixCoeff : Continuous (cf 𝒱 C) :=
  (continuous_const.mul ((𝒱.continuous_loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)).comp continuous_inv)).matrix_trace

theorem exists_matrixCoeff_translate (a b : GL (Fin N) K) : ∃ D, ∀ g, cf 𝒱 D g = cf 𝒱 C (a * g * b) :=
  ⟨𝒱.loc 1 a⁻¹ * C * 𝒱.loc 1 b⁻¹, fun g => by
    simp only [cf, coef, mul_inv_rev, map_mul, mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [mul_assoc]⟩

theorem cf_flat_mul_conj (C) (a b g : GL (Fin N) K) : cf (flat 𝒱) C (a * (g * b * g⁻¹)) = cf (flat 𝒱) C (a * b) := by
  have : Subsingleton (flat 𝒱).d := inferInstanceAs (Subsingleton Unit)
  have comm (A B : (flat 𝒱).End K ℂ_[p]) : A * B = B * A := by
    ext u v
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ u, Fintype.sum_subsingleton _ u, Subsingleton.elim v u, mul_comm]
  rw [cf, coef, coef, mul_inv_rev, conj_inv, map_mul, map_mul _ _ g⁻¹, comm _ ((flat 𝒱).loc 1 g⁻¹), ← map_mul,
    inv_mul_cancel_left, ← map_mul, mul_inv_rev]

variable (p) in
def unramifiedQuadraticSubfield : Subfield ℂ_[p] := (unramifiedQuadraticInclusion (p := p)).toRingHom.fieldRange

theorem isRat_iff : IsRat 𝒱 C ↔ ∀ g, cf 𝒱 C g ∈ unramifiedQuadraticSubfield p := Iff.rfl

theorem exists_value (g : GL (Fin N) K) {c} (h : c ∈ unramifiedQuadraticSubfield p) : ∃ C, IsRat 𝒱 C ∧ cf 𝒱 C g = c := by
  obtain ⟨D, hD⟩ := exists_matrixCoeff_translate 𝒱 (𝒱.loc 1 1) g⁻¹ 1
  have r (k) : cf 𝒱 D k ∈ unramifiedQuadraticSubfield p := hD k ▸ isRat_loc 𝒱 1 _
  have : Nonempty 𝒱.d := (ne_iff.1 𝒱.vec_ne).nonempty
  refine ⟨(c / cf 𝒱 D g) • D, ?_⟩
  simp only [isRat_iff, matrixCoeff_smul]
  exact ⟨fun k => mul_mem (div_mem h (r g)) (r k), div_mul_cancel₀ _ (by simp [hD, matrixCoeff_one_eq_trace])⟩

variable (K) in
def rat₂ : AddSubmonoid (GG K N → ℂ_[p]) :=
  .closure {f | ∃ g ∈ cpt K N, ∃ C, IsRat 𝒱 C ∧ f = fun k => cf 𝒱 C (k.1 * (g * k.2 * g⁻¹))}

variable {𝒱} {f : GG K N → ℂ_[p]} (F)

theorem cen_cancel (z) (a b : GL (Fin N) K) : cen N F z * a * (cen N F z⁻¹ * b) = a * b := by
  rw [cen_comm F z a, map_inv]; group

theorem conj_cen (z) (g b h : GL (Fin N) K) : g * (cen N F z * b) * h = cen N F z * (g * b * h) := by
  rw [← (cen_comm F z g).left_comm, mul_assoc]

theorem of_rat₂ (h : f ∈ rat₂ K 𝒱) : Invt F f ∧ ∀ k, f k ∈ unramifiedQuadraticSubfield p := by
  induction h using AddSubmonoid.closure_induction with
  | mem f h => obtain ⟨g, -, C, hC, rfl⟩ := h; exact ⟨fun z k => by simp only [conj_cen, cen_cancel], fun k => hC _⟩
  | zero => exact ⟨fun _ _ => rfl, fun _ => zero_mem _⟩
  | add _ _ _ _ a b => exact ⟨fun z k => congrArg₂ (· + ·) (a.1 z k) (b.1 z k), fun k => add_mem (a.2 k) (b.2 k)⟩

theorem rat₂_flat (h : f ∈ rat₂ K (flat 𝒱)) : ∃ C, f = fun k => cf (flat 𝒱) C (k.1 * k.2) := by
  induction h using AddSubmonoid.closure_induction with
  | mem f h => obtain ⟨g, -, C, -, rfl⟩ := h; exact ⟨C, by simp only [cf_flat_mul_conj]⟩
  | zero => exact ⟨0, by simp only [matrixCoeff_zero]; rfl⟩
  | add _ _ _ _ a b => obtain ⟨⟨A, rfl⟩, B, rfl⟩ := And.intro a b; exact ⟨A + B, by simp only [matrixCoeff_add]; rfl⟩

theorem exists_germ (hf : f ∈ coef₂ K 𝒱) (r : ∀ k, f k ∈ unramifiedQuadraticSubfield p) (k) : ∃ g ∈ rat₂ K 𝒱, ∀ᶠ l in 𝓝 k, g l = f l := by
  obtain ⟨A, B, ev⟩ : ∃ A B : GL (Fin N) K → 𝒱.End K ℂ_[p], ∀ᶠ l in 𝓝 k, f l = cf 𝒱 (A l.2) l.1 ∧ f l = cf 𝒱 (B l.1) l.2 := by
    clear r
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨Φ, Φ', h, h', rfl⟩ := h
      refine ⟨(coef 𝒱 Φ' · • Φ k.1), (coef 𝒱 Φ · • Φ' k.2), ((h.1.eventually_eq k.1).prod_nhds (h'.1.eventually_eq k.2)).mono fun l e => ?_⟩
      simp only [matrixCoeff_smul, ← e.1, ← e.2]; exact ⟨mul_comm _ _, rfl⟩
    | zero => exact ⟨0, 0, by simp [matrixCoeff_zero]⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨A, B, a⟩, A', B', b⟩ := And.intro a b
      exact ⟨A + A', B + B', (a.and b).mono fun l ⟨a, b⟩ => by simp only [Pi.add_apply, matrixCoeff_add, ← a.1, ← a.2, ← b.1, ← b.2, and_self]⟩
    | smul c _ _ a =>
      obtain ⟨A, B, a⟩ := a
      exact ⟨c • A, c • B, a.mono fun l a => by simp only [Pi.smul_apply, matrixCoeff_smul, ← a.1, ← a.2, smul_eq_mul, and_self]⟩
  have lag {k : GL (Fin N) K} {V} (h : V ∈ 𝓝 k) : ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (C : Fin n → 𝒱.End K ℂ_[p]),
      (∀ i, g i ∈ V ∧ IsRat 𝒱 (C i)) ∧ ∀ A l, cf 𝒱 A l = ∑ i, cf 𝒱 A (g i) * cf 𝒱 (C i) l := by
    obtain ⟨U, s, o, c, m⟩ := exists_nhds h
    obtain ⟨n, g, C, h1, -, -, h2⟩ := exists_lagrange 𝒱 o c ⟨_, m⟩
    refine ⟨n, g, C, fun i => ⟨s (h1 i).1, (h1 i).2⟩, fun A l => ?_⟩
    simp only [← matrixCoeff_smul]
    exact (congrArg (cf 𝒱 · l) (h2 A)).trans (map_sum (AddMonoidHom.mk' (cf 𝒱 · l) (matrixCoeff_add 𝒱 · · l)) _ _)
  obtain ⟨V, hV, V', hV', sub⟩ := mem_nhds_prod_iff.1 ev
  obtain ⟨n, g, C, h, e⟩ := lag hV
  obtain ⟨n', g', C', h', e'⟩ := lag hV'
  refine ⟨∑ i, ∑ j, fun l => cf 𝒱 (C i) l.1 * cf 𝒱 (f (g i, g' j) • C' j) l.2, sum_mem fun i _ => sum_mem fun j _ => ?_,
    eventually_of_mem (prod_mem_nhds hV hV') fun l hl => ?_⟩
  · obtain ⟨m, x, D, h1, h2⟩ := (h i).2.exists_conj ((isRat_iff 𝒱 (f (g i, g' j) • C' j)).2 fun l => by
      rw [matrixCoeff_smul]; exact mul_mem (r _) ((h' j).2 l))
    convert (rat₂ K 𝒱).sum_mem (t := .univ) fun a _ => AddSubmonoid.subset_closure ⟨_, (h1 a).1, _, (h1 a).2, rfl⟩ using 1
    ext l; rw [Finset.sum_apply]; exact h2 _ _
  · simp only [Finset.sum_apply, matrixCoeff_smul, ← Finset.mul_sum]
    rw [(sub hl).1, e]
    refine Fintype.sum_congr _ _ fun i => ?_
    have k := @sub (g i, l.2) ⟨(h i).1, hl.2⟩
    rw [mul_comm, ← k.1, k.2, e' (B _)]
    simp only [fun j => (@sub (g i, g' j) ⟨(h i).1, (h' j).1⟩).2]

end ArtinSoluble.L.Vec.OverconvergentVectorExistence
