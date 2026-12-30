import Gln.GaussianModel.AllRanks.Chain.Blocks.Haar
import Gln.GaussianModel.AllRanks.Chain.ClosedSubgroupLines

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Matrix Module

variable {ι : Type} [Fintype ι] {H : Submodule ℚ (ι → 𝔸)} {μ : Measure (ι → 𝔸)} {u : Euc ι} {y : ι → 𝔸f} {z : ι → 𝔸}

def realPart (H : Submodule ℚ (ι → 𝔸)) : Submodule ℝ (Euc ι) where
  carrier := {u | ∀ a : ℝ, vec (a • u) 0 ∈ H}
  zero_mem' := by simp
  add_mem' h k a := by simpa [← vec_add] using H.add_mem (h a) (k a)
  smul_mem' b _ h a := by rw [smul_smul]; exact h _

theorem mem_realPart (c : IsClosed (H : Set (ι → 𝔸))) : u ∈ realPart H ↔ vec u 0 ∈ H :=
  ⟨fun h => by simpa using h 1, fun h a => Rat.denseRange_cast.induction_on (p := fun a : ℝ => vec (a • u) 0 ∈ H) a (c.preimage (by fun_prop))
    fun q => by simpa [← vec_smul, Rat.cast_smul_eq_qsmul] using H.smul_mem q h⟩

theorem exists_real_mem (c : IsClosed (H : Set (ι → 𝔸))) {W} (h : IsCompl (realPart H) W) (m : z ∈ H) :
    ∃ x ∈ H, real x ∈ W ∧ finite x = finite z := by
  obtain ⟨u, w, a, b, e⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.codisjoint (real z)
  exact ⟨z - vec u 0, H.sub_mem m ((mem_realPart c).1 a), by simpa [← e], by simp⟩

theorem eventually_mem_realPart (c : IsClosed (H : Set (ι → 𝔸))) (q : ℚ) : ∀ᶠ R in 𝓝 0, ∀ z ∈ H, z ∈ box R q → real z ∈ realPart H := by
  set V := realPart H
  obtain ⟨ε, p, h⟩ := exists_real_gap (H := H.toAddSubgroup ⊓ Vᗮ.toAddSubgroup.comap real.toAddMonoidHom) (c.inter (V.isClosed_orthogonal.preimage continuous_real))
    (fun ⟨u, n, m⟩ => n (Submodule.disjoint_def.1 V.orthogonal_disjoint u (fun a => (m a).1) (by simpa using (m 1).2))) q
  refine (eventually_lt_nhds p).mono fun R l z m b => ?_
  have e : real (z - vec (V.starProjection (real z)) 0) = Vᗮ.starProjection (real z) := by simp
  have := h _ ⟨H.sub_mem m ((mem_realPart c).1 (V.starProjection_apply_mem (real z))), V.sub_starProjection_mem_orthogonal (real z)⟩ (by simpa using b.2)
    (by grw [e, Submodule.norm_starProjection_apply_le, b.1]; exact l)
  rw [map_sub, sub_eq_zero] at this
  exact V.starProjection_eq_self_iff.1 this.symm

theorem isHaar_map {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : F →ₗ[ℝ] Euc ι) (i : Function.Injective A) : IsHaar A.range.toAddSubgroup (volume.map A) :=
  have e := A.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 i)
  IsHaar.map (H := ⊤) ⟨isClosed_univ, inferInstance, NeZero.ne _, by simp, fun _ _ => map_add_left_eq_self ..⟩ A.toAddMonoidHom e.continuous e.isClosed_range
    (by ext; simp) fun _ k => ⟨_, e.isCompact_preimage k, fun _ _ => id⟩

def sheet (H : Submodule ℚ (ι → 𝔸)) : AddSubgroup (ι → 𝔸) := (realPart H).toAddSubgroup.comap real.toAddMonoidHom ⊓ (lattice ι 1).comap finite.toAddMonoidHom

theorem IsHaar.map_real (h : IsHaar H.toAddSubgroup μ) : IsHaar (realPart H).toAddSubgroup ((μ.restrict (sheet H)).map real) := by
  have c := (realPart H).closed_of_finiteDimensional
  obtain ⟨R, p, s⟩ := (eventually_mem_realPart h.isClosed 1).exists_gt
  have pos : 0 < μ (sheet H) := (h.pos (zero_mem _) (box_mem_nhds p one_ne_zero)).trans_le (measure_mono_ae (h.ae_mem.mono fun z m b => ⟨s z m b, b.2⟩))
  refine (h.restrict (O := sheet H) ((c.preimage continuous_real).inter (isCompact_lattice.isClosed.preimage continuous_finite))
    pos.ne').map real.toAddMonoidHom
    continuous_real c (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun _ m => m.2.1) fun u m => ⟨vec u 0, ⟨(mem_realPart h.isClosed).1 m, m, (lattice ι 1).zero_mem⟩, rfl⟩)
    fun K k => ?_
  obtain ⟨R, b⟩ := k.isBounded.exists_norm_le
  exact ⟨_, isCompact_box R 1, fun z m a => ⟨b _ a, m.2.2⟩⟩

theorem IsHaar.exists_measure_box (h : IsHaar H.toAddSubgroup μ) :
    ∃ c ≠ 0, c ≠ ⊤ ∧ ∀ᶠ R in 𝓝 0, 0 ≤ R → μ (box R 1) = c * .ofReal (R ^ finrank ℝ (realPart H)) := by
  set V := realPart H
  obtain ⟨c, p, e⟩ := h.map_real.exists_eq_smul (ν := volume.map V.subtype) (by simpa only [V.range_subtype] using isHaar_map V.subtype V.injective_subtype)
  refine ⟨.ofReal c * volume (Metric.ball (0 : V) 1), mul_ne_zero (by positivity) (Metric.measure_ball_pos _ _ one_pos).ne', by finiteness,
    (eventually_mem_realPart h.isClosed 1).mono fun R s r => ?_⟩
  have := congrArg (· (Metric.closedBall 0 R)) e
  simp only [Measure.smul_apply, Measure.map_apply continuous_real.measurable measurableSet_closedBall,
    Measure.map_apply (f := V.subtype) measurable_subtype_coe measurableSet_closedBall, Measure.restrict_apply (continuous_real.measurable measurableSet_closedBall)] at this
  rw [mul_right_comm, mul_assoc, ← Measure.addHaar_closedBall _ 0 r]
  refine .trans (measure_congr (h.ae_mem.mono fun z m => propext ?_)) this
  exact ⟨fun b => ⟨mem_closedBall_zero_iff.2 b.1, s z m b, b.2⟩, fun b => ⟨mem_closedBall_zero_iff.1 b.1, b.2.2⟩⟩

theorem IsHaar.eq_zero_of_prime (h : IsHaar H.toAddSubgroup μ) {m : ℝ} (e : ∀ k : ℕ, k ≠ 0 → μ = ENNReal.ofReal (k ^ m) • μ.map ((k : ℚ) • ·)) {p : ℕ}
    (pp : p.Prime) (no : ∀ y ∈ lattice ι 1, vec 0 y ∈ H → y ∈ lattice ι p) : m = finrank ℝ (realPart H) ∧ ∀ y, vec 0 y ∈ H → y = 0 := by
  have := h.finite
  obtain ⟨c, c0, ct, vol⟩ := h.exists_measure_box
  set d := finrank ℝ (realPart H)
  have key {k : ℕ} (n : k ≠ 0) : ∃ R > 0, (∀ z ∈ H, z ∈ box R 1 → real z ∈ realPart H) ∧ (μ (box R k) = μ (box R 1) ↔ (k : ℝ) ^ m = k ^ d) := by
    obtain ⟨R, r, a, b, s⟩ := (vol.and (((continuous_const_mul (k : ℝ)).tendsto' 0 0 (mul_zero _)).eventually (vol.and (eventually_mem_realPart h.isClosed 1)))).exists_gt
    refine ⟨k * R, by positivity, s, ?_⟩
    have : ((k : ℚ) • ·) ⁻¹' box (ι := ι) (k * R) k = box R 1 := by
      ext z
      simp only [box, mem_preimage, mem_ofPred, map_smul, smul_mem_lattice_iff (Nat.cast_ne_zero.2 n), ← Rat.cast_smul_eq_qsmul ℝ _ (real z)]
      simp [norm_smul, n, Nat.pos_of_ne_zero n]
    rw [b (by positivity), e k n, Measure.smul_apply, Measure.map_apply (continuous_const_smul _).measurable (isCompact_box ..).measurableSet, this, a r.le, smul_eq_mul,
      mul_left_comm, ENNReal.mul_right_inj c0 ct, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), mul_pow,
      mul_left_inj' (by positivity)]
  obtain rfl : m = d := by
    obtain ⟨R, r, s, i⟩ := key pp.ne_zero
    rw [← Real.rpow_natCast, Real.rpow_right_inj (mod_cast pp.pos) (mod_cast pp.ne_one)] at i
    refine i.1 (measure_congr (h.ae_mem.mono fun z m => propext ⟨fun b => ⟨b.1, lattice_le_one b.2⟩, fun b => ⟨b.1, no _ b.2 ?_⟩⟩))
    simpa only [← vec_sub, sub_self, sub_zero] using H.sub_mem (x := vec (real z) (𝔸.finite z)) m ((mem_realPart h.isClosed).1 (s z m b))
  refine ⟨rfl, fun y m => ?_⟩
  obtain ⟨D, n, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice y)).exists
  have l : (D : ℚ) • y ∈ lattice ι 1 := by simpa [n] using smul_mem_lattice D l
  refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n : (D : ℚ) ≠ 0)).1 (funext fun i => eq_zero_of_multiples fun k n => mem_lattice.1 ?_ i)
  obtain ⟨R, r, -, i⟩ := key n
  have a := ae_eq_of_subset_of_measure_ge (s := box R k) (t := box R 1) (fun _ b => ⟨b.1, lattice_le_one b.2⟩) (i.2 (by simp)).ge
    (isCompact_box ..).nullMeasurableSet (isCompact_box ..).measure_ne_top
  refine h.mem_of_ae (U := {z | ‖real z‖ < R ∧ 𝔸.finite z ∈ lattice ι 1 → 𝔸.finite z ∈ lattice ι k}) (u := vec 0 ((D : ℚ) • y))
    (isClosed_imp ((isOpen_lt (by fun_prop) continuous_const).and ((isOpen_lattice one_ne_zero).preimage continuous_finite))
    (isCompact_lattice.isClosed.preimage continuous_finite)) (a.mono fun z e b => (e.mpr ⟨b.1.le, b.2⟩).2) ?_ ⟨by simpa, l⟩
  simpa only [← 𝔸.vec_smul, smul_zero, Submodule.mem_toAddSubgroup] using H.smul_mem (D : ℚ) m

theorem hasLineAt_of_notMem {n p : ℕ} {H : Submodule ℚ (Fin n → 𝔸)} (c : IsClosed (H : Set (Fin n → 𝔸))) (pp : p.Prime) {y} (l : y ∈ lattice _ 1)
    (m : vec 0 y ∈ H) (no : y ∉ lattice _ p) : HasLineAt p H.toAddSubgroup := by
  have mem {y} (m : vec 0 y ∈ H) (q : ℚ) : vec 0 (q • y) ∈ H := by simpa only [← vec_smul, smul_zero] using H.smul_mem q m
  have mul (d : ℕ) : (d : ℚ) • y ∈ lattice _ d := by simpa using smul_mem_lattice d l
  let S (d : {d // ¬p ∣ d}) := ((lattice (Fin n) d.1 : Set (Fin n → 𝔸f)) ∩ vec 0 ⁻¹' H) \ lattice (Fin n) p
  have k (d) : IsCompact (S d) := (isCompact_lattice.inter_right (c.preimage (by fun_prop))).diff (isOpen_lattice (mod_cast pp.ne_zero))
  have : Inhabited {d // ¬p ∣ d} := ⟨1, pp.not_dvd_one⟩
  obtain ⟨x, i⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S (fun a b => ⟨⟨a * b, pp.not_dvd_mul a.2 b.2⟩,
    fun _ m => ⟨⟨lattice_le_of_dvd (dvd_mul_right ..) m.1.1, m.1.2⟩, m.2⟩, fun _ m => ⟨⟨lattice_le_of_dvd (dvd_mul_left ..) m.1.1, m.1.2⟩, m.2⟩⟩)
    (fun d => ⟨_, ⟨mul d, mem m _⟩, fun a => no <| by
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (pp.coprime_iff_not_dvd.2 d.2)
      have := add_mem (zsmul_mem (mul p) u) (zsmul_mem (SetLike.mem_coe.1 a) v)
      rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e, one_smul] at this⟩) k fun d => (k d).isClosed
  rw [mem_iInter] at i
  exact (hasLineAt_iff pp).2 ⟨x, fun d a => (i ⟨d, a⟩).1.1, (i default).2, fun a => denseRange_algebraMap.induction_on (p := fun a : 𝔸f => vec 0 (a • x) ∈ H) a
    (c.preimage (by fun_prop)) fun q => by rw [algebraMap_smul]; exact mem (i default).1.2 q⟩

theorem exists_integral_basis (c : IsClosed (H : Set (ι → 𝔸))) (no : ∀ y, vec 0 y ∈ H → y = 0) {W} (h : Disjoint (realPart H) W) :
    ∃ (j : ℕ) (e : Fin j → ι → 𝔸), (∀ i, e i ∈ H ∧ real (e i) ∈ W ∧ finite (e i) ∈ lattice ι 1) ∧ LinearIndependent ℝ (fun i => real (e i)) ∧
      ∀ z ∈ H, real z ∈ W → finite z ∈ lattice ι 1 → ∃ m : Fin j → ℤ, ∑ i, m i • e i = z := by
  let Λ := H.toAddSubgroup ⊓ (W.toAddSubgroup.comap real.toAddMonoidHom ⊓ (lattice ι 1).comap finite.toAddMonoidHom)
  let L := (Λ.map real.toAddMonoidHom).toIntSubmodule
  obtain ⟨R, p, s⟩ := (eventually_mem_realPart c 1).exists_gt
  have d : DiscreteTopology L := .of_forall_le_norm p fun ⟨_, z, m, rfl⟩ n => le_of_not_ge fun l =>
    n (Subtype.ext (Submodule.disjoint_def.1 h _ (s z m.1 ⟨l, m.2.2⟩) m.2.1))
  let b := finBasis ℤ L
  have this (i) : ∃ e ∈ Λ, real e = b i := (b i).2
  choose e m r using this
  have sp : Submodule.span ℤ (range fun i => (b i).1) = L := by
    simpa only [Submodule.map_span, ← range_comp', Submodule.map_subtype_top, L.subtype_apply] using congrArg (Submodule.map L.subtype) b.span_eq
  refine ⟨_, e, m, ?_, fun z a w l => ⟨b.repr ⟨_, z, ⟨a, w, l⟩, rfl⟩, ?_⟩⟩
  · simp only [r]
    rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete (by rwa [sp]), Set.finrank, sp, Fintype.card_fin]
  have := congrArg L.subtype (b.sum_repr ⟨_, z, ⟨a, w, l⟩, rfl⟩)
  generalize b.repr _ = v at this
  have q : real (∑ i, v i • e i - z) = 0 := by rw [map_sub, sub_eq_zero, map_sum]; simpa only [map_sum, map_zsmul, r] using! this
  exact sub_eq_zero.1 (ext_parts q (no _ (q ▸ H.sub_mem (sum_mem fun i _ => zsmul_mem (K := H) (m i).1 _) a)))

theorem exists_left_inverse {j : ℕ} (g : Matrix ι (Fin j) Zhat) (h : ∀ t, g.map Zhat.subtype *ᵥ ratToFinite t ∈ lattice ι 1 → ∃ m : Fin j → ℤ, t = fun i => (m i : ℚ)) :
    ∃ k : Matrix (Fin j) ι Zhat, k * g = 1 := by
  classical
  suffices ∀ v : Fin j → ℤ, (fun i => (v i : 𝔸f)) ∈ (· ᵥ* g.map Zhat.subtype) '' lattice ι 1 by
    choose w m e using this
    refine ⟨.of fun i a => ⟨_, mem_lattice_one.1 (m (Pi.single i 1)) a⟩, ?_⟩
    ext i k
    simpa [mul_apply, vecMul, dotProduct, Pi.single_apply, one_apply, eq_comm, apply_ite Subtype.val] using congrFun (e (Pi.single i 1)) k
  refine fun v => (isCompact_lattice.image (continuous_id.matrix_vecMul continuous_const)).isClosed.closure_subset (mem_closure_iff_nhds_zero.2 fun U o => ?_)
  obtain ⟨N, n, s⟩ := (divisible_ne_zero.and (eventually_lattice_subset o)).exists
  have this (a i) : ∃ m : ℤ, (g a i).1 - m ∈ multiples N := by simpa using exists_int_sub_mem (mem_multiples_one.2 (g a i).2) n
  choose A near using this
  let R := (Fintype.linearCombination ℤ A).range ⊔ ((N : ℤ) • LinearMap.id).range
  suffices v ∈ R by
    obtain ⟨_, ⟨w, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
    refine ⟨_, ⟨fun a => w a, mem_lattice_one.2 fun _ => intCast_mem .., rfl⟩, s _ (mem_lattice.2 fun i => ?_)⟩
    convert sub_mem (sum_mem (t := .univ) fun a _ => zsmul_mem (near a i) (w a)) (algebraMap_mem_multiples.2 ⟨x i, rfl⟩) using 1
    simp [vecMul, dotProduct, Fintype.linearCombination_apply, mul_sub, sub_sub]
  by_contra no
  obtain ⟨χ, ne⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := R.mkQ v) (by simpa using no)
  choose t e using fun i => QuotientAddGroup.mk_surjective (χ (R.mkQ (Pi.single i 1)))
  have key (w) : χ (R.mkQ w) = 0 ↔ ∃ m : ℤ, m = ∑ i, w i * t i := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_zsmul, ← e, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
    rw [QuotientAddGroup.eq_zero_iff]; simp [AddSubgroup.mem_zmultiples_iff]
  have int {w} (m : w ∈ R) := (key w).1 (by rw [R.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).2 m, map_zero])
  obtain ⟨m, rfl⟩ := h t <| mem_lattice_one.2 fun a => by
    have x := algebraMap_mem_Zhat.2 (int (w := A a) (Submodule.mem_sup_left ⟨Pi.single a 1, by simp⟩))
    have y (i) : t i • ((g a i).1 - A a i) ∈ Zhat := by
      obtain ⟨m, e⟩ := int (Submodule.mem_sup_right ⟨Pi.single i 1, rfl⟩)
      exact mem_multiples_one.1 (multiples_le m (by simp [e, Pi.single_apply, mul_comm]) (smul_mem_multiples (t i) (near a i)))
    refine mem_of_eq_of_mem ?_ (Zhat.add_mem x (Zhat.sum_mem (t := .univ) fun i _ => y i))
    simp only [mulVec, dotProduct, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def]; ring
  exact ne ((key v).2 ⟨∑ i, v i * m i, by simp⟩)

end Grand.Chain.Blocks
