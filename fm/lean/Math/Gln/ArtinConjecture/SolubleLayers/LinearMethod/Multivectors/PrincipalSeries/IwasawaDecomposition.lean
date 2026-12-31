import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Defs
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {N : ℕ} {A B : Matrix (Fin N) (Fin N) K} {r s : ℝ} {g k : GL (Fin N) K} {c : ℕ}

theorem mul_le (a : ‖A‖ ≤ r) (b : ‖B‖ ≤ s) : ‖A * B‖ ≤ r * s :=
  have h := mul_nonneg ((norm_nonneg _).trans a) ((norm_nonneg _).trans b)
  (norm_le_iff h).2 fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (f := fun k => A i k * B k j) h fun _ _ =>
    norm_mul_le_of_le ((norm_entry_le_entrywise_sup_norm A).trans a) ((norm_entry_le_entrywise_sup_norm B).trans b)

theorem add_le (a : ‖A‖ ≤ r) (b : ‖B‖ ≤ r) : ‖A + B‖ ≤ r := by
  have h := (norm_nonneg _).trans a
  rw [norm_le_iff h] at *
  exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans (max_le (a i j) (b i j))

theorem one_le : ‖(1 : Matrix (Fin N) (Fin N) K)‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i j => by rw [one_apply]; split_ifs <;> simp

theorem le_mul (h : ‖B - 1‖ < 1) (A : Matrix (Fin N) (Fin N) K) : ‖A‖ ≤ ‖A * B‖ := by
  have := add_le (le_max_left ‖A * B‖ _) ((mul_le (le_refl ‖A‖) (norm_sub_rev 1 B).le).trans (le_max_right _ _))
  rw [← mul_add, add_sub_cancel, mul_one, le_max_iff] at this
  exact this.elim id fun _ => by nlinarith [norm_nonneg (A * B)]

theorem isUnit_near (h : ‖B - 1‖ < 1) : IsUnit B :=
  IsArtinianRing.isUnit_iff_isRightRegular.2 fun a b (e : a * B = b * B) => by simpa [sub_mul, e, sub_eq_zero] using le_mul h (a - b)

variable (K N)

def K0 : Subgroup (GL (Fin N) K) := Submonoid.units ⟨⟨{A | ‖A‖ ≤ 1}, fun a b => (mul_le a b).trans (one_mul _).le⟩, one_le⟩

variable {K N} in
theorem mem_of_near (h : ‖g.1 - 1‖ < 1) : g ∈ K0 K N :=
  ⟨show ‖g.1‖ ≤ 1 by simpa using add_le h.le one_le, (le_mul h g⁻¹.1).trans (g.inv_mul ▸ one_le)⟩

def near (r0 : 0 < r) (r1 : r < 1) : Subgroup (GL (Fin N) K) :=
  .ofDiv {g | ∀ i j, ‖(g.1 - 1) i j‖ ≤ r} ⟨1, by simp [r0.le]⟩ fun g a k b => by
    rw [Set.mem_setOf, ← norm_le_iff r0.le] at *
    have := mul_le (B := k⁻¹.1) (add_le a ((norm_sub_rev _ _).trans_le b)) (mem_of_near (b.trans_lt r1)).2
    rwa [sub_add_sub_cancel, sub_mul, k.mul_inv, mul_one] at this

theorem inv_p : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 := ⟨by simp [hp.1.pos], inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)⟩

def CongruenceSubgroupOfDepth (c : ℕ) : Subgroup (GL (Fin N) K) := near K N (pow_pos (inv_p (p := p)).1 (c + 1)) (pow_lt_one₀ inv_p.1.le inv_p.2 c.succ_ne_zero)

def UpperBorel : Subgroup (GL (Fin N) K) where
  carrier := {b | b.1.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {b} h := by have := b.invertible; rw [Set.mem_setOf, coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h

variable {K N}

def dg (i : Fin N) : UpperBorel K N →* Kˣ := MonoidHom.toHomUnits
  { toFun b := b.1.1 i i
    map_one' := one_apply_eq i
    map_mul' a b := Fintype.sum_eq_single (f := fun j => a.1.1 i j * b.1.1 j i) i fun _ n =>
      n.lt_or_gt.elim (fun h => mul_eq_zero_of_left (a.2 h) _) fun h => mul_eq_zero_of_right _ (b.2 h) }

theorem upper (b : UpperBorel K N) : Upper b.1 (dg · b) := ⟨b.2, fun _ => rfl⟩

theorem of_upper {d} (h : Upper g d) : ∃ b : UpperBorel K N, b = g ∧ (dg · b) = d := ⟨⟨g, h.1⟩, rfl, funext fun i => Units.ext (h.2 i)⟩

def tor : (Fin N → Kˣ) →* UpperBorel K N :=
  ((Units.map (diagonalRingHom (Fin N) K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom).codRestrict _ fun _ => blockTriangular_diagonal _

theorem coe_tor (d : Fin N → Kˣ) : (tor d).1.1 = diagonal fun i => (d i).1 := rfl

@[simp] theorem diag_torus_apply (d : Fin N → Kˣ) (i) : dg i (tor d) = d i := Units.ext (diagonal_apply_eq _ i)

theorem conj_sub (k g : GL (Fin N) K) : (k * g * k⁻¹).1 - 1 = k.1 * (g.1 - 1) * k⁻¹.1 := by rw [mul_sub, sub_mul, mul_one, k.mul_inv]; rfl

theorem tor_conj (d : Fin N → Kˣ) (g : GL (Fin N) K) (i j) : (((tor d).1 * g * (tor d).1⁻¹).1 - 1) i j = (g.1 - 1) i j / (d j / d i : Kˣ) := by
  rw [conj_sub, ← Subgroup.coe_inv, ← map_inv, coe_tor, coe_tor, mul_diagonal, diagonal_mul]; simp; field_simp

theorem K0_int (h : g ∈ K0 K N) : ∀ i j, ‖g i j‖ ≤ 1 := (norm_le_iff zero_le_one).1 h.1

theorem mem_K0 (a : ∀ i j, ‖g.1 i j‖ ≤ 1) (b : ∀ i j, ‖g⁻¹.1 i j‖ ≤ 1) : g ∈ K0 K N := by
  rw [← norm_le_iff zero_le_one] at a b; exact ⟨a, b⟩

theorem le_K0 {J : Subgroup (GL (Fin N) K)} (h : ∀ g ∈ J, ∀ i j, ‖g i j‖ ≤ 1) : J ≤ K0 K N :=
  fun g m => mem_K0 (h g m) (h g⁻¹ (J.inv_mem m))

theorem norm_diagonal_eq_one_of_mem_K0 {b : UpperBorel K N} (h : b.1 ∈ K0 K N) (i) : ‖(dg i b).1‖ = 1 := by
  have : ‖(dg i b)⁻¹.1‖ ≤ 1 := K0_int (inv_mem h) i i
  rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this
  exact le_antisymm (K0_int h i i) this

theorem mem_near {r0 : 0 < r} {r1} : g ∈ near K N r0 r1 ↔ ‖g.1 - 1‖ ≤ r := (norm_le_iff r0.le).symm

theorem near_le {r0 : 0 < r} {r1} : near K N r0 r1 ≤ K0 K N := fun _ h => mem_of_near ((mem_near.1 h).trans_lt r1)

theorem congruenceSubgroupOfDepth_le_K0 : CongruenceSubgroupOfDepth K N c ≤ K0 K N := near_le

theorem conj_mem (h : k ∈ K0 K N) (m : g ∈ CongruenceSubgroupOfDepth K N c) : k * g * k⁻¹ ∈ CongruenceSubgroupOfDepth K N c :=
  mem_near.2 (conj_sub k g ▸ (mul_le (mul_le h.1 (mem_near.1 m)) h.2).trans (by rw [one_mul, mul_one]))

theorem isOpen_near {r0 : 0 < r} {r1} : IsOpen (near K N r0 r1 : Set (GL (Fin N) K)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (Units.continuous_val.tendsto 1 (Metric.closedBall_mem_nhds (1 : Matrix (Fin N) (Fin N) K) r0))
    fun _ h => mem_near.2 (mem_closedBall_iff_norm.1 h))

theorem isOpen_congruenceSubgroupOfDepth : IsOpen (CongruenceSubgroupOfDepth K N c : Set (GL (Fin N) K)) := isOpen_near

theorem isOpen_K0 : IsOpen (K0 K N : Set (GL (Fin N) K)) := Subgroup.isOpen_mono (congruenceSubgroupOfDepth_le_K0 (c := 0)) isOpen_congruenceSubgroupOfDepth

theorem Kc_antitone : Antitone (CongruenceSubgroupOfDepth K N) := fun _ _ h _ m i j => (m i j).trans (pow_le_pow_of_le_one inv_p.1.le inv_p.2.le (Nat.succ_le_succ h))

theorem basis : (𝓝 (1 : GL (Fin N) K)).HasAntitoneBasis (cong K N) := by
  refine ⟨?_, fun _ _ h => Kc_antitone h⟩
  rw [(Units.isEmbedding_val_mk' (f := fun A : Matrix (Fin N) (Fin N) K => A⁻¹) (fun A h => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (A.isUnit_iff_isUnit_det.1 h).ne_zero)).continuousWithinAt) (by simp)).nhds_eq_comap]
  exact ((Metric.nhds_basis_closedBall_pow (x := (1 : Matrix (Fin N) (Fin N) K)) (inv_p (p := p)).1 inv_p.2).comap Units.val).to_hasBasis'
    (fun c _ => ⟨c, trivial, fun g (h : g ∈ CongruenceSubgroupOfDepth K N c) =>
      mem_closedBall_iff_norm.2 ((mem_near.1 h).trans (pow_le_pow_of_le_one inv_p.1.le inv_p.2.le c.le_succ))⟩)
    fun c _ => mem_comap.2 ⟨_, Metric.closedBall_mem_nhds _ (pow_pos (inv_p (p := p)).1 (c + 1)), fun g h =>
      show g ∈ CongruenceSubgroupOfDepth K N c from mem_near.2 (mem_closedBall_iff_norm.1 h)⟩

theorem eventually_conj (g : GL (Fin N) K) (c) : ∀ᶠ n in atTop, ∀ u ∈ CongruenceSubgroupOfDepth K N n, g * u * g⁻¹ ∈ CongruenceSubgroupOfDepth K N c :=
  basis.eventually_subset ((isOpen_congruenceSubgroupOfDepth.preimage (IsTopologicalGroup.continuous_conj g)).mem_nhds (by simp))

theorem exists_swap (a b : Fin N) : ∃ k ∈ K0 K N, ∀ (g : GL (Fin N) K) i j, (g * k) i j = g i (Equiv.swap a b j) := by
  have e : ∀ A : Matrix (Fin N) (Fin N) K, A * Matrix.swap K a b = A.submatrix id (Equiv.swap a b) := fun A => PEquiv.mul_toMatrix_toPEquiv A _
  have : ‖Matrix.swap K a b‖ ≤ 1 := by
    rw [← one_mul (Matrix.swap _ _ _), e]; exact (norm_le_iff zero_le_one).2 fun i j => K0_int (one_mem (K0 K N)) _ _
  exact ⟨.swap K a b, ⟨this, this⟩, fun g => congrFun₂ (e g)⟩

theorem exists_shear (n : Fin N) (a : Fin N → K) (z : a n = 0) (h : ∀ j, ‖a j‖ ≤ 1) :
    ∃ k ∈ K0 K N, ∀ (g : GL (Fin N) K) i j, (g * k) i j = g i j - g i n * a j := by
  let E : Matrix (Fin N) (Fin N) K := vecMulVec (Pi.single n 1) a
  have e : E * E = 0 := by simp [E, vecMulVec_mul_vecMulVec, z]
  have : ‖E‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i j => by by_cases e : i = n <;> simp [E, vecMulVec_apply, e]; exact h j
  exact ⟨⟨1 + -E, 1 + E, by simp [mul_add, add_mul, e], by simp [mul_add, add_mul, e]⟩,
    ⟨add_le one_le ((norm_neg E).trans_le this), add_le one_le this⟩, fun g i j => by simp [E, mul_add, mul_vecMulVec, vecMulVec_apply, sub_eq_add_neg]⟩

theorem iwasawa (g : GL (Fin N) K) : ∃ b : UpperBorel K N, ∃ k ∈ K0 K N, g = b * k := by
  suffices ∀ s : Finset (Fin N), ∃ k ∈ K0 K N, ∀ i ∈ s, ∀ j < i, (g * k) i j = 0 from
    (this .univ).elim fun k h => ⟨⟨g * k, fun i j => h.2 i (by simp) j⟩, k⁻¹, inv_mem h.1, by simp⟩
  refine fun s => s.induction_on_min ⟨1, one_mem _, by simp⟩ fun n s lt ⟨k, hk, ih⟩ => ?_
  generalize eh : g * k = h at ih
  obtain ⟨m, le, mx⟩ := (Finset.Iic n).exists_max_image (‖h n ·‖) Finset.nonempty_Iic
  simp only [Finset.mem_Iic] at le mx
  have sw : ∀ j < n, Equiv.swap n m j ≤ n := by clear * - le; grind
  obtain ⟨a, ha, ea⟩ := exists_swap (K := K) n m
  obtain ⟨b, hb, eb⟩ := exists_shear n (fun j => if j < n then h n (Equiv.swap n m j) / h n m else 0) (by simp) fun j => by
    split_ifs with l; exacts [(norm_div _ _).trans_le (div_le_one_of_le₀ (mx _ (sw j l)) (norm_nonneg _)), by simp]
  refine ⟨_, mul_mem (mul_mem hk ha) hb, fun i hi j l => ?_⟩
  rw [← mul_assoc, ← mul_assoc, eh, eb, ea, ea, Equiv.swap_apply_left]
  obtain rfl | hi := Finset.mem_insert.1 hi
  · rw [if_pos l, mul_div_cancel_of_imp' fun z => norm_le_zero_iff.1 ((mx _ (sw j l)).trans (norm_le_zero_iff.2 z)), sub_self]
  · have := lt i hi
    rw [ih i hi m (le.trans_lt this), ih i hi _ (by clear * - le this l; grind), zero_mul, sub_self]

def cell (U : Subgroup (GL (Fin N) K)) : Set (GL (Fin N) K) := {g | ∃ b : UpperBorel K N, ∃ u ∈ U, g = b * u}

variable {U : Subgroup (GL (Fin N) K)}

theorem one_mem_cell : 1 ∈ cell U := ⟨1, 1, one_mem _, by simp⟩

theorem cell_left (b : UpperBorel K N) : b * g ∈ cell U ↔ g ∈ cell U :=
  ⟨fun ⟨a, u, h, e⟩ => ⟨b⁻¹ * a, u, h, by simp [mul_assoc, ← e]⟩, fun ⟨a, u, h, e⟩ => ⟨b * a, u, h, by simp [mul_assoc, e]⟩⟩

theorem cell_right (m : k ∈ U) : g * k ∈ cell U ↔ g ∈ cell U :=
  ⟨fun ⟨a, u, h, e⟩ => ⟨a, _, mul_mem h (inv_mem m), by simp [← mul_assoc, ← e]⟩, fun ⟨a, u, h, e⟩ => ⟨a, _, mul_mem h m, by simp [mul_assoc, e]⟩⟩

variable [FiniteDimensional ℚ_[p] K]

theorem compactSpace (o : IsOpen (U : Set (GL (Fin N) K))) (le : U ≤ K0 K N) : CompactSpace U := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : ProperSpace (Matrix (Fin N) (Fin N) K) := inferInstanceAs (ProperSpace (Fin N → Fin N → K))
  have := isCompact_closedBall (0 : Matrix (Fin N) (Fin N) K) 1
  simp only [Metric.closedBall, dist_zero_right] at this
  have : IsCompact (K0 K N : Set (GL (Fin N) K)) := Submonoid.units_isCompact this
  exact isCompact_iff_compactSpace.1 (this.of_isClosed_subset (U.isClosed_of_isOpen o) le)

instance : CompactSpace (K0 K N) := compactSpace isOpen_K0 le_rfl
instance : CompactSpace (CongruenceSubgroupOfDepth K N c) := compactSpace isOpen_congruenceSubgroupOfDepth congruenceSubgroupOfDepth_le_K0

theorem relIndex_ne (o : IsOpen (U : Set (GL (Fin N) K))) {V} (le : V ≤ K0 K N) : U.relIndex V ≠ 0 :=
  have := (U.subgroupOf (K0 K N)).quotient_finite_of_isOpen (o.preimage continuous_subtype_val)
  mt (Subgroup.relIndex_eq_zero_of_le_right le) Subgroup.index_ne_zero_of_finite

variable (K N) in
theorem exists_reps (c : ℕ) : ∃ (n : ℕ) (x : Fin n → K0 K N), ∀ g, ∃! i, g * (x i).1⁻¹ ∈ cell (CongruenceSubgroupOfDepth K N c) := by
  have : ∀ q, ∃ k : K0 K N, DoubleCoset.mk (UpperBorel K N) (CongruenceSubgroupOfDepth K N c) k = q := Quotient.ind fun g =>
    let ⟨b, k, h, e⟩ := iwasawa g; ⟨⟨k, h⟩, (DoubleCoset.eq ..).2 ⟨b, b.2, 1, one_mem _, by simpa⟩⟩
  choose x hx using this
  have := Subgroup.fintypeOfIndexNeZero (relIndex_ne (isOpen_congruenceSubgroupOfDepth (c := c)) (le_refl (K0 K N)))
  have := Finite.of_injective (fun q => (x q : _ ⧸ (CongruenceSubgroupOfDepth K N c).subgroupOf (K0 K N))) fun a b e =>
    (hx a).symm.trans (((DoubleCoset.eq ..).2 ⟨1, one_mem _, _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e), by simp⟩).trans (hx b))
  obtain ⟨n, ⟨e⟩⟩ := this.exists_equiv_fin
  refine ⟨n, x ∘ e.symm, fun g => (existsUnique_congr fun i => ?_).1 (e.symm.bijective.existsUnique (DoubleCoset.mk _ _ g))⟩
  rw [← hx (e.symm i), DoubleCoset.eq, Function.comp_apply]
  generalize x (e.symm i) = k
  exact ⟨fun ⟨b, hb, u, hu, e⟩ => ⟨⟨b, hb⟩, _, conj_mem k.2 hu, by simp [e, mul_assoc]⟩,
    fun ⟨b, u, hu, e⟩ => ⟨b, b.2, _, conj_mem (inv_mem k.2) hu, by simp [mul_inv_eq_iff_eq_mul.1 e, mul_assoc]⟩⟩

end ArtinSoluble.L.Multivectors.PS
