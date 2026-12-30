import Gln.GaussianModel.AllRanks.TestFunctions.LinearSubstitution

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸
open scoped SchwartzMap Matrix Kronecker

variable {ι κ E F 𝕜 : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N k : ℕ}

open Classical in
theorem hasLevel_cell (f : 𝓢(Euc ι, E)) {a : ι → 𝔸f} {q : ℚ} (n : N ≠ 0) (h : a ∈ lattice ι (N : ℚ)⁻¹) (p : lattice ι q ≤ lattice ι (N : ℚ)⁻¹)
    (r : lattice ι N ≤ lattice ι q) : HasLevel (fun x => if q ≠ 0 ∧ finite x - a ∈ lattice ι q then f (real x) else 0) N :=
  ⟨n, fun z => by simpa using add_mem (p (ite_ne_right_iff.1 z).1.2) h, fun {x y} b c => by
    rw [b, ← sub_add_sub_cancel (finite x) (finite y)]; simp only [add_mem_cancel_left (r c)]⟩

open Classical in
def cell (f : 𝓢(Euc ι, E)) (a : ι → 𝔸f) (q : ℚ) : Test ι E := ⟨fun x => if q ≠ 0 ∧ finite x - a ∈ lattice ι q then f (real x) else 0, by
  obtain rfl | n := eq_or_ne q 0
  · simpa using! (0 : Test ι E).isTest
  obtain ⟨N, n, h, p, r⟩ := (divisible_ne_zero.and <| (eventually_mem_lattice a).and <| (eventually_subset_lattice (isCompact_lattice (ι := ι) (q := q))).and
    (eventually_lattice_subset ((isOpen_lattice (ι := ι) n).mem_nhds (zero_mem _)))).exists
  exact ⟨⟨N, hasLevel_cell f n h p r⟩, fun y => ⟨if q ≠ 0 ∧ y - a ∈ lattice ι q then f else 0, fun u => (apply_ite (fun g : 𝓢(Euc ι, E) => g u) _ f 0).symm⟩⟩⟩

open Classical in
theorem cell_apply (f : 𝓢(Euc ι, E)) (a) {q : ℚ} (h : q ≠ 0) (x) : cell f a q x = if finite x - a ∈ lattice ι q then f (real x) else 0 := by simp [cell, h]

@[simp] theorem cell_zero_right (f : 𝓢(Euc ι, E)) (a) : cell f a 0 = 0 := by ext; simp [cell]
@[simp] theorem cell_zero (a q) : cell (0 : 𝓢(Euc ι, E)) a q = 0 := by ext; simp [cell]
theorem cell_add (f g : 𝓢(Euc ι, E)) (a q) : cell (f + g) a q = cell f a q + cell g a q := by ext; simp [cell, ite_add_ite]
theorem cell_sub (f g : 𝓢(Euc ι, E)) (a q) : cell (f - g) a q = cell f a q - cell g a q := by rw [eq_sub_iff_add_eq, ← cell_add, sub_add_cancel]

theorem cell_smul [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : 𝓢(Euc ι, E)) (a q) : cell (c • f) a q = c • cell f a q := by
  ext; simp [cell]

open Classical in
theorem slice_cell (f : 𝓢(Euc ι, E)) (a) {q : ℚ} (h : q ≠ 0) (y) : (cell f a q).slice y = if y - a ∈ lattice ι q then f else 0 := by
  ext; split_ifs with m <;> simp [cell, h, m]

theorem seminorm_cell_le (f : 𝓢(Euc ι, E)) (a q k) : (cell f a q).seminorm k ≤ Schwartz.size k f := seminorm_le_iff.2 fun y => by
  obtain rfl | n := eq_or_ne q 0
  · simp [Schwartz.size_nonneg]
  · rw [slice_cell _ _ n]; split_ifs <;> simp [Schwartz.size_nonneg]

theorem level_cell_dvd (f : 𝓢(Euc ι, E)) {a} {M : ℕ} (h : a ∈ lattice ι (N : ℚ)⁻¹) (d : M ∣ N) : (cell f a M).level ∣ N :=
  level_dvd fun n => hasLevel_cell f n h (lattice_le_one.trans (one_le_lattice n)) (lattice_le_of_dvd d)

theorem level_cell_inv_dvd (f : 𝓢(Euc ι, E)) {a} {M : ℕ} (h : a ∈ lattice ι (N : ℚ)⁻¹) (d : M ∣ N) : (cell f a (M : ℚ)⁻¹).level ∣ N :=
  level_dvd fun n => hasLevel_cell f n h (lattice_inv_le d n) (lattice_le_one.trans (one_le_lattice (ne_zero_of_dvd_ne_zero n d)))

@[simp] theorem level_cell_one (f : 𝓢(Euc ι, E)) : (cell f 0 1).level = 1 := by simpa using level_cell_dvd f (zero_mem _) (dvd_refl 1)

theorem cell_eq_smul [RCLike 𝕜] [NormedSpace 𝕜 E] (f : 𝓢(Euc ι, E)) (a) {q : ℚ} (h : q ≠ 0) (x) :
    cell f a q x = (lattice ι q : Set (ι → 𝔸f)).indicator (fun _ => (1 : 𝕜)) (finite x - a) • f (real x) := by
  rw [cell_apply _ _ h]; split_ifs with m <;> simp [m]

theorem integral_cell (f : 𝓢(Euc ι, E)) (a) {q : ℚ} (h : q ≠ 0) : ∫ x, cell f a q x = (|(q : ℝ)| ^ Fintype.card ι)⁻¹ • ∫ u, f u := by
  simp only [cell_eq_smul (𝕜 := ℝ) _ _ h]
  rw [integral_parts (fun y => (lattice ι q : Set (ι → 𝔸f)).indicator (fun _ => (1 : ℝ)) (y - a)), integral_sub_right_eq_self,
    integral_indicator_const _ isCompact_lattice.measurableSet, volume_lattice h, smul_eq_mul, mul_one]

def ofCells (d : ℚ) {M : ℕ} (f : (ι → ZMod M) → 𝓢(Euc ι, E)) : Test ι E := ∑ᶠ t, cell (f t) (cellPoint d t) (d * M)

section
variable {d : ℚ} {M : ℕ} [NeZero M] (f : (ι → ZMod M) → 𝓢(Euc ι, E))

theorem ofCells_eq [DecidableEq ι] : ofCells d f = ∑ t, cell (f t) (cellPoint d t) (d * M) := finsum_eq_sum_of_fintype _

theorem ofCells_apply (h : d ≠ 0) {x} {t : ι → ZMod M} (m : finite x - cellPoint d t ∈ lattice ι (d * M)) : ofCells d f x = f t (real x) := by
  classical
  rw [ofCells_eq, sum_apply, Fintype.sum_eq_single t]
  exacts [ite_eq_left ⟨mul_ne_zero h (NeZero.ne _), m⟩, fun s n => ite_eq_right fun k => n ((existsUnique_cellPoint h (mem_of_cellPoint m) M).unique k.2 m)]

theorem ofCells_eq_zero {x} (m : finite x ∉ lattice ι d) : ofCells d f x = 0 := by
  classical
  rw [ofCells_eq, sum_apply]; exact Finset.sum_eq_zero fun t _ => ite_eq_right fun k => m (mem_of_cellPoint k.2)

theorem seminorm_ofCells_le (h : d ≠ 0) {B : ℝ} (b : ∀ t, Schwartz.size k (f t) ≤ B) : (ofCells d f).seminorm k ≤ B := seminorm_le_iff.2 fun y => by
  by_cases m : y ∈ lattice ι d
  · obtain ⟨t, m, -⟩ := existsUnique_cellPoint h m M
    rw [show (ofCells d f).slice y = f t from SchwartzMap.ext fun u => ofCells_apply f h (x := vec u y) m]; exact b t
  · rw [show (ofCells d f).slice y = 0 from SchwartzMap.ext fun u => ofCells_eq_zero f (x := vec u y) m, Schwartz.size_zero]
    exact (Schwartz.size_nonneg ..).trans (b 0)

theorem level_ofCells_one : (ofCells 1 f).level ∣ M := by
  classical
  rw [ofCells_eq, one_mul]; exact level_sum_dvd fun t _ => level_cell_dvd _ (one_le_lattice (NeZero.ne M) (cellPoint_mem t)) dvd_rfl

theorem inv_mul_sq (N : ℕ) : (N : ℚ)⁻¹ * (N ^ 2 : ℕ) = N := by rw [sq, Nat.cast_mul, ← mul_assoc, inv_mul_mul_self]

theorem level_ofCells_inv (f : (ι → ZMod (M ^ 2)) → 𝓢(Euc ι, E)) : (ofCells (M : ℚ)⁻¹ f).level ∣ M := by
  classical
  rw [ofCells_eq, inv_mul_sq]; exact level_sum_dvd fun t _ => level_cell_dvd _ (cellPoint_mem t) dvd_rfl

theorem eq_ofCells {φ : Test ι E} (h : d ≠ 0) (s : ∀ {x}, φ x ≠ 0 → finite x ∈ lattice ι d)
    (p : ∀ {x y}, real x = real y → finite x - finite y ∈ lattice ι (d * M) → φ x = φ y) : ofCells d (fun t : ι → ZMod M => φ.slice (cellPoint d t)) = φ := by
  ext x
  by_cases m : finite x ∈ lattice ι d
  · obtain ⟨t, m, -⟩ := existsUnique_cellPoint h m M
    exact (ofCells_apply _ h m).trans (p (x := x) (y := vec (real x) (cellPoint d t)) rfl m).symm
  · rw [ofCells_eq_zero _ m, not_not.1 (mt s m)]

end

theorem slice_ofCells {d : ℚ} {M : ℕ} [NeZero M] (h : d ≠ 0) (f : (ι → ZMod M) → 𝓢(Euc ι, E)) (t) : (ofCells d f).slice (cellPoint d t) = f t :=
  SchwartzMap.ext fun u => ofCells_apply f h (x := vec u (cellPoint d t)) (by simp)

theorem ofCells_slice {φ : Test ι E} (h : φ.level ∣ N) (n : N ≠ 0) :
    ofCells (N : ℚ)⁻¹ (fun t : ι → ZMod (N ^ 2) => φ.slice (cellPoint (N : ℚ)⁻¹ t)) = φ :=
  have : NeZero N := ⟨n⟩
  eq_ofCells (by simpa) (φ.hasLevel.mono h n).support (by rw [inv_mul_sq]; exact (φ.hasLevel.mono h n).periodic)

theorem sum_cells [DecidableEq ι] [NeZero N] {φ : Test ι E} (h : φ.level ∣ N) :
    ∑ t : ι → ZMod (N ^ 2), cell (φ.slice (cellPoint (N : ℚ)⁻¹ t)) (cellPoint (N : ℚ)⁻¹ t) N = φ := by
  simpa only [ofCells_eq, inv_mul_sq] using ofCells_slice h (NeZero.ne N)

@[elab_as_elim] theorem cell_induction {P : Test ι E → Prop} (cell : ∀ f a (N : ℕ), N ≠ 0 → P (cell f a N)) (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) (φ) : P φ := by
  classical
  rw [← sum_cells (dvd_refl φ.level)]
  exact Finset.sum_induction_nonempty _ _ add Finset.univ_nonempty fun _ _ => cell _ _ _ φ.level_ne_zero

theorem decays_map (L : E →L[ℝ] F) (φ : Test ι E) (k) : Decays k (‖L‖ * φ.seminorm k) fun x => L (φ x) :=
  fun y => (Schwartz.Bound.map (φ.decays k y) L).mono fun _ => (mul_div ..).le

def map (L : E →L[ℝ] F) : Test ι E →ₗ[ℝ] Test ι F := ⟨⟨fun φ => ⟨fun x => L (φ x), (φ.hasLevel.map L L.map_zero).isTest fun k => ⟨_, decays_map L φ k⟩⟩,
  fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

theorem level_map_dvd (L : E →L[ℝ] F) (φ : Test ι E) : (map L φ).level ∣ φ.level := HasLevel.dvd (φ.hasLevel.map L L.map_zero)
theorem seminorm_map_le (L : E →L[ℝ] F) (φ : Test ι E) (k) : (map L φ).seminorm k ≤ ‖L‖ * φ.seminorm k := Decays.le (decays_map L φ k)

theorem gauge_map_le (L : E →L[ℝ] F) (φ : Test ι E) (k) : (map L φ).gauge k ≤ ‖L‖ * φ.gauge k :=
  (gauge_le (level_map_dvd L φ) (by simp) (seminorm_map_le L φ k)).trans_eq (mul_left_comm ..)

theorem hasLevel_translate {φ : Test ι E} (h : HasLevel φ N) {a} (m : finite a ∈ lattice ι (N : ℚ)⁻¹) : HasLevel (fun x => φ (x - a)) N :=
  ⟨h.ne_zero, fun n => by simpa using add_mem (h.support n) m, fun p q => h.periodic (by simp [p]) (by simpa)⟩

theorem decays_translate (a) (φ : Test ι E) (k) : Decays k ((1 + ‖real a‖) ^ k * φ.seminorm k) fun x => φ (x - a) :=
  fun y => (φ.decays k (y - finite a)).translate (real a)

def translate (a : ι → 𝔸) : Test ι E →ₗ[ℝ] Test ι E := ⟨⟨fun φ => ⟨fun x => φ (x - a),
  have ⟨_, h, m⟩ := (φ.hasLevel.eventually.and (eventually_mem_lattice (finite a))).exists
  (hasLevel_translate h m).isTest fun k => ⟨_, decays_translate a φ k⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem level_translate_dvd {φ : Test ι E} (h : φ.level ∣ N) {a} (m : finite a ∈ lattice ι (N : ℚ)⁻¹) : (translate a φ).level ∣ N :=
  level_dvd fun n => hasLevel_translate (φ.hasLevel.mono h n) m

theorem seminorm_translate_le (a) (φ : Test ι E) (k) : (translate a φ).seminorm k ≤ (1 + ‖real a‖) ^ k * φ.seminorm k := Decays.le (decays_translate a φ k)

def comp (L : (κ → 𝔸) →ₗ[𝔸] ι → 𝔸) (h : ∃ M : (ι → 𝔸) →ₗ[𝔸] κ → 𝔸, ∀ x, M (L x) = x) : Test ι E →ₗ[ℝ] Test κ E :=
  ⟨⟨fun φ => ⟨fun x => φ (L x), have ⟨_, _, d⟩ := LevelSeminormBound.of_linear L h; d.isTest φ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def dilate (a : 𝔸ˣ) : Test ι E →ₗ[ℝ] Test ι E :=
  ⟨⟨fun φ => ⟨fun x => φ (a⁻¹.1 • x), (comp (a⁻¹.1 • .id) ⟨a.1 • .id, smul_inv_smul a⟩ φ).isTest⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def reindex (e : ι ≃ κ) : Test ι E →ₗ[ℝ] Test κ E := ⟨⟨fun φ => ⟨fun x => φ (x ∘ e), (LevelSeminormBound.of_equiv e).isTest φ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem map_apply (L : E →L[ℝ] F) (φ : Test ι E) (x) : map L φ x = L (φ x) := rfl
@[simp] theorem translate_apply (a) (φ : Test ι E) (x) : translate a φ x = φ (x - a) := rfl
@[simp] theorem comp_apply (L : (κ → 𝔸) →ₗ[𝔸] ι → 𝔸) (h) (φ : Test ι E) (x) : comp L h φ x = φ (L x) := rfl
@[simp] theorem dilate_apply (a) (φ : Test ι E) (x) : dilate a φ x = φ (a⁻¹.1 • x) := rfl
@[simp] theorem reindex_apply (e : ι ≃ κ) (φ : Test ι E) (x) : reindex e φ x = φ (x ∘ e) := rfl

theorem level_reindex_dvd (e : ι ≃ κ) (φ : Test ι E) : (reindex e φ).level ∣ φ.level := by simpa using (LevelSeminormBound.of_equiv e).dvd (reindex_apply e φ)
theorem seminorm_reindex_le (e : ι ≃ κ) (φ : Test ι E) (k) : (reindex e φ).seminorm k ≤ φ.seminorm k := by simpa using (LevelSeminormBound.of_equiv e).le (reindex_apply e φ) k

theorem level_dilate_dvd {a : 𝔸ˣ} {D : ℕ} (n : D ≠ 0) (p : a.1.2 ∈ multiples (D : ℚ)⁻¹) (q : a⁻¹.1.2 ∈ multiples (D : ℚ)⁻¹) (φ : Test ι E) :
    (dilate a φ).level ∣ D * φ.level := (LevelSeminormBound.of_idele (a := a⁻¹) n q p).dvd (dilate_apply a φ)

theorem seminorm_dilate_le (a : 𝔸ˣ) (φ : Test ι E) (k) : (dilate a φ).seminorm k ≤ (max 1 |a.1.1| * max 1 |a⁻¹.1.1|) ^ k * φ.seminorm k :=
  have ⟨_, n, p, q⟩ := (divisible_ne_zero.and ((eventually_mem_multiples a.1.2).and (eventually_mem_multiples a⁻¹.1.2))).exists
  (LevelSeminormBound.of_idele (a := a⁻¹) n q p).le (dilate_apply a φ) k

theorem gauge_comp_le (L : (κ → 𝔸) →ₗ[𝔸] ι → 𝔸) (h) : ∃ C > 0, ∀ (φ : Test ι E) k, (comp L h φ).gauge k ≤ C ^ k * φ.gauge k :=
  have ⟨_, _, d⟩ := LevelSeminormBound.of_linear L h
  ⟨_, d.pos, fun φ => d.gauge_le (comp_apply L h φ)⟩

instance [DecidableEq ι] : SMul (GL ι 𝔸) (Test ι E) := ⟨fun g φ => ⟨fun x => φ (g⁻¹.1 *ᵥ x), have ⟨_, _, d⟩ := LevelSeminormBound.of_unit g⁻¹; d.isTest φ⟩⟩

@[simp] theorem act_apply [DecidableEq ι] (g : GL ι 𝔸) (φ : Test ι E) (x) : (g • φ) x = φ (g⁻¹.1 *ᵥ x) := rfl

instance [DecidableEq ι] : DistribMulAction (GL ι 𝔸) (Test ι E) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp only [act_apply, mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance [DecidableEq ι] [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] : SMulCommClass (GL ι 𝔸) 𝕜 (Test ι E) := ⟨fun _ _ _ => rfl⟩

theorem gauge_act_le [DecidableEq ι] (g : GL ι 𝔸) (k : ℕ) : ∃ C > 0, ∀ φ : Test ι E, (g • φ).gauge k ≤ C * φ.gauge k :=
  have ⟨_, _, d⟩ := LevelSeminormBound.of_unit g⁻¹
  ⟨_, pow_pos d.pos k, fun φ => d.gauge_le (act_apply g φ) k⟩

theorem level_act_dvd [DecidableEq ι] {g : GL ι 𝔸} (h : finiteGL g ∈ integralGL ι) (φ : Test ι E) : (g • φ).level ∣ φ.level := by
  simpa using (LevelSeminormBound.of_integral (g := g⁻¹) (by simpa)).dvd (act_apply g φ)

theorem integral_act [DecidableEq ι] (g : GL ι 𝔸) (φ : Test ι E) : ∫ x, (g • φ) x = absDet g • ∫ x, φ x := by
  simp only [act_apply, integral_mulVec, map_inv, inv_inv]

variable (ι κ) in
theorem levelSeminormBound_restrict : ∃ D A, LevelSeminormBound (fun x : ι → 𝔸 => Sum.elim x (0 : κ → 𝔸)) D A :=
  LevelSeminormBound.of_linear ⟨⟨fun x => Sum.elim x 0, fun _ _ => by ext1 (i | i) <;> simp⟩, fun _ _ => by ext1 (i | i) <;> simp⟩ ⟨.funLeft 𝔸 𝔸 Sum.inl, fun _ => rfl⟩

def restrict : Test (ι ⊕ κ) E →ₗ[ℝ] Test ι E :=
  ⟨⟨fun φ => ⟨fun x => φ (Sum.elim x 0), have ⟨_, _, d⟩ := levelSeminormBound_restrict ι κ; d.isTest φ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem restrict_apply (φ : Test (ι ⊕ κ) E) (x) : restrict φ x = φ (Sum.elim x 0) := rfl

theorem level_restrict_dvd (φ : Test (ι ⊕ κ) E) : (restrict φ).level ∣ φ.level := HasLevel.dvd ⟨φ.level_ne_zero,
  fun {x} n i => φ.hasLevel.support (x := Sum.elim x 0) n (.inl i), fun {x y} a b => φ.hasLevel.periodic (x := Sum.elim x 0) (y := Sum.elim y 0)
    (PiLp.ext (Sum.rec (fun i => congr($a i)) fun _ => rfl)) (mem_lattice.2 (Sum.rec (mem_lattice.1 b) (by simp)))⟩

def part (j : κ → ι) : Euc ι →L[ℝ] Euc κ := ⟨⟨⟨fun u => WithLp.toLp 2 fun i => u (j i), fun _ _ => rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩

theorem bound_part (φ : Test κ E) {j : κ → ι} (h : j.Injective) (k y) :
    Schwartz.Bound k (fun u => φ.seminorm k / (1 + ‖part j u‖) ^ k) fun u => φ (vec u y ∘ j) :=
  (Schwartz.Bound.comp (φ.decays k (y ∘ j)) (part j) le_rfl <| (part j).opNorm_le_bound zero_le_one fun u => by
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt ((Finset.sum_map .univ ⟨j, h⟩ (‖u ·‖ ^ 2)).ge.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))).mono (by simp)

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem decays_mul (φ : Test ι 𝕜) (ψ : Test ι E) (k) : Decays k (2 ^ k * φ.seminorm k * ψ.seminorm k) fun x => φ x • ψ x :=
  fun y => ((φ.decays k y).bound.smul (ψ.decays k y)).mono fun _ => (mul_div ..).le

def mul (φ : Test ι 𝕜) (ψ : Test ι E) : Test ι E := ⟨fun x => φ x • ψ x,
  have ⟨_, a, b⟩ := (φ.hasLevel.eventually.and ψ.hasLevel.eventually).exists
  (a.map₂ b (· • ·) (smul_zero _)).isTest fun k => ⟨_, decays_mul φ ψ k⟩⟩

theorem level_mul_dvd {φ : Test ι 𝕜} {ψ : Test ι E} (a : φ.level ∣ N) (b : ψ.level ∣ N) : (φ.mul ψ).level ∣ N :=
  level_dvd fun n => (φ.hasLevel.mono a n).map₂ (ψ.hasLevel.mono b n) (· • ·) (smul_zero _)

theorem seminorm_mul_le (φ : Test ι 𝕜) (ψ : Test ι E) (k) : (φ.mul ψ).seminorm k ≤ 2 ^ k * φ.seminorm k * ψ.seminorm k := Decays.le (decays_mul φ ψ k)

theorem hasLevel_tensor {φ : Test ι 𝕜} {ψ : Test κ E} (a : HasLevel φ N) (b : HasLevel ψ N) : HasLevel (fun x => φ (x ∘ Sum.inl) • ψ (x ∘ Sum.inr)) N :=
  ⟨a.ne_zero, fun n => Sum.rec (a.support (left_ne_zero_of_smul n)) (b.support (right_ne_zero_of_smul n)), fun p q => congrArg₂ (· • ·)
    (a.periodic (congrArg (part Sum.inl) p) fun i => q (.inl i)) (b.periodic (congrArg (part Sum.inr) p) fun i => q (.inr i))⟩

theorem decays_tensor (φ : Test ι 𝕜) (ψ : Test κ E) (k) : Decays k (2 ^ k * φ.seminorm k * ψ.seminorm k) fun x => φ (x ∘ Sum.inl) • ψ (x ∘ Sum.inr) :=
  fun y => ((φ.bound_part Sum.inl_injective k y).smul (ψ.bound_part Sum.inr_injective k y)).decays fun u => by
    have e : ‖u‖ ^ 2 = ‖part Sum.inl u‖ ^ 2 + ‖part Sum.inr u‖ ^ 2 := by simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
    have p : 0 ≤ ‖part Sum.inl u‖ * ‖part Sum.inr u‖ := by positivity
    have l : ‖u‖ ≤ ‖part Sum.inl u‖ + ‖part Sum.inr u‖ := le_of_sq_le_sq (by linarith) (by positivity)
    have := φ.seminorm_nonneg k
    have := ψ.seminorm_nonneg k
    grw [show 1 + ‖u‖ ≤ (1 + ‖part Sum.inl u‖) * (1 + ‖part Sum.inr u‖) by linarith]
    exact le_of_eq (by rw [mul_pow]; field_simp)

def tensor (φ : Test ι 𝕜) (ψ : Test κ E) : Test (ι ⊕ κ) E := ⟨fun x => φ (x ∘ Sum.inl) • ψ (x ∘ Sum.inr),
  have ⟨_, a, b⟩ := (φ.hasLevel.eventually.and ψ.hasLevel.eventually).exists
  (hasLevel_tensor a b).isTest fun k => ⟨_, decays_tensor φ ψ k⟩⟩

theorem level_tensor_dvd {φ : Test ι 𝕜} {ψ : Test κ E} (a : φ.level ∣ N) (b : ψ.level ∣ N) : (φ.tensor ψ).level ∣ N :=
  level_dvd fun n => hasLevel_tensor (φ.hasLevel.mono a n) (ψ.hasLevel.mono b n)

theorem seminorm_tensor_le (φ : Test ι 𝕜) (ψ : Test κ E) (k) : (φ.tensor ψ).seminorm k ≤ 2 ^ k * φ.seminorm k * ψ.seminorm k := Decays.le (decays_tensor φ ψ k)

theorem hasLevel_columns {φ : κ → Test ι 𝕜} (n : N ≠ 0) (h : ∀ c, HasLevel (φ c) N) : HasLevel (fun x : ι × κ → 𝔸 => ∏ c, φ c fun i => x (i, c)) N :=
  ⟨n, fun z p => (h p.2).support (Finset.prod_ne_zero_iff.1 z p.2 (by simp)) p.1,
    fun p q => Finset.prod_congr rfl fun c _ => (h c).periodic (congrArg (part (·, c)) p) fun i => q (i, c)⟩

theorem decays_columns (φ : κ → Test ι 𝕜) (k) : Decays k (∏ c, 2 ^ k * (φ c).seminorm k) fun x : ι × κ → 𝔸 => ∏ c, φ c fun i => x (i, c) :=
  fun y => (Schwartz.Bound.prod .univ fun c => (φ c).bound_part (Prod.mk_left_injective c) k y).decays fun u => by
    have e : ‖u‖ ^ 2 = ∑ c, ‖part (·, c) u‖ ^ 2 := by simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]; rfl
    have l : ‖u‖ ≤ ∑ c, ‖part (·, c) u‖ := le_of_sq_le_sq (e.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg (by simp))) (by positivity)
    have m (s : Finset κ) : 1 + ∑ c ∈ s, ‖part (·, c) u‖ ≤ ∏ c ∈ s, (1 + ‖part (·, c) u‖) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s n h => grw [Finset.sum_cons, Finset.prod_cons, ← h]; linarith [show 0 ≤ ‖part (·, a) u‖ * ∑ c ∈ s, ‖part (·, c) u‖ by positivity]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((add_le_add_right l 1).trans (m _)) k)
      (Finset.prod_nonneg fun c _ => by have := (φ c).seminorm_nonneg k; positivity)).trans_eq ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => by field_simp

def columns : MultilinearMap 𝕜 (fun _ : κ => Test ι 𝕜) (Test (ι × κ) 𝕜) where
  toFun φ := ⟨fun x => ∏ c, φ c fun i => x (i, c),
    have ⟨_, n, h⟩ := (divisible_ne_zero.and (eventually_all.2 fun c => (φ c).hasLevel.eventually)).exists
    (hasLevel_columns n h).isTest fun k => ⟨_, decays_columns φ k⟩⟩
  map_update_add' φ c a b := ext fun x => ((MultilinearMap.mkPiAlgebra 𝕜 κ 𝕜).compLinearMap fun c =>
    (⟨⟨fun φ => φ fun i => x (i, c), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Test ι 𝕜 →ₗ[𝕜] 𝕜)).map_update_add φ c a b
  map_update_smul' φ c a b := ext fun x => ((MultilinearMap.mkPiAlgebra 𝕜 κ 𝕜).compLinearMap fun c =>
    (⟨⟨fun φ => φ fun i => x (i, c), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Test ι 𝕜 →ₗ[𝕜] 𝕜)).map_update_smul φ c a b

theorem level_columns_dvd {φ : κ → Test ι 𝕜} (h : ∀ c, (φ c).level ∣ N) : (columns φ).level ∣ N :=
  level_dvd fun n => hasLevel_columns n fun c => (φ c).hasLevel.mono (h c) n

theorem seminorm_columns_le (φ : κ → Test ι 𝕜) (k) : (columns φ).seminorm k ≤ ∏ c, 2 ^ k * (φ c).seminorm k := Decays.le (decays_columns φ k)

@[simp] theorem mul_apply (φ : Test ι 𝕜) (ψ : Test ι E) (x) : φ.mul ψ x = φ x • ψ x := rfl
@[simp] theorem tensor_apply (φ : Test ι 𝕜) (ψ : Test κ E) (x) : φ.tensor ψ x = φ (x ∘ Sum.inl) • ψ (x ∘ Sum.inr) := rfl
@[simp] theorem columns_apply (φ : κ → Test ι 𝕜) (x) : columns φ x = ∏ c, φ c fun i => x (i, c) := rfl

def mat (Φ : Test (ι × κ) E) (X : Matrix ι κ 𝔸) : E := Φ fun p => X p.1 p.2

variable [DecidableEq ι] [DecidableEq κ]

def twoSidedMulGL (g : GL ι 𝔸) (h : GL κ 𝔸) : GL (ι × κ) 𝔸 := ⟨g.1 ⊗ₖ h.1ᵀ, g⁻¹.1 ⊗ₖ h⁻¹.1ᵀ,
  by rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, g.mul_inv, h.inv_mul]; simp,
  by rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, g.inv_mul, h.mul_inv]; simp⟩

theorem twoSidedMulGL_mulVec (g : GL ι 𝔸) (h : GL κ 𝔸) (x) : (twoSidedMulGL g h).1 *ᵥ x = fun p => (g.1 * Matrix.of (fun i c => x (i, c)) * h.1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

theorem absDet_twoSidedMulGL (g : GL ι 𝔸) (h : GL κ 𝔸) : absDet (twoSidedMulGL g h) = absDet g ^ Fintype.card κ * absDet h ^ Fintype.card ι := by
  simp only [absDet, MonoidHom.comp_apply, ← map_pow inorm, ← map_mul inorm]
  exact congrArg _ (Units.ext (by simp [twoSidedMulGL, Matrix.det_kronecker]))

@[fun_prop] theorem continuous_twoSidedMulGL {X : Type*} [TopologicalSpace X] {g : X → GL ι 𝔸} {h : X → GL κ 𝔸} (a : Continuous g) (b : Continuous h) :
    Continuous fun t => twoSidedMulGL (g t) (h t) := by
  have {g : X → GL ι 𝔸} {h : X → GL κ 𝔸} (a : Continuous g) (b : Continuous h) : Continuous fun t => (twoSidedMulGL (g t) (h t)).1 :=
    continuous_matrix fun i j => ((Units.continuous_val.comp a).matrix_elem i.1 j.1).mul ((Units.continuous_val.comp b).matrix_elem j.2 i.2)
  exact Units.continuous_iff.2 ⟨this a b, this a.inv b.inv⟩

def slide (g : GL ι 𝔸) (h : GL κ 𝔸) : Test (ι × κ) E →ₗ[ℝ] Test (ι × κ) E :=
  ⟨⟨fun Φ => ⟨fun x => Φ.mat (g.1 * Matrix.of (fun i c => x (i, c)) * h.1), by
    obtain ⟨_, _, d⟩ := LevelSeminormBound.of_unit (twoSidedMulGL g h)
    simpa only [twoSidedMulGL_mulVec, mat] using d.isTest Φ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem mat_slide (g : GL ι 𝔸) (h : GL κ 𝔸) (Φ : Test (ι × κ) E) (X) : (slide g h Φ).mat X = Φ.mat (g.1 * X * h.1) := rfl

theorem slide_eq (g : GL ι 𝔸) (h : GL κ 𝔸) (Φ : Test (ι × κ) E) : slide g h Φ = (twoSidedMulGL g h)⁻¹ • Φ := ext fun x => congrArg Φ (twoSidedMulGL_mulVec g h x).symm

end Grand.Test
