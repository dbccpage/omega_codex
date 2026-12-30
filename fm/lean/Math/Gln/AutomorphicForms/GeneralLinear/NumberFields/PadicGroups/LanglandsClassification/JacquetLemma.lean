import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Subquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BlockDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.JacquetExponents
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem eigen_iff [FiniteDimensional ℂ V] {T : Module.End ℂ V} {c : ℂ} : (∃ x ≠ 0, T x = c • x) ↔ ∃ l : Module.Dual ℂ V, l ≠ 0 ∧ ∀ x, l (T x) = c * l x := by
  have : (∃ x ≠ 0, T x = c • x) ↔ LinearMap.range (T - c • 1) ≠ ⊤ := by
    rw [Ne, ← LinearMap.ker_eq_bot_iff_range_eq_top, ← Ne, Submodule.ne_bot_iff]; simp [sub_eq_zero, and_comm]
  refine this.trans ⟨fun h => ?_, fun ⟨l, a, b⟩ h => a (LinearMap.ext fun y => ?_)⟩
  · obtain ⟨l, a, b⟩ := Submodule.exists_le_ker_of_lt_top _ h.lt_top
    exact ⟨l, a, fun x => by simpa [sub_eq_zero] using b (LinearMap.mem_range_self _ x)⟩
  · obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.1 h y
    simp [b]
theorem exists_limit (f : ℕ → Module.Dual ℂ V) (h : ∀ x, ∀ᶠ j in atTop, f (j + 1) x = f j x) : ∃ ℓ : Module.Dual ℂ V, ∀ x, ∀ᶠ j in atTop, f j x = ℓ x := by
  have (x : V) : ∃ y, ∀ᶠ j in atTop, f j x = y := by
    obtain ⟨N, a⟩ := eventually_atTop.1 (h x)
    exact ⟨f N x, eventually_atTop.2 ⟨N, Nat.le_induction rfl fun j b c => (a j b).trans c⟩⟩
  choose ℓ a using this
  refine ⟨⟨⟨ℓ, fun x y => ?_⟩, fun c x => ?_⟩, a⟩
  · obtain ⟨j, b, c, d⟩ := ((a (x + y)).and ((a x).and (a y))).exists
    rw [← b, ← c, ← d, map_add]
  · obtain ⟨j, b, d⟩ := ((a (c • x)).and (a x)).exists
    simp only [← b, ← d, map_smul, RingHom.id_apply]
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} (L : Place v) (π : Adm v n) (e : Level v) {x : π.V} {c : ℂ} {J : Type} [AddCommGroup J] [Module ℂ J]
theorem isCompact_level_inf_upperGroup : IsCompact ((e.sub n ⊓ upperGrp k : Subgroup (GLv v n)) : Set (GLv v n)) := e.compact_inf isClosed_upper
theorem compM : IsCompact ((e.sub n ⊓ leviGrp k : Subgroup (GLv v n)) : Set (GLv v n)) := e.compact_inf isClosed_diagBlocks
theorem avg_eq (h : Fixed π.ρ (e.grp n ∩ {g | g ∈ parabBar k}) x) : π.avg e x = π.mean (e.sub n ⊓ upperGrp k) x :=
  mean_eq_of_split π.smooth (e.compact n) (isCompact_level_inf_upperGroup e) inf_le_left fun κ a => have ⟨u, b, c⟩ := grp_split k a
    ⟨u, b, by rw [← mul_inv_cancel_left u κ, rep_mul, h _ ⟨Level.mul_mem (Level.inv_mem b.1) a, c⟩]⟩
theorem fixed_pow (h : Fixed π.ρ (e.grp n) x) (j : ℕ) : Fixed π.ρ (e.grp n ∩ {g | g ∈ parabBar k}) (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) :=
  h.move fun _ a => grp_parabBar_conj (norm_unif_lt L.unif).le j a.1 a.2
theorem pow_comm {y : GLv v n} (h : y ∈ diagBlocks k) (j : ℕ) : blockScalarDiagonal k L.ϖ ^ j * y = y * blockScalarDiagonal k L.ϖ ^ j := by rw [← partialScalar_pow, dia_mul_comm_of_mem_diagBlocks h]
theorem eventually_fixed (h : Fixed π.ρ (e.grp n ∩ diagBlocks k) x) : ∀ᶠ j in atTop, Fixed π.ρ (e.grp n ∩ {g | g ∈ parabBar k}) (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) := by
  obtain ⟨d, a⟩ := π.exists_level x
  filter_upwards [contract_lower (norm_unif_lt L.unif) d ((e.isCompact n).inter_right (isClosed_lower (k := k))) Set.inter_subset_right] with j b g hg
  obtain ⟨y, c, -, c', -, c''⟩ := parabBar_split hg.2
  have := c'' e hg.1
  rw [← mul_inv_cancel_left y g, rep_mul, a.move b _ ⟨Level.mul_mem (Level.inv_mem this) hg.1, c'⟩, ← rep_mul, ← pow_comm L c, rep_mul, h y ⟨this, c⟩]
theorem avg_step (h : Fixed π.ρ (e.grp n ∩ {g | g ∈ parabBar k}) x) : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) (π.avg e x)) = π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) x) := by
  rw [avg_eq π e h]
  exact mean_move_mean π.smooth (e.compact n) (isCompact_level_inf_upperGroup e) (fun a b => by simpa [Level.mem_sub] using grp_parab_conj (norm_unif_lt L.unif).le 1 b.1 (parab_of_upper k b.2)) x
theorem avg_pow_mean (j : ℕ) : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) (π.mean (e.sub n ⊓ leviGrp k) x)) = π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) :=
  mean_move_mean π.smooth (e.compact n) (compM e) (fun a b => by rw [pow_comm L b.2, mul_inv_cancel_right]; exact b.1) x
theorem eventually_step (x : π.V) : ∀ᶠ j in atTop, π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) (π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x))) = π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ (j + 1)) x) := by
  filter_upwards [eventually_fixed L π e (k := k) (mean_fixed π.smooth (compM e) x)] with j a
  rw [← avg_pow_mean, avg_step L π e a, ← rep_mul, ← pow_succ', avg_pow_mean]
theorem fixed_step (h : Fixed π.ρ (e.grp n) x) (j : ℕ) : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) (π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x))) = π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ (j + 1)) x) := by
  rw [avg_step L π e (fixed_pow L π e h j), ← rep_mul, ← pow_succ']

variable {L π e} {ℓ : π.V →ₗ[ℂ] J}
theorem apply_avg (hℓ : π.Eigenmap L k c ℓ) (h : Fixed π.ρ (e.grp n ∩ {g | g ∈ parabBar k}) x) : ℓ (π.avg e x) = ℓ x := by
  rw [avg_eq π e h]; exact apply_mean π.smooth (isCompact_level_inf_upperGroup e) ℓ fun u a => (hℓ.2 x).1 u a.2
theorem apply_T (hℓ : π.Eigenmap L k c ℓ) (h : Fixed π.ρ (e.grp n) x) : ℓ (π.T L k e x) = c • ℓ x := by
  rw [π.T_eq, map_smul, apply_avg hℓ (by simpa using fixed_pow L π e h 1), (hℓ.2 x).2]
theorem apply_pow (hℓ : π.Eigenmap L k c ℓ) (j : ℕ) (x : π.V) : ℓ (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) = (c / half v n k) ^ j • ℓ x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', rep_mul, pow_succ', mul_smul, ← ih, div_eq_inv_mul, mul_smul, ← (hℓ.2 _).2, inv_smul_smul₀ half_ne_zero]
theorem vector {ℓ : Module.Dual ℂ π.V} {E : Submodule ℂ π.V} (hℓ : π.Eigenmap L k c ℓ) (h : ∀ x ∈ E, Fixed π.ρ (e.grp n) x ∧ π.T L k e x ∈ E) (h' : ∃ x ∈ E, ℓ x ≠ 0) :
    ∃ x ∈ E, π.Eigenvector L k c e x := by
  have : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le (S₂ := π.fixed e) fun x a => (h x a).1
  obtain ⟨y, a, b⟩ := h'
  obtain ⟨x, d, d'⟩ := (eigen_iff (T := (π.HeckeLinearMap₂ e L k).restrict (p := E) fun x a => by simpa using (h x a).2) (c := c)).2
    ⟨ℓ ∘ₗ E.subtype, fun z => b congr($z ⟨y, a⟩), fun x => by simpa using apply_T hℓ (h _ x.2).1⟩
  exact ⟨x, x.2, hℓ.1, fun z => d (Subtype.ext z), by simpa using congrArg Subtype.val d'⟩
theorem vector_fixed {ℓ : Module.Dual ℂ π.V} (hℓ : π.Eigenmap L k c ℓ) (h : Fixed π.ρ (e.grp n) x) (h' : ℓ x ≠ 0) : ∃ y, π.Eigenvector L k c e y :=
  (vector (E := π.fixed e) hℓ (fun x a => ⟨a, π.T_fixed e L k x⟩) ⟨x, h, h'⟩).imp fun _ a => a.2
theorem jacquet (e : Level v) (hℓ : π.Eigenmap L k c ℓ) (h : ∀ g ∈ e.grp n ∩ diagBlocks k, ℓ (π.ρ g x) = ℓ x) : ∃ y, Fixed π.ρ (e.grp n) y ∧ ℓ y = ℓ x := by
  obtain ⟨j, a⟩ := (eventually_fixed L π e (k := k) (mean_fixed π.smooth (compM e) x)).exists
  refine ⟨((c / half v n k) ^ j)⁻¹ • π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) (π.mean (e.sub n ⊓ leviGrp k) x)), (π.fixed e).smul_mem _ (π.avg_fixed e _), ?_⟩
  rw [map_smul, apply_avg hℓ a, apply_pow hℓ, inv_smul_smul₀ (pow_ne_zero _ (div_ne_zero hℓ.1 half_ne_zero)), apply_mean π.smooth (compM e) ℓ h]
theorem exists_eigenmap (h : π.Eigenvector L k c e x) : ∃ ℓ : Module.Dual ℂ π.V, ℓ ≠ 0 ∧ π.Eigenmap L k c ℓ := by
  obtain ⟨l, a, b⟩ := (eigen_iff (T := π.HeckeOnFixed e L k) (c := c)).1 ⟨⟨x, h.fixed⟩, fun z => h.2.1 (congrArg Subtype.val z), Subtype.ext (by simpa using h.2.2)⟩
  have hc := h.1
  have hh := half_ne_zero (v := v) (n := n) (k := k)
  let f (j : ℕ) : Module.Dual ℂ π.V := (half v n k / c) ^ j • l ∘ₗ π.toFixed e ∘ₗ π.ρ (blockScalarDiagonal k L.ϖ ^ j)
  have hf j y : f j y = (half v n k / c) ^ j * l (π.toFixed e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) y)) := rfl
  have step j y (z : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) (π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) y))) = π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ (j + 1)) y)) : f (j + 1) y = f j y := by
    have := b (π.toFixed e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) y))
    rw [show π.HeckeOnFixed e L k _ = half v n k • π.toFixed e (π.ρ (blockScalarDiagonal k L.ϖ ^ (j + 1)) y) from Subtype.ext (by simp [π.T_eq, z, -map_pow]), map_smul, smul_eq_mul] at this
    rw [hf, hf, pow_succ, mul_assoc, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hc]
  obtain ⟨ℓ, d⟩ := exists_limit f fun y => (eventually_step L π e y).mono fun j => step j y
  refine ⟨ℓ, fun z => a (LinearMap.ext fun y => ?_), hc, fun y => ⟨fun u hu => ?_, ?_⟩⟩
  · have (j : ℕ) : f j y = l y := by
      induction j with
      | zero => simp [hf, π.toFixed_coe]
      | succ j ih => rw [step j y (fixed_step L π e y.2 j), ih]
    obtain ⟨j, i⟩ := (d y).exists
    rw [← this j, i, z]; rfl
  · obtain ⟨j, i, i', i''⟩ := ((d y).and ((d (π.ρ u y)).and (contract_upper (norm_unif_lt L.unif) e isCompact_singleton (Set.singleton_subset_iff.2 hu)))).exists
    rw [← i, ← i', hf, hf, ← π.toFixed_move e (i'' u rfl) (π.ρ _ y), ← rep_mul, ← rep_mul, inv_mul_cancel_right]
  · obtain ⟨j, i, i'⟩ := (((tendsto_add_atTop_nat 1).eventually (d y)).and (d (π.ρ (blockScalarDiagonal k L.ϖ) y))).exists
    rw [← i, ← i', hf, hf, ← rep_mul, ← pow_succ, pow_succ (half v n k / c), smul_eq_mul, smul_eq_mul]
    field_simp
theorem functional (hk : k ≤ n) : π.Exponent L k c ↔ ∃ ℓ : Module.Dual ℂ π.V, ℓ ≠ 0 ∧ π.Eigenmap L k c ℓ :=
  ⟨fun ⟨_, _, _, h⟩ => exists_eigenmap h, fun ⟨_, a, b⟩ => have ⟨x, d⟩ := DFunLike.ne_iff.1 a; have ⟨e, h⟩ := π.exists_level x; ⟨hk, e, vector_fixed b h d⟩⟩

end GeneralLinearForms.LocalBijection.JacquetExponents
