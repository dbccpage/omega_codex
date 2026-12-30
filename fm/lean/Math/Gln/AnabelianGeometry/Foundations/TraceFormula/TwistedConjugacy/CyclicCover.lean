import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.DeepCommutantLattices
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem exists_mem_not_mem_forall_maximalSpectrum {R A : Type} [CommRing R] [Finite (MaximalSpectrum R)] [AddCommGroup A] [Module R A] (M : Submodule R A)
    (N : MaximalSpectrum R → Submodule R A) (h1 : ∀ p, ∀ r ∈ p.asIdeal, ∀ m ∈ M, r • m ∈ N p) (h2 : ∀ p, ∃ m ∈ M, m ∉ N p) :
    ∃ m ∈ M, ∀ p, m ∉ N p := by
  have := Fintype.ofFinite (MaximalSpectrum R)
  choose m h2 h3 using h2
  have := fun p : MaximalSpectrum R => Ideal.exists_forall_sub_mem_ideal (I := fun q : MaximalSpectrum R => q.asIdeal)
    (fun a b h => MaximalSpectrum.isCoprime_of_ne h) (Pi.single p 1)
  choose e he using this
  refine ⟨∑ p, e p • m p, sum_mem fun p _ => M.smul_mem _ (h2 p), fun q h => h3 q ?_⟩
  have := sub_mem h (sum_mem (t := Finset.univ) fun p _ => h1 q _ (he p q) _ (h2 p))
  simpa [sub_smul, Pi.single_apply] using this

variable {E S I : Type} [Field E] [CommRing S] [Algebra E S] [Fintype I]

structure CyclicCoverData (θ : S →ₐ[E] S) (n : ℕ) (tr : S →ₗ[E] E) (β β' : I → S) (κ : S) (R : Subring E) (R' : Subring S) : Prop where
  n1 : 0 < n
  ord : θ ^ n = 1
  sum : ∀ s, algebraMap E S (tr s) = ∑ a ∈ Finset.range n, (θ ^ a) s
  ort : ∀ a < n, ∑ j, β j * (θ ^ a) (β' j) = if a = 0 then 1 else 0
  one : tr κ = 1
  i : ∀ y ∈ R, algebraMap E S y ∈ R'
  th : ∀ y ∈ R', θ y ∈ R'
  t : ∀ y ∈ R', tr y ∈ R
  b : ∀ j, β j ∈ R' ∧ β' j ∈ R'
  k : κ ∈ R'

def MultiplesSubmodule (R' : Subring S) (d : E) : Submodule R' S where
  carrier := {y | ∃ r ∈ R', y = d • r}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, h', rfl⟩; exact ⟨_, add_mem h h', (smul_add ..).symm⟩
  zero_mem' := ⟨0, zero_mem _, (smul_zero _).symm⟩
  smul_mem' := by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, mul_mem c.2 h, mul_smul_comm d c.1 a⟩

variable {θ : S →ₐ[E] S} {n : ℕ} {tr : S →ₗ[E] E} {β β' : I → S} {κ : S} {R : Subring E} {R' : Subring S}

theorem partialNorm_succ (ε : S) (a : ℕ) : nm θ (a + 1) ε = nm θ a ε * (θ ^ a) ε := by rw [twistedNorm_succ, AlgHom.coe_pow]
theorem apply_pow_apply (a : ℕ) (y : S) : θ ((θ ^ a) y) = (θ ^ (a + 1)) y := by rw [pow_succ']; rfl
theorem partialNorm_succ_left (ε : S) (a : ℕ) : nm θ (a + 1) ε = ε * θ (nm θ a ε) := by
  induction a with
  | zero => simp [nm]
  | succ a ih => rw [partialNorm_succ, ih, mul_assoc, ← apply_pow_apply, ← map_mul, ← partialNorm_succ, ih]
theorem partialNorm_mul (ε η : S) (a : ℕ) : nm θ a (ε * η) = nm θ a ε * nm θ a η := by
  induction a with
  | zero => simp [nm]
  | succ a ih => simp only [partialNorm_succ, ih, map_mul]; ring
theorem partialNorm_one (a : ℕ) : nm θ a 1 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [partialNorm_succ, ih]

def CyclicTwistedTrace (θ : S →ₐ[E] S) (n : ℕ) (ε : S) : S →ₗ[E] S := ∑ a ∈ Finset.range n, LinearMap.mulLeft E (nm θ a ε) ∘ₗ (θ ^ a).toLinearMap
theorem twistedTrace_apply (ε b : S) : CyclicTwistedTrace θ n ε b = ∑ a ∈ Finset.range n, nm θ a ε * (θ ^ a) b := by simp [CyclicTwistedTrace, -AlgHom.coe_pow]

variable (D : CyclicCoverData θ n tr β β' κ R R')
include D

theorem CyclicCoverData.tw (ε b : S) : ε * θ (CyclicTwistedTrace θ n ε b) = CyclicTwistedTrace θ n ε b + (nm θ n ε - 1) * b := by
  have h := (Finset.sum_range_succ (fun a => nm θ a ε * (θ ^ a) b) n).symm.trans (Finset.sum_range_succ' _ n)
  simp only [partialNorm_succ_left, ← apply_pow_apply, D.ord, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, ← twistedTrace_apply, pow_zero, AlgHom.one_apply,
    show nm θ 0 ε = 1 from rfl] at h
  linear_combination -h

theorem CyclicCoverData.rec' (ε m : S) : ∑ j, β j * CyclicTwistedTrace θ n ε (β' j * m) = m := by
  simp only [twistedTrace_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun a => if a = 0 then m else 0) fun a ha => ?_]
  · simp [D.n1]
  · have := D.ort a (Finset.mem_range.1 ha)
    rw [Finset.sum_congr rfl (g := fun j => β j * (θ ^ a) (β' j) * (nm θ a ε * (θ ^ a) m)) fun j _ => by rw [map_mul]; ring,
      ← Finset.sum_mul, this]
    split_ifs with h
    · subst h; simp [nm]
    · simp

theorem CyclicCoverData.sum_trace_smul_dual_basis (m : S) : ∑ j, tr (β' j * m) • β j = m := by
  simpa only [twistedTrace_apply, partialNorm_one, one_mul, ← D.sum, Algebra.smul_def, mul_comm] using D.rec' 1 m

theorem CyclicCoverData.pw {y : S} (h : y ∈ R') (a : ℕ) : (θ ^ a) y ∈ R' := by
  induction a with
  | zero => exact h
  | succ a ih => rw [← apply_pow_apply]; exact D.th _ ih

theorem CyclicCoverData.nm {y : S} (h : y ∈ R') (a : ℕ) : nm θ a y ∈ R' := by
  induction a with
  | zero => exact one_mem _
  | succ a ih => rw [partialNorm_succ]; exact mul_mem ih (D.pw h a)

theorem CyclicCoverData.sm {y : E} {s : S} (h : y ∈ R) (h' : s ∈ R') : y • s ∈ R' := by rw [Algebra.smul_def]; exact mul_mem (D.i _ h) h'

theorem CyclicCoverData.fix {d : E} {z : S} (h : θ z - z ∈ MultiplesSubmodule R' d) : algebraMap E S (tr (κ * z)) - z ∈ MultiplesSubmodule R' d := by
  have a : ∀ a : ℕ, (θ ^ a) z - z ∈ MultiplesSubmodule R' d := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      obtain ⟨r, hr, e⟩ := ih
      convert add_mem h (⟨θ r, D.th _ hr, by rw [e, map_smul]⟩ : θ ((θ ^ a) z - z) ∈ MultiplesSubmodule R' d) using 1
      rw [map_sub, apply_pow_apply]; ring
  convert sum_mem (t := Finset.range n) fun i _ => Submodule.smul_mem _ ⟨_, D.pw D.k i⟩ (a i) using 1
  simp only [Subring.smul_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_mul, ← D.sum, D.one, map_one, one_mul]

theorem CyclicCoverData.unit {c : R} (hc : c ∈ (⊥ : Ideal R).jacobson) {r : S} (hr : r ∈ R') : ∃ v ∈ R', (1 + c.1 • r) * v = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero D.n1.ne'
  have h0 := add_mem (one_mem _) (D.sm c.2 hr)
  have h1 : ∀ a, ConstantExtensionBaseChange.nm θ a (1 + c.1 • r) - 1 ∈ MultiplesSubmodule R' c.1 := fun a => by
    induction a with
    | zero => simp [ConstantExtensionBaseChange.nm]
    | succ a ih =>
      convert add_mem ih (⟨_, mul_mem (D.nm h0 a) (D.pw hr a), rfl⟩ : _ ∈ MultiplesSubmodule R' c.1) using 1
      rw [partialNorm_succ, map_add, map_one, map_smul, ← mul_smul_comm]; ring
  obtain ⟨r1, h2, h3⟩ := h1 (m + 1)
  obtain ⟨_, -, h4⟩ := D.fix (d := 0) (z := ConstantExtensionBaseChange.nm θ (m + 1) (1 + c.1 • r)) (by
    rw [sub_eq_zero.2]; · exact zero_mem _
    conv_lhs => rw [partialNorm_succ, map_mul, apply_pow_apply, D.ord]
    rw [partialNorm_succ_left, mul_comm]; rfl)
  obtain ⟨w, hw⟩ := (Ideal.mem_jacobson_bot.1 hc ⟨_, D.t _ (mul_mem D.k h2)⟩).exists_right_inv
  have hw : (c.1 * _ + 1) * w.1 = 1 := congrArg Subtype.val hw
  refine ⟨_, mul_mem (D.th _ (D.nm h0 m)) (D.i _ w.2), ?_⟩
  rw [zero_smul, sub_eq_zero] at h4
  rw [← mul_assoc, ← partialNorm_succ_left, ← h4, sub_eq_iff_eq_add.1 h3, mul_add, mul_smul_comm, mul_one, map_add, map_smul, D.one, ← map_mul,
    smul_eq_mul, hw, map_one]

theorem CyclicCoverData.lat (den : ∀ y : S, ∃ d ∈ R, d ≠ 0 ∧ d • y ∈ R') {ε : S} (h : ConstantExtensionBaseChange.nm θ n ε ∈ R') : ∃ M : Submodule R S,
    (∀ m ∈ M, m ∈ R' ∧ CyclicTwistedTrace θ n ε m ∈ M ∧ ∀ r ∈ R', r * m ∈ M) ∧ ∃ d : E, d ≠ 0 ∧ d • (1 : S) ∈ M := by
  let M : Submodule R S :=
    { carrier := {m | ∀ a < n, ConstantExtensionBaseChange.nm θ a ε * (θ ^ a) m ∈ R'}
      add_mem' := fun h h' a ha => by rw [map_add, mul_add]; exact add_mem (h a ha) (h' a ha)
      zero_mem' := fun a _ => by simp
      smul_mem' := fun c m h a ha => by rw [Subring.smul_def, map_smul, mul_smul_comm]; exact D.sm c.2 (h a ha) }
  have h0 : ∀ m ∈ M, m ∈ R' := fun m h => by simpa [ConstantExtensionBaseChange.nm] using h 0 D.n1
  have h1 : ∀ m ∈ M, ε * θ m ∈ M := fun m hm a ha => by
    rw [map_mul, ← mul_assoc, ← partialNorm_succ, show (θ ^ a) (θ m) = (θ ^ (a + 1)) m from by rw [pow_succ]; rfl]
    rcases (Nat.succ_le_of_lt ha).lt_or_eq with e | e
    · exact hm _ e
    · rw [show a + 1 = n from e, D.ord]; exact mul_mem h (h0 m hm)
  refine ⟨M, fun m hm => ⟨h0 m hm, ?_, fun r hr a ha => ?_⟩, ?_⟩
  · rw [twistedTrace_apply]
    refine sum_mem fun a ha => ?_
    clear ha
    induction a with
    | zero => simpa [ConstantExtensionBaseChange.nm] using hm
    | succ a ih => rw [partialNorm_succ_left, ← apply_pow_apply, mul_assoc, ← map_mul]; exact h1 _ ih
  · rw [map_mul, mul_left_comm]; exact mul_mem (D.pw hr a) (hm a ha)
  · choose d a b c using den
    refine ⟨∏ i ∈ Finset.range n, d (ConstantExtensionBaseChange.nm θ i ε), Finset.prod_ne_zero_iff.2 fun _ _ => b _, fun i hi => ?_⟩
    rw [map_smul, map_one, mul_smul_comm, mul_one, ← Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi), mul_smul]
    exact D.sm (prod_mem fun _ _ => a _) (c _)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
