import Gln.GaussianModel.AllRanks.TestFunctions.AdelicVectors
import Gln.GaussianModel.AllRanks.TestFunctions.SchwartzSeminorms

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸
open scoped SchwartzMap

variable {ι E F 𝕜 : Type}

structure Test.HasLevel [Zero E] (f : (ι → 𝔸) → E) (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  support {x} : f x ≠ 0 → finite x ∈ lattice ι (N : ℚ)⁻¹
  periodic {x y} : real x = real y → finite x - finite y ∈ lattice ι N → f x = f y

namespace Test.HasLevel

variable [Zero E] [Zero F] [Zero 𝕜] {f : (ι → 𝔸) → E} {g : (ι → 𝔸) → F} {N M : ℕ}

theorem mono (h : HasLevel f N) (d : N ∣ M) (m : M ≠ 0) : HasLevel f M :=
  ⟨m, fun n => lattice_inv_le d m (h.support n), fun a b => h.periodic a (lattice_le_of_dvd d b)⟩

protected theorem eventually (h : HasLevel f N) : ∀ᶠ M in divisible, HasLevel f M := ⟨N, h.ne_zero, fun _ m d => h.mono d m⟩

theorem map₂ (a : HasLevel f N) (b : HasLevel g N) (c : E → F → 𝕜) (z : c 0 0 = 0) : HasLevel (fun x => c (f x) (g x)) N :=
  ⟨a.ne_zero, fun {x} n => (not_and_or.1 fun h : f x = 0 ∧ g x = 0 => n (by rwa [h.1, h.2])).elim a.support b.support,
    fun p q => by rw [a.periodic p q, b.periodic p q]⟩

protected theorem map (a : HasLevel f N) (c : E → F) (z : c 0 = 0) : HasLevel (fun x => c (f x)) N := a.map₂ a (fun e _ => c e) z

protected theorem gcd (a : HasLevel f N) (b : HasLevel f M) : HasLevel f (N.gcd M) := by
  have n := Nat.gcd_ne_zero_left (n := M) a.ne_zero
  have e (y : ι → 𝔸f) : (N.gcd M : ℚ) • y = N.gcdA M • (N : ℚ) • y + N.gcdB M • (M : ℚ) • y := by
    rw [← Int.cast_natCast (N.gcd M), Nat.gcd_eq_gcd_ab]; push_cast; module
  refine ⟨n, fun {x} h => ?_, fun {x y} p q => ?_⟩
  · have k {N} (a : HasLevel f N) : (N : ℚ) • finite x ∈ lattice ι 1 := by simpa [a.ne_zero] using smul_mem_lattice N (a.support h)
    rw [← mul_one _⁻¹, ← smul_mem_lattice_iff (mod_cast n), e]
    exact add_mem (zsmul_mem (k a) _) (zsmul_mem (k b) _)
  · obtain ⟨z, m, h⟩ : ∃ z ∈ lattice ι 1, (N.gcd M : ℚ) • z = finite x - finite y :=
      ⟨_, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).2 n) ▸ smul_mem_lattice (N.gcd M : ℚ)⁻¹ q, smul_inv_smul₀ (mod_cast n) _⟩
    have k (N : ℕ) (c : ℤ) : c • (N : ℚ) • z ∈ lattice ι N := zsmul_mem (by simpa using smul_mem_lattice N m) c
    trans f (vec (real x) (finite y + N.gcdB M • (M : ℚ) • z))
    · exact a.periodic rfl (by rw [finite_vec, ← sub_sub, ← h, e, add_sub_cancel_right]; apply k)
    · exact b.periodic p (by rw [finite_vec, add_sub_cancel_left]; apply k)

end Test.HasLevel

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

structure Test.IsTest (f : (ι → 𝔸) → E) : Prop where
  level : ∃ N, Test.HasLevel f N
  slice (y) : ∃ g : 𝓢(Euc ι, E), ∀ u, f (vec u y) = g u

variable (ι E) in
structure Test where
  toFun : (ι → 𝔸) → E
  isTest' : Test.IsTest toFun

namespace Test

instance : FunLike (Test ι E) (ι → 𝔸) E := ⟨toFun, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr⟩

variable {φ ψ : Test ι E} {N k l : ℕ} {M : ℝ}

@[ext] theorem ext (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : (ι → 𝔸) → E) (h) : ⇑(⟨f, h⟩ : Test ι E) = f := rfl
theorem isTest (φ : Test ι E) : IsTest φ := φ.isTest'

theorem IsTest.add {f g : (ι → 𝔸) → E} : IsTest f → IsTest g → IsTest (f + g) := fun ⟨⟨_, a⟩, p⟩ ⟨⟨_, b⟩, q⟩ =>
  ⟨(a.eventually.and b.eventually).exists.imp fun _ h => h.1.map₂ h.2 (· + ·) (add_zero _), fun y =>
    have ⟨s, p⟩ := p y; have ⟨t, q⟩ := q y; ⟨s + t, fun u => congrArg₂ (· + ·) (p u) (q u)⟩⟩

theorem IsTest.smul {f : (ι → 𝔸) → E} (h : IsTest f) (c : 𝕜) : IsTest (c • f) :=
  ⟨h.level.imp fun _ a => a.map (c • ·) (smul_zero _), fun y => have ⟨s, p⟩ := h.slice y; ⟨c • s, fun u => congrArg (c • ·) (p u)⟩⟩

instance instZero : Zero (Test ι E) := ⟨⟨0, ⟨1, one_ne_zero, fun h => (h rfl).elim, fun _ _ => rfl⟩, fun _ => ⟨0, fun _ => rfl⟩⟩⟩
instance instAdd : Add (Test ι E) := ⟨fun φ ψ => ⟨⇑φ + ⇑ψ, φ.isTest.add ψ.isTest⟩⟩
instance instNeg : Neg (Test ι E) := ⟨fun φ => ⟨-⇑φ, by simpa using φ.isTest.smul (-1 : ℝ)⟩⟩
instance instSub : Sub (Test ι E) := ⟨fun φ ψ => ⟨⇑φ - ⇑ψ, by rw [sub_eq_add_neg]; exact (φ + -ψ).isTest⟩⟩
instance instSMulNat : SMul ℕ (Test ι E) := ⟨fun c φ => ⟨c • ⇑φ, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact φ.isTest.smul _⟩⟩
instance instSMulInt : SMul ℤ (Test ι E) := ⟨fun c φ => ⟨c • ⇑φ, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact φ.isTest.smul _⟩⟩
instance instSMul : SMul 𝕜 (Test ι E) := ⟨fun c φ => ⟨c • ⇑φ, φ.isTest'.smul c⟩⟩

instance instAddCommGroup : AddCommGroup (Test ι E) := DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def coeHom : Test ι E →+ (ι → 𝔸) → E := ⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩

instance instModule : Module 𝕜 (Test ι E) := DFunLike.coe_injective.module 𝕜 coeHom fun _ _ => rfl

@[simp] theorem zero_apply (x) : (0 : Test ι E) x = 0 := rfl
@[simp] theorem add_apply (φ ψ : Test ι E) (x) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] theorem neg_apply (φ : Test ι E) (x) : (-φ) x = -φ x := rfl
@[simp] theorem sub_apply (φ ψ : Test ι E) (x) : (φ - ψ) x = φ x - ψ x := rfl
@[simp] theorem smul_apply (c : 𝕜) (φ : Test ι E) (x) : (c • φ) x = c • φ x := rfl
@[simp] theorem nsmul_apply (c : ℕ) (φ : Test ι E) (x) : (c • φ) x = c • φ x := rfl
@[simp] theorem zsmul_apply (c : ℤ) (φ : Test ι E) (x) : (c • φ) x = c • φ x := rfl

@[simp] theorem sum_apply {α : Type*} (s : Finset α) (φ : α → Test ι E) (x) : (∑ a ∈ s, φ a) x = ∑ a ∈ s, φ a x :=
  map_sum ((Pi.evalAddMonoidHom _ x).comp coeHom) φ s

instance instIsScalarTower {𝕜' : Type} [NormedField 𝕜'] [NormedSpace 𝕜' E] [SMulCommClass ℝ 𝕜' E] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' E] : IsScalarTower 𝕜 𝕜' (Test ι E) :=
  ⟨fun a b φ => ext fun x => smul_assoc a b (φ x)⟩

instance smulCommClass {𝕜' : Type} [NormedField 𝕜'] [NormedSpace 𝕜' E] [SMulCommClass ℝ 𝕜' E] [SMulCommClass 𝕜 𝕜' E] : SMulCommClass 𝕜 𝕜' (Test ι E) :=
  ⟨fun a b φ => ext fun x => smul_comm a b (φ x)⟩

def slice (φ : Test ι E) (y : ι → 𝔸f) : 𝓢(Euc ι, E) := ⟨fun u => φ (vec u y),
  by obtain ⟨g, e⟩ := φ.isTest.slice y; rw [funext e]; exact g.smooth', by obtain ⟨g, e⟩ := φ.isTest.slice y; rw [funext e]; exact g.decay'⟩

@[simp] theorem slice_apply (φ : Test ι E) (y u) : φ.slice y u = φ (vec u y) := rfl
@[simp] theorem slice_zero (y) : (0 : Test ι E).slice y = 0 := rfl
@[simp] theorem slice_add (φ ψ : Test ι E) (y) : (φ + ψ).slice y = φ.slice y + ψ.slice y := rfl
@[simp] theorem slice_neg (φ : Test ι E) (y) : (-φ).slice y = -φ.slice y := rfl
@[simp] theorem slice_sub (φ ψ : Test ι E) (y) : (φ - ψ).slice y = φ.slice y - ψ.slice y := rfl
@[simp] theorem slice_smul (c : 𝕜) (φ : Test ι E) (y) : (c • φ).slice y = c • φ.slice y := rfl

def level (φ : Test ι E) : ℕ := sInf {N | HasLevel φ N}

theorem hasLevel (φ : Test ι E) : HasLevel φ φ.level := Nat.sInf_mem φ.isTest.level
theorem level_pos (φ : Test ι E) : 0 < φ.level := φ.hasLevel.ne_zero.bot_lt
@[simp] theorem level_ne_zero (φ : Test ι E) : φ.level ≠ 0 := φ.hasLevel.ne_zero
theorem one_le_level (φ : Test ι E) : (1 : ℝ) ≤ φ.level := mod_cast φ.level_pos
instance (φ : Test ι E) : NeZero φ.level := ⟨φ.level_ne_zero⟩

theorem HasLevel.dvd (h : HasLevel φ N) : φ.level ∣ N :=
  Nat.gcd_eq_left_iff_dvd.1 (le_antisymm (Nat.gcd_le_left _ φ.level_pos) (Nat.sInf_le (φ.hasLevel.gcd h)))

theorem hasLevel_iff : HasLevel φ N ↔ N ≠ 0 ∧ φ.level ∣ N := ⟨fun h => ⟨h.ne_zero, h.dvd⟩, fun h => φ.hasLevel.mono h.2 h.1⟩
theorem level_dvd (h : N ≠ 0 → HasLevel φ N) : φ.level ∣ N := (eq_or_ne N 0).elim (by simp +contextual) fun n => (h n).dvd

theorem level_add_dvd (a : φ.level ∣ N) (b : ψ.level ∣ N) : (φ + ψ).level ∣ N :=
  level_dvd fun n => (φ.hasLevel.mono a n).map₂ (ψ.hasLevel.mono b n) (· + ·) (add_zero _)

theorem level_smul_dvd (c : 𝕜) (φ : Test ι E) : (c • φ).level ∣ φ.level := HasLevel.dvd (φ.hasLevel.map (c • ·) (smul_zero _))
@[simp] theorem level_zero : (0 : Test ι E).level = 1 := Nat.dvd_one.1 (HasLevel.dvd ⟨one_ne_zero, fun h => (h rfl).elim, fun _ _ => rfl⟩)

@[simp] theorem level_neg (φ : Test ι E) : (-φ).level = φ.level :=
  Nat.dvd_antisymm (by simpa using level_smul_dvd (-1 : ℝ) φ) (by simpa using level_smul_dvd (-1 : ℝ) (-φ))

theorem level_sub_dvd (a : φ.level ∣ N) (b : ψ.level ∣ N) : (φ - ψ).level ∣ N := by rw [sub_eq_add_neg]; exact level_add_dvd a (by simpa)

theorem level_sum_dvd {α : Type*} {s : Finset α} {φ : α → Test ι E} (h : ∀ a ∈ s, (φ a).level ∣ N) : (∑ a ∈ s, φ a).level ∣ N :=
  s.sum_induction φ (·.level ∣ N) (fun _ _ => level_add_dvd) (by simp) h

variable (ι E) in
def atLevel (N : ℕ) : Submodule ℝ (Test ι E) := ⟨⟨⟨{φ | φ.level ∣ N}, level_add_dvd⟩, by simp⟩, fun c φ h => (level_smul_dvd c φ).trans h⟩

@[simp] theorem mem_atLevel : φ ∈ atLevel ι E N ↔ φ.level ∣ N := Iff.rfl

theorem HasLevel.slice_eq (h : HasLevel φ N) {y z} (m : y - z ∈ lattice ι N) : φ.slice y = φ.slice z := SchwartzMap.ext fun _ => h.periodic rfl m
theorem HasLevel.slice_eq_zero (h : HasLevel φ N) {y} (m : y ∉ lattice ι (N : ℚ)⁻¹) : φ.slice y = 0 :=
  SchwartzMap.ext fun u => by_contra fun n => m (h.support (x := vec u y) n)

theorem isLocallyConstant_slice (φ : Test ι E) : IsLocallyConstant φ.slice := (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
  mem_of_superset (((isOpen_lattice (q := φ.level) (by simp)).preimage (continuous_sub_right y)).mem_nhds (by simp)) fun _ => φ.hasLevel.slice_eq

theorem finite_slices (φ : Test ι E) : (Set.range φ.slice).Finite := by
  refine ((Set.finite_range fun t : ι → ZMod (φ.level ^ 2) => φ.slice (cellPoint (φ.level : ℚ)⁻¹ t)).insert 0).subset (Set.range_subset_iff.2 fun y => ?_)
  by_cases m : y ∈ lattice ι (φ.level : ℚ)⁻¹
  · obtain ⟨t, h, -⟩ := existsUnique_cellPoint (by simp) m (φ.level ^ 2)
    exact .inr ⟨t, (φ.hasLevel.slice_eq (by simpa [sq (φ.level : ℚ)] using h)).symm⟩
  · exact .inl (φ.hasLevel.slice_eq_zero m)

def seminorm (φ : Test ι E) (k : ℕ) : ℝ := ⨆ y, Schwartz.size k (φ.slice y)

theorem seminorm_le_iff : φ.seminorm k ≤ M ↔ ∀ y, Schwartz.size k (φ.slice y) ≤ M :=
  ciSup_le_iff (by rw [Set.range_comp' (Schwartz.size k)]; exact (φ.finite_slices.image _).bddAbove)

theorem size_le_seminorm (φ : Test ι E) (k y) : Schwartz.size k (φ.slice y) ≤ φ.seminorm k := seminorm_le_iff.1 le_rfl y
theorem seminorm_nonneg (φ : Test ι E) (k) : 0 ≤ φ.seminorm k := (Schwartz.size_nonneg ..).trans (φ.size_le_seminorm k 0)

theorem seminorm_mono (φ : Test ι E) (h : k ≤ l) : φ.seminorm k ≤ φ.seminorm l :=
  seminorm_le_iff.2 fun y => (Schwartz.size_mono _ h).trans (φ.size_le_seminorm l y)

theorem seminorm_add_le (φ ψ : Test ι E) (k) : (φ + ψ).seminorm k ≤ φ.seminorm k + ψ.seminorm k :=
  seminorm_le_iff.2 fun y => (Schwartz.size_add_le k (φ.slice y) (ψ.slice y)).trans (add_le_add (φ.size_le_seminorm k y) (ψ.size_le_seminorm k y))

theorem seminorm_smul (c : 𝕜) (φ : Test ι E) (k) : (c • φ).seminorm k = ‖c‖ * φ.seminorm k := by
  simp only [seminorm, Real.mul_iSup_of_nonneg (norm_nonneg c), slice_smul, Schwartz.size_smul]

@[simp] theorem seminorm_zero (k) : (0 : Test ι E).seminorm k = 0 := by simp [seminorm]
@[simp] theorem seminorm_neg (φ : Test ι E) (k) : (-φ).seminorm k = φ.seminorm k := by simp [seminorm]
theorem seminorm_sub_le (φ ψ : Test ι E) (k) : (φ - ψ).seminorm k ≤ φ.seminorm k + ψ.seminorm k := by simpa [sub_eq_add_neg] using φ.seminorm_add_le (-ψ) k

theorem seminorm_sum_le {α : Type*} (s : Finset α) (φ : α → Test ι E) (k) : (∑ a ∈ s, φ a).seminorm k ≤ ∑ a ∈ s, (φ a).seminorm k :=
  Finset.le_sum_of_subadditive (seminorm · k) (seminorm_zero k).le (seminorm_add_le · · k) s φ

theorem le_seminorm (φ : Test ι E) (k x) : (1 + ‖real x‖) ^ k * ‖φ x‖ ≤ φ.seminorm k :=
  (Schwartz.apply_le_size (φ.slice (finite x)) k (real x)).trans (φ.size_le_seminorm k _)

theorem norm_le_seminorm (φ : Test ι E) (k x) : ‖φ x‖ ≤ φ.seminorm k := le_trans (by simpa using φ.le_seminorm 0 x) (φ.seminorm_mono k.zero_le)

def Decays (k : ℕ) (M : ℝ) (f : (ι → 𝔸) → E) : Prop := ∀ y, Schwartz.Decays k M fun u => f (vec u y)

theorem Decays.le (h : Decays k M φ) : φ.seminorm k ≤ M := seminorm_le_iff.2 fun y => Schwartz.decays_iff.1 (h y)
theorem decays (φ : Test ι E) (k) : Decays k (φ.seminorm k) φ := fun y => Schwartz.decays_iff.2 (φ.size_le_seminorm k y)

theorem HasLevel.isTest {f : (ι → 𝔸) → E} (h : HasLevel f N) (d : ∀ k, ∃ M, Decays k M f) : IsTest f :=
  ⟨⟨N, h⟩, fun y => ⟨Schwartz.ofDecays _ fun k => (d k).imp fun _ b => b y, fun _ => rfl⟩⟩

protected def gauge (φ : Test ι E) (k : ℕ) : ℝ := (φ.level : ℝ) ^ k * φ.seminorm k

theorem gauge_le (h : φ.level ∣ N) (n : N ≠ 0) (b : φ.seminorm k ≤ M) : φ.gauge k ≤ (N : ℝ) ^ k * M :=
  mul_le_mul (by gcongr; exact Nat.le_of_dvd n.bot_lt h) b (φ.seminorm_nonneg k) (by positivity)

protected theorem gauge_nonneg (φ : Test ι E) (k) : 0 ≤ φ.gauge k := mul_nonneg (by positivity) (φ.seminorm_nonneg k)

theorem le_gauge (φ : Test ι E) {j : ℕ} (a : j ≤ l) (b : k ≤ l) : (φ.level : ℝ) ^ j * φ.seminorm k ≤ φ.gauge l :=
  mul_le_mul (pow_le_pow_right₀ φ.one_le_level a) (φ.seminorm_mono b) (φ.seminorm_nonneg k) (by positivity)

protected theorem gauge_mono (φ : Test ι E) (h : k ≤ l) : φ.gauge k ≤ φ.gauge l := φ.le_gauge h h
theorem seminorm_le_gauge (φ : Test ι E) (k) : φ.seminorm k ≤ φ.gauge k := by simpa using φ.le_gauge k.zero_le le_rfl
theorem norm_le_gauge (φ : Test ι E) (k x) : ‖φ x‖ ≤ φ.gauge k := (φ.norm_le_seminorm k x).trans (φ.seminorm_le_gauge k)
@[simp] protected theorem gauge_zero (k) : (0 : Test ι E).gauge k = 0 := by simp [Test.gauge]
@[simp] protected theorem gauge_neg (φ : Test ι E) (k) : (-φ).gauge k = φ.gauge k := by simp [Test.gauge]

protected theorem gauge_pos (h : φ ≠ 0) (k) : 0 < φ.gauge k :=
  have ⟨x, n⟩ := DFunLike.ne_iff.1 h
  (norm_pos_iff.2 n).trans_le (φ.norm_le_gauge k x)

protected theorem gauge_smul (c : 𝕜) (φ : Test ι E) (k) : (c • φ).gauge k = ‖c‖ * φ.gauge k := by
  obtain rfl | n := eq_or_ne c 0
  · simp
  · rw [Test.gauge, Nat.dvd_antisymm (level_smul_dvd c φ) (by simpa [n] using level_smul_dvd c⁻¹ (c • φ)), seminorm_smul, mul_left_comm]; rfl

@[fun_prop] protected theorem continuous (φ : Test ι E) : Continuous φ := continuous_iff_continuousAt.2 fun x =>
  ((φ.slice (finite x)).continuous.comp continuous_real).continuousAt.congr <|
    ((φ.isLocallyConstant_slice.comp_continuous continuous_finite).eventually_eq x).mono fun z h => congr($h.symm (real z))

def envelope (N k : ℕ) (x : ι → 𝔸) : ℝ := (lattice ι (N : ℚ)⁻¹ : Set (ι → 𝔸f)).indicator 1 (finite x) * ((1 + ‖real x‖) ^ k)⁻¹

theorem envelope_nonneg (N k) (x : ι → 𝔸) : 0 ≤ envelope N k x := mul_nonneg (Set.indicator_nonneg (by simp) _) (by positivity)

theorem HasLevel.le_envelope (h : HasLevel φ N) (k x) : ‖φ x‖ ≤ φ.seminorm k * envelope N k x := by
  obtain z | n := eq_or_ne (φ x) 0
  · simpa [z] using mul_nonneg (φ.seminorm_nonneg k) (envelope_nonneg N k x)
  · rw [envelope, Set.indicator_of_mem (h.support n), Pi.one_apply, one_mul, le_mul_inv_iff₀' (by positivity)]; exact φ.le_seminorm k x

theorem integrable_envelope (N) (h : Fintype.card ι < k) : Integrable (envelope (ι := ι) N k) :=
  integrable_parts (𝕜 := ℝ) (f := fun u : Euc ι => ((1 + ‖u‖) ^ k)⁻¹) ((integrableOn_const isCompact_lattice.measure_ne_top).integrable_indicator isCompact_lattice.measurableSet)
    (by simpa using integrable_one_add_norm (E := Euc ι) (μ := volume) (r := k) (by simpa))

@[fun_prop] protected theorem integrable (φ : Test ι E) : Integrable φ :=
  ((integrable_envelope _ (lt_add_one _)).const_mul _).mono' (φ.continuous.aestronglyMeasurable) (.of_forall (φ.hasLevel.le_envelope _))

variable (ι E) in
theorem integral_norm_le : ∃ C > 0, ∀ φ : Test ι E, ∫ x, ‖φ x‖ ≤ C * ((φ.level : ℝ) ^ Fintype.card ι * φ.seminorm (Fintype.card ι + 1)) := by
  refine ⟨max (∫ u : Euc ι, ((1 + ‖u‖) ^ (Fintype.card ι + 1))⁻¹) 1, by simp, fun φ => ?_⟩
  refine (integral_mono φ.integrable.norm ((integrable_envelope _ (lt_add_one _)).const_mul _) (φ.hasLevel.le_envelope _)).trans ?_
  have e : ∫ x : ι → 𝔸, envelope φ.level (Fintype.card ι + 1) x = _ := integral_parts (𝕜 := ℝ) _ fun u : Euc ι => ((1 + ‖u‖) ^ (Fintype.card ι + 1))⁻¹
  rw [integral_const_mul, e, integral_indicator_one isCompact_lattice.measurableSet, volume_lattice (by simp)]
  have := φ.seminorm_nonneg (Fintype.card ι + 1)
  grw [← le_max_left]
  exact le_of_eq (by simp; ring)

variable (ι E) in
theorem norm_integral_le : ∃ C > 0, ∀ φ : Test ι E, ‖∫ x, φ x‖ ≤ C * φ.gauge (Fintype.card ι + 1) :=
  (integral_norm_le ι E).imp fun C ⟨p, h⟩ => ⟨p, fun φ => by grw [norm_integral_le_integral_norm, h, φ.le_gauge (Nat.le_succ _) le_rfl]⟩

def mass : Test ι E →ₗ[ℝ] E := ⟨⟨fun φ => ∫ x, φ x, fun φ ψ => integral_add φ.integrable ψ.integrable⟩, fun c φ => integral_smul c φ⟩

def eval (x : ι → 𝔸) : Test ι E →ₗ[ℝ] E := ⟨⟨fun φ => φ x, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem mass_apply (φ : Test ι E) : mass φ = ∫ x, φ x := rfl
@[simp] theorem eval_apply (φ : Test ι E) (x) : eval x φ = φ x := rfl

end Test

end Grand
