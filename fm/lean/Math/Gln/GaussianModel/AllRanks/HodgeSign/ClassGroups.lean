import Gln.GaussianModel.AllRanks.HodgeSign.BoundedCombinations02

namespace Grand.Sign
open Pointwise Submodule Filter Topology
variable {A : Type*} [CommRing A] [Algebra ℝ A] {H H' v x y pt : A} {d : ℕ} {V : Submodule ℝ A}

variable (A) in
structure Cone extends AddSubmonoid A where
  smul_mem' {q : ℚ} {x : A} : 0 ≤ q → x ∈ carrier → (q : ℝ) • x ∈ carrier

namespace Cone

instance : SetLike (Cone A) A where
  coe F := F.carrier
  coe_injective := by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟩; rfl

instance : AddSubmonoidClass (Cone A) A where
  add_mem {F} := F.add_mem'
  zero_mem F := F.zero_mem'

variable (F : Cone A)

theorem smul_mem {q : ℚ} (p : 0 ≤ q) (m : x ∈ F) : (q : ℝ) • x ∈ F := F.smul_mem' p m

def below (H : A) : AddSubgroup A where
  carrier := {v | ∃ n : ℕ, n • H + v ∈ F ∧ n • H - v ∈ F}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, a, b⟩ ⟨m, c, d⟩ => ⟨n + m, by convert add_mem a c using 1; module, by convert add_mem b d using 1; module⟩
  neg_mem' := fun ⟨n, a, b⟩ => ⟨n, by rwa [← sub_eq_add_neg], by rwa [sub_neg_eq_add]⟩

variable {F}

theorem below_mono (h : H' - H ∈ F) : F.below H ≤ F.below H' := fun _ ⟨n, a, b⟩ =>
  ⟨n, by convert add_mem a (nsmul_mem h n) using 1; module, by convert add_mem b (nsmul_mem h n) using 1; module⟩

theorem mem_below (a : v ∈ F) (b : H - v ∈ F) : v ∈ F.below H := below_mono b ⟨1, by simpa using add_mem a a, by simp⟩

theorem eventually_mem (h : H ∈ F) (m : v ∈ F.below H) : ∀ᶠ ε : ℚ in 𝓝[>] 0, H + (ε : ℝ) • v ∈ F := by
  obtain ⟨n, a, -⟩ := m
  have t : Tendsto (fun ε : ℚ => ε * n) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_id.mul_const (n : ℚ)).mono_left (nhdsWithin_le_nhds (a := 0))
  filter_upwards [self_mem_nhdsWithin, t.eventually_le_const one_pos] with ε p l
  convert add_mem (F.smul_mem (le_of_lt p) a) (F.smul_mem (sub_nonneg.2 l) h) using 1
  push_cast
  module

end Cone

structure Piece (F : Cone A) (d : ℕ) (V : Submodule ℝ A) (H pt : A) : Prop where
  mem : H ∈ V
  free : H ∈ F
  top : V ^ d ≤ ℝ ∙ pt
  above : ∀ v ∈ V, pt * v = 0
  ample : V ≤ span ℝ (V ∩ F.below H)
  pos : ∃ h > (0 : ℝ), H ^ d = h • pt

theorem add_pow_of_sq {R : Type*} [CommSemiring R] {y : R} (h : y ^ 2 = 0) (a : R) (j : ℕ) : (a + y) ^ (j + 1) = a ^ (j + 1) + (j + 1) • (a ^ j * y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    trans a ^ (j + 1 + 1) + (j + 1 + 1) • (a ^ (j + 1) * y) + (j + 1) • (a ^ j * y ^ 2)
    · ring
    · simp [h]

namespace Piece
variable {F : Cone A} (P : Piece F d V H pt)
include P

theorem exists_smul (m : x ∈ V ^ d) : ∃ r : ℝ, x = r • pt := (mem_span_singleton.1 (P.top m)).imp fun _ => Eq.symm

theorem pow_succ : V ^ (d + 1) = ⊥ := by
  rw [eq_bot_iff, _root_.pow_succ, mul_le]
  intro x m v n
  obtain ⟨r, rfl⟩ := P.exists_smul m
  simp [P.above v n]

theorem line_pow (s : y ^ 2 = 0) {h : ℝ} (e : H ^ d = h • pt) : (H + y) ^ (d + 1) = ((d + 1) * h) • (pt * y) := by
  rw [add_pow_of_sq s, _root_.pow_succ, e, smul_mul_assoc, smul_mul_assoc, P.above H P.mem]
  module

theorem line (f : y ∈ F) (s : y ^ 2 = 0) : Piece F (d + 1) (V ⊔ ℝ ∙ y) (H + y) (pt * y) where
  mem := add_mem_sup P.mem (mem_span_singleton_self y)
  free := add_mem P.free f
  top := by
    have e : (ℝ ∙ y) ^ 2 = 0 := by simp [span_pow, s]
    rw [← Submodule.add_eq_sup, add_pow_of_sq e, P.pow_succ, nsmul_eq_self d.succ_ne_zero, Submodule.add_eq_sup, bot_sup_eq, ← Set.singleton_mul_singleton,
      ← span_mul_span]
    exact mul_le_mul_left P.top _
  above v m := by
    obtain ⟨a, ma, b, n, rfl⟩ := mem_sup.1 m
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 n
    rw [Algebra.smul_def]
    linear_combination y * P.above a ma + pt * algebraMap ℝ A r * s
  ample := sup_le (P.ample.trans (span_mono fun v m => ⟨mem_sup_left m.1, Cone.below_mono (by simpa) m.2⟩))
    (span_mono (Set.singleton_subset_iff.2 ⟨mem_sup_right (mem_span_singleton_self y), Cone.mem_below f (by simpa using P.free)⟩))
  pos := let ⟨h, p, e⟩ := P.pos; ⟨(d + 1) * h, by positivity, P.line_pow s e⟩

end Piece

theorem monomial_induction (G : AddSubgroup A) (ℓ : A →ₗ[ℝ] ℝ) {k : ℕ} {K : A → Prop} (add : ∀ a b, K a → K b → K (a + b))
    (mono : ∀ z ∈ (G : Set A) ^ k, ∀ b : ℝ, 0 < b * ℓ z → K (b • z)) (m : x ∈ span ℝ ((G : Set A) ^ k)) (p : 0 < ℓ x) : K x := by
  obtain ⟨z, mz, nz⟩ : ∃ z ∈ (G : Set A) ^ k, ℓ z ≠ 0 := by
    by_contra! h
    exact p.ne' (span_le (p := LinearMap.ker ℓ).2 h m)
  have base {r : ℝ} (h : 0 < r) : K ((r / ℓ z) • z) := mono z mz _ (by simpa [nz])
  let U : Submodule ℝ A :=
    { carrier := {w | ∀ s r : ℝ, 0 < r → K (s • w + ((r - s * ℓ w) / ℓ z) • z)}
      zero_mem' s r h := by simpa using base h
      add_mem' a b s r h := by
        convert add _ _ (a s _ (half_pos h)) (b s _ (half_pos h)) using 1
        rw [map_add]
        module
      smul_mem' c w a s r h := by simpa [smul_smul, mul_assoc] using a (s * c) r h }
  have step {a b w : A} (g : ∀ c ∈ G, c * w ∈ (G : Set A) ^ k) (ma : a ∈ G) (mb : b ∈ G) (u : a * w ∈ U) (n : ℓ (a * w) ≠ 0) : b * w ∈ U := by
    intro s r h
    obtain rfl | ns := eq_or_ne s 0
    · simpa using base h
    obtain ⟨q, lo, hi⟩ := Rat.denseRange_cast.exists_mem_open (s := (fun q : ℝ => s * (ℓ (b * w) + q * ℓ (a * w))) ⁻¹' Set.Ioo 0 r)
      (isOpen_Ioo.preimage (by fun_prop)) ⟨(r / 2 / s - ℓ (b * w)) / ℓ (a * w), by simpa [n, mul_div_cancel₀ _ ns]⟩
    have e : (s / q.den) • ((q.den • b + q.num • a) * w) = s • (b * w + (q : ℝ) • (a * w)) := by
      simp only [add_mul, smul_mul_assoc, Rat.cast_def]
      match_scalars <;> field_simp
    have v := mono _ (g _ (add_mem (nsmul_mem mb q.den) (zsmul_mem ma q.num))) (s / q.den) (by
      rw [← smul_eq_mul, ← map_smul, e]; simpa only [map_smul, map_add, smul_eq_mul] using lo)
    convert add _ _ (e ▸ v) (u (-s * q) _ (sub_pos.2 hi)) using 1
    module
  have all (j : ℕ) : ∀ w, (∀ c ∈ (G : Set A) ^ j, c * w ∈ (G : Set A) ^ k) → ∀ a ∈ (G : Set A) ^ j, a * w ∈ U → ℓ (a * w) ≠ 0 →
      ∀ b ∈ (G : Set A) ^ j, b * w ∈ U := by
    induction j with
    | zero => simp +contextual
    | succ j ih =>
      rw [pow_succ]
      rintro w g _ ⟨a', ma', a, ma, rfl⟩ u n _ ⟨b', mb', b, mb, rfl⟩
      have e (c) : a' * c * w = c * (a' * w) := by ring
      simp only [e] at u n ⊢
      have good {c} (mc : c ∈ G) (nc : ℓ (c * (a' * w)) ≠ 0) : b' * (c * w) ∈ U :=
        ih (c * w) (fun d md => mul_assoc d c w ▸ g _ (Set.mul_mem_mul md mc)) a' ma'
          (mul_left_comm c a' w ▸ step (fun d md => e d ▸ g _ (Set.mul_mem_mul ma' md)) ma mc u n) (mul_left_comm c a' w ▸ nc) b' mb'
      by_cases nb : ℓ (b * (a' * w)) = 0
      · convert sub_mem (good (add_mem ma mb) (by simpa [add_mul, nb])) (good ma n) using 1
        ring
      · exact mul_assoc b' b w ▸ good mb nb
  have u : z ∈ U := fun s r h => by
    convert base h using 1
    match_scalars
    field_simp
    ring
  simpa using span_le (p := U).2 (fun b mb => by simpa using all k 1 (by simp) z mz (by simpa) (by simpa) b mb) m 1 _ p

end Grand.Sign
