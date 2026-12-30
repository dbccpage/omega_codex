import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open Topology
variable {p : ℕ} [Fact p.Prime] {M D T ι : Type} [Monoid M] [TopologicalSpace M] [Group D] [TopologicalSpace D] [TopologicalSpace T]

def Gen (N : Set D) : Prop := ∀ P : D → Prop, IsClosed {g | P g} → P 1 → (∀ g h, P g → P h → P (g * h)) → (∀ g ∈ N, P g) → ∀ g, P g

theorem Gen.mono {N N' : Set D} (h : Gen N) (l : N ⊆ insert 1 N') : Gen N' := fun P c o m k => h P c o m fun g a => (l a).elim (· ▸ o) (k g)

theorem Gen.of_subgroup [IsTopologicalGroup D] [CompactSpace D] {N : Set D} (h : ∀ H : Subgroup D, IsClosed (H : Set D) → N ⊆ H → ∀ g, g ∈ H) : Gen N :=
  fun P c o m k =>
  let K : Submonoid D := ⟨⟨{g | P g}, m _ _⟩, o⟩
  h ⟨K, fun {g} a => closure_minimal (Set.range_subset_iff.2 (K.pow_mem a)) c ((closure_range_zpow_eq_pow g).le (subset_closure ⟨-1, zpow_neg_one g⟩))⟩ c k

theorem isClosed_dvd (c : ℤ_[p]) {u : T → ℤ_[p]} (h : Continuous u) : IsClosed {g | c ∣ u g} := by
  convert (isCompact_range (continuous_const_mul c)).isClosed.preimage h using 1
  exact Set.ext fun _ => exists_congr fun _ => eq_comm

theorem exists_div {c : ℤ_[p]} (n : c ≠ 0) {u : T → ℤ_[p]} (h : Continuous u) (d : ∀ g, c ∣ u g) : ∃ s : T → ℤ_[p], Continuous s ∧ ∀ g, u g = c * s g := by
  choose s e using d
  exact ⟨s, ((continuous_const_mul c).isClosedEmbedding (mul_right_injective₀ n)).continuous_iff.2 (h.congr e), e⟩

variable (p M) in
class ZPow : Prop where
  ex : ∀ g : M, ∃ f : ℤ_[p] → M, Continuous f ∧ ∀ n : ℕ, f n = g ^ n

theorem natExt [T2Space T] {f g : ℤ_[p] → T} (h : ∀ n : ℕ, f n = g n) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ x, f x = g x :=
  fun x => PadicInt.denseRange_natCast.induction_on x (isClosed_eq a b) h

variable [ZPow p M]
def pw (g : M) : ℤ_[p] → M := (ZPow.ex g).choose
@[fun_prop] theorem continuous_padicPow₃ (g : M) : Continuous fun x : ℤ_[p] => pw g x := (ZPow.ex g).choose_spec.1
@[simp] theorem padicPow_natCast₅ (g : M) (n : ℕ) : pw g (n : ℤ_[p]) = g ^ n := (ZPow.ex g).choose_spec.2 n
@[simp] theorem padicPow_zero₃ (g : M) : pw g (0 : ℤ_[p]) = 1 := by rw [← Nat.cast_zero, padicPow_natCast₅, pow_zero]
@[simp] theorem padicPow_one₄ (g : M) : pw g (1 : ℤ_[p]) = g := by rw [← Nat.cast_one, padicPow_natCast₅, pow_one]

variable [T2Space M] [ContinuousMul M]
@[simp] theorem one_padicPow₂ : ∀ x : ℤ_[p], pw (1 : M) x = 1 := natExt (by simp)
theorem padicPow_add₄ (g : M) (x : ℤ_[p]) : ∀ y, pw g (x + y) = pw g x * pw g y := natExt fun n => by
  revert x; exact natExt fun m => by simp only [← Nat.cast_add, padicPow_natCast₅, pow_add]
theorem commute_padicPow {g h : M} (c : Commute g h) : ∀ x : ℤ_[p], Commute g (pw h x) :=
  show ∀ x : ℤ_[p], g * pw h x = pw h x * g from natExt fun n => by rw [padicPow_natCast₅]; exact c.pow_right n

theorem exists_multi [Fintype ι] [DecidableEq ι] (γ : ι → M) (c : ∀ i j, Commute (γ i) (γ j)) :
    ∃ e : AddChar (ι → ℤ_[p]) M, Continuous e ∧ ∀ i, e (Pi.single i 1) = γ i := by
  refine ⟨⟨fun x => (Finset.univ.toList.map fun i => pw (γ i) (x i)).prod, by simp, fun x y => ?_⟩,
    continuous_list_prod (f := fun i (x : ι → ℤ_[p]) => pw (γ i) (x i)) _ fun i _ => by fun_prop, fun i => ?_⟩
  · induction (Finset.univ : Finset ι).toList with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      rw [Pi.add_apply, padicPow_add₄]
      exact (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun j _ => commute_padicPow (commute_padicPow (c j i) _).symm _)).mul_mul_mul_comm ..
  · rw [AddChar.coe_mk, List.prod_map_eq_pow_single i _ fun j n _ => by simp [n], List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
    simp

structure Coords (Δ : ℕ) (φ : D) (e a u : D → ℤ_[p]) : Prop where
  ce : Continuous e
  ca : Continuous a
  cu : Continuous u
  e1 : e 1 = 0
  me : ∀ g h, e (g * h) = e g + e h + Δ * e g * e h
  ma : ∀ g h, a (g * h) = a g + (1 + Δ * e g) * a h
  mu : ∀ g h, u (g * h) = u g + u h
  uφ : u φ = 1
  gen : Gen (insert φ {g | e g = 0 ∧ u g = 0})

theorem Coords.exists_hom {Δ : ℕ} {φ : D} {e a u s : D → ℤ_[p]} (C : Coords Δ φ e a u) (cs : Continuous s) {Φ X Z K : M} (cen : ∀ g, Commute g K)
    (pow : X ^ Δ = Z * K) {N m : ℕ} (ord : Z ^ N = 1) (dvd : (N : ℤ_[p]) ∣ e φ - m) (rel : Φ * X = X * Z ^ m * Φ) :
    ∃ c : D → M, Continuous c ∧ (∀ g h, c (g * h) * pw K (s g + s h - s (g * h) - e g * a h) = c g * c h) ∧ c φ = Φ ∧
      ∀ g, u g = 0 → c g = pw X (a g) * pw K (s g) := by
  obtain ⟨ce, ca, cu, e1, me, ma, mu, uφ, gen⟩ := C
  let W (x y : ℤ_[p]) := pw X x * pw K y
  have mul (x y x' y') : W x y * W x' y' = W (x + x') (y + y') := by simp only [W, padicPow_add₄]; exact (commute_padicPow (cen _) _).symm.mul_mul_mul_comm ..
  have W0 : W 0 0 = 1 := by simp [W]
  have WK (y) : pw K y = W 0 y := by simp [W]
  have np (x y) (n : ℕ) : W x y ^ n = W (x * n) (y * n) := by induction n with
    | zero => simp [W0]
    | succ n ih => simp [pow_succ, ih, mul, mul_add]
  have WZ : Z = W Δ (-1) := by simp only [W, padicPow_natCast₅, pow, mul_assoc]; nth_rw 1 [← padicPow_one₄ (p := p) K, ← padicPow_add₄]; simp
  have van : ∀ x : ℤ_[p], pw X (Δ * N * x : ℤ_[p]) * pw K (-1 * N * x : ℤ_[p]) = 1 := natExt fun n => show W _ _ = 1 by rw [← np, ← np, ← WZ, ord, one_pow]
  have r₁ : X * Z ^ m = W (1 + Δ * e φ) (-e φ) := by
    obtain ⟨x, hx⟩ := dvd
    rw [sub_eq_iff_eq_add.1 hx]
    trans W 1 0 * Z ^ m * W (Δ * N * x) (-1 * N * x)
    · simp only [W, van, padicPow_one₄, padicPow_zero₃, mul_one]
    · rw [WZ, np, mul, mul]; congr 1 <;> ring
  rw [r₁] at rel
  have r₂ : ∀ x : ℤ_[p], Φ * pw X x = pw X ((1 + Δ * e φ) * x : ℤ_[p]) * pw K (-e φ * x) * Φ := natExt fun n =>
    show _ = W _ _ * _ by rw [← np, padicPow_natCast₅]; exact SemiconjBy.pow_right rel n
  let Ψ := W (-a φ) (-s φ) * Φ
  have r₃ : ∀ g x y, SemiconjBy (pw Ψ (u g)) (W x y) (W ((1 + Δ * e g) * x) (-e g * x + y)) := by
    refine gen _ ?_ (by simp [e1, show u 1 = 0 by simpa using mu 1 1]) (fun g h k l x y => ?_) (Set.forall_mem_insert.2 ⟨fun x y => ?_, fun g k => by simp [k.1, k.2]⟩)
    · simp only [Set.setOf_forall, SemiconjBy, W]
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
    · rw [mu, padicPow_add₄, me]; exact ((k _ _).mul_left (l x y)).eq.trans (congrArg₂ (W · · * _) (by ring) (by ring))
    · rw [uφ, padicPow_one₄]
      refine SemiconjBy.mul_left (y := W ((1 + Δ * e φ) * x) (-e φ * x + y)) (by rw [SemiconjBy, mul, mul]; congr 1 <;> ring) ?_
      simp only [W, padicPow_add₄ K, ← mul_assoc]
      exact SemiconjBy.mul_right (r₂ x) (commute_padicPow (cen Φ) y)
  refine ⟨fun g => W (a g) (s g) * pw Ψ (u g), by simp only [W]; fun_prop, fun g h => ?_, by simp [uφ, Ψ, ← mul_assoc, mul, W0], fun g k => by simp [k, W]⟩
  rw [(commute_padicPow (cen _) _).eq, WK]
  beta_reduce
  rw [mul_assoc (W _ _), ← mul_assoc (pw Ψ _), (r₃ ..).eq, mu, padicPow_add₄]
  simp only [← mul_assoc, mul, ma]
  congr 3 <;> ring

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
