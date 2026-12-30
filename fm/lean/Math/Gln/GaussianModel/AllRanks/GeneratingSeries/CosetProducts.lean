import Gln.GaussianModel.AllRanks.TestFunctions.Defs
import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.AtomicDistributions

noncomputable section

namespace Grand.Series

open 𝔸 Converse Finset
open scoped SchwartzMap

variable {ι E : Type} {N L : ℕ} {h h' : (ι → 𝔸f) → ℂ} {y y' : ι → 𝔸f} {m m' : ι → ℤ}

structure Level (h : (ι → 𝔸f) → ℂ) (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  support : ∀ {y}, h y ≠ 0 → y ∈ lattice ι (N : ℚ)⁻¹
  periodic : ∀ {y y'}, y - y' ∈ lattice ι N → h y = h y'

def frac (N : ℕ) (m : ι → ℤ) : ι → ℚ := fun i => (N : ℚ)⁻¹ * m i

theorem frac_injective (n : N ≠ 0) : Function.Injective (frac (ι := ι) N) := fun _ _ e => funext fun i => by simpa [frac, n] using congrFun e i

theorem real_frac (N : ℕ) (m : ι → ℤ) : real (rat (frac N m)) = WithLp.toLp 2 ((N : ℝ)⁻¹ • zr m) := by
  ext i
  exact (eq_ratCast (algebraMap ℚ ℝ) _).trans (by simp [frac])

theorem ratToFinite_mem_iff_frac {t : ι → ℚ} : ratToFinite t ∈ lattice ι (N : ℚ)⁻¹ ↔ ∃ m, frac N m = t := by
  simp only [mem_lattice, ratToFinite_apply, algebraMap_mem_multiples, Classical.skolem, funext_iff, frac]

theorem frac_mem (N : ℕ) (m : ι → ℤ) : ratToFinite (frac N m) ∈ lattice ι (N : ℚ)⁻¹ := ratToFinite_mem_iff_frac.2 ⟨m, rfl⟩

theorem inv_mul_sq (N : ℕ) : (N : ℚ)⁻¹ * (N ^ 2 : ℕ) = N := by simp [sq, ← mul_assoc]

theorem frac_sub_mem (n : N ≠ 0) : ratToFinite (frac N m) - ratToFinite (frac N m') ∈ lattice ι N ↔ ∀ i, ((N ^ 2 : ℕ) : ℤ) ∣ m i - m' i :=
  mem_lattice.trans (forall_congr' fun i => by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← int_sub_mem_iff (q := (N : ℚ)⁻¹) (by simpa), inv_mul_sq]; rfl)

theorem lattice_le_inv (N : ℕ) : lattice ι N ≤ lattice ι (N : ℚ)⁻¹ := fun _ l =>
  mem_lattice.2 fun i => multiples_le (N ^ 2 : ℕ) (by exact_mod_cast inv_mul_sq N) (mem_lattice.1 l i)

theorem exists_frac (n : N ≠ 0) (l : y ∈ lattice ι (N : ℚ)⁻¹) : ∃ m, y - ratToFinite (frac N m) ∈ lattice ι N := by
  choose m c using fun i => exists_int_sub_mem (mem_lattice.1 l i) (pow_ne_zero 2 n)
  exact ⟨m, mem_lattice.2 fun i => by simpa only [inv_mul_sq] using! c i⟩

namespace Level

theorem mono (l : Level h N) (d : N ∣ L) (n : L ≠ 0) : Level h L :=
  ⟨n, fun z => mem_lattice.2 fun i => multiples_inv_le d n (mem_lattice.1 (l.support z) i),
    fun c => l.periodic (mem_lattice.2 fun i => multiples_le_of_dvd d (mem_lattice.1 c i))⟩

theorem const_mul (l : Level h N) (c : ℂ) : Level (fun y => c * h y) N :=
  ⟨l.ne_zero, fun z => l.support (right_ne_zero_of_mul z), fun e => congrArg _ (l.periodic e)⟩

theorem sum {α : Type*} (n : N ≠ 0) (s : Finset α) {h : α → (ι → 𝔸f) → ℂ} (l : ∀ a, Level (h a) N) : Level (fun y => ∑ a ∈ s, h a y) N :=
  ⟨n, fun z => (exists_ne_zero_of_sum_ne_zero z).elim fun a z => (l a).support z.2, fun e => sum_congr rfl fun a _ => (l a).periodic e⟩

theorem ext (l : Level h N) (l' : Level h' N) (e : ∀ m, h (ratToFinite (frac N m)) = h' (ratToFinite (frac N m))) (y) : h y = h' y := by
  by_cases c : y ∈ lattice ι (N : ℚ)⁻¹
  · obtain ⟨m, c⟩ := exists_frac l.ne_zero c
    rw [l.periodic c, l'.periodic c, e]
  · rw [not_not.1 (mt l.support c), not_not.1 (mt l'.support c)]

theorem frac_eq (l : Level h N) (d : ∀ i, ((N ^ 2 : ℕ) : ℤ) ∣ m i - m' i) : h (ratToFinite (frac N m)) = h (ratToFinite (frac N m')) :=
  l.periodic ((frac_sub_mem l.ne_zero).2 d)

end Level

open Classical in
def coset (N : ℕ) (m : ι → ℤ) (y : ι → 𝔸f) : ℂ := if y - ratToFinite (frac N m) ∈ lattice ι N then 1 else 0

theorem level_coset (n : N ≠ 0) (m : ι → ℤ) : Level (coset N m) N := by
  classical
  exact ⟨n, fun z => by simpa using add_mem (lattice_le_inv N (ite_ne_right_iff.1 z).1) (frac_mem N m),
    fun {y y'} e => if_congr (by rw [← sub_add_sub_cancel y y', add_mem_cancel_left e]) rfl rfl⟩

open Classical in
theorem coset_frac (n : N ≠ 0) (m m' : ι → ℤ) : coset N m (ratToFinite (frac N m')) = if ∀ i, ((N ^ 2 : ℕ) : ℤ) ∣ m' i - m i then 1 else 0 :=
  if_congr (frac_sub_mem n) rfl rfl

theorem coset_congr (n : N ≠ 0) (d : ∀ i, ((N ^ 2 : ℕ) : ℤ) ∣ m i - m' i) : coset N m = coset N m' := by
  classical
  exact funext fun y => if_congr (by rw [← sub_add_sub_cancel y (ratToFinite (frac N m)) (ratToFinite (frac N m')), add_mem_cancel_right ((frac_sub_mem n).2 d)]) rfl rfl

theorem exists_residues (n : L ≠ 0) (m : ι → ℤ) : ∃ a : ι → Fin L, ∀ c : ι → Fin L, (∀ i, (L : ℤ) ∣ m i - c i) ↔ a = c := by
  have p (i) := Int.emod_nonneg (m i) (b := L) (by omega)
  refine ⟨fun i => ⟨(m i % L).toNat, by have := Int.emod_lt_of_pos (m i) (b := L) (by omega); omega⟩, fun c => (forall_congr' fun i => ?_).trans funext_iff.symm⟩
  rw [← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega), Fin.ext_iff]
  have := p i; dsimp only; omega

variable [Fintype ι]

open Classical in
def char (N : ℕ) (m : ι → ℤ) (y : ι → 𝔸f) : ℂ :=
  if y ∈ lattice ι (N : ℚ)⁻¹ then (N ^ Fintype.card ι : ℂ)⁻¹ * psi (0, ratToFinite (frac N m) ⬝ᵥ y) else 0

theorem psi_dot_congr (n : N ≠ 0) {η : ι → 𝔸f} (l : η ∈ lattice ι (N : ℚ)⁻¹) (e : y - y' ∈ lattice ι N) : psi (0, η ⬝ᵥ y) = psi (0, η ⬝ᵥ y') := by
  have : psi (0, η ⬝ᵥ (y - y')) = 1 := psi_finite_eq_one.2 (sum_mem fun i _ => by
    simpa [n] using mul_mem_multiples (mem_lattice.1 l i) (mem_lattice.1 e i))
  rw [← one_mul (psi (0, η ⬝ᵥ y')), ← this, ← AddChar.map_add_eq_mul]; simp

theorem level_char (n : N ≠ 0) (m : ι → ℤ) : Level (char N m) N := by
  classical
  exact ⟨n, fun z => (ite_ne_right_iff.1 z).1, fun {y y'} e =>
    if_congr (by rw [← sub_add_cancel y y', add_mem_cancel_left (lattice_le_inv N e)]) (by rw [psi_dot_congr n (frac_mem N m) e]) rfl⟩

theorem char_congr (n : N ≠ 0) (d : ∀ i, ((N ^ 2 : ℕ) : ℤ) ∣ m i - m' i) : char N m = char N m' := by
  classical
  exact funext fun y => ite_congr rfl (fun l => by rw [dotProduct_comm, psi_dot_congr n l ((frac_sub_mem n).2 d), dotProduct_comm]) fun _ => rfl

theorem psi_ratToFinite (t t' : ι → ℚ) : (psi (0, ratToFinite t ⬝ᵥ ratToFinite t') : ℂ) = ee (-(t ⬝ᵥ t' : ℚ)) := by
  rw [psi_eq (q := t ⬝ᵥ t') (by simp [dotProduct]), zero_sub, ee]

theorem char_frac (N : ℕ) (m m' : ι → ℤ) :
    char N m (ratToFinite (frac N m')) = (N ^ Fintype.card ι : ℂ)⁻¹ * ee (-((N : ℝ)⁻¹ • zr m ⬝ᵥ (N : ℝ)⁻¹ • zr m')) := by
  rw [char, ite_eq_left (frac_mem N m'), psi_ratToFinite]
  congr 3; simp [dotProduct, frac]

theorem Level.eq_sum [DecidableEq ι] (l : Level h N) (y) : h y = ∑ a : ι → Fin (N ^ 2), h (ratToFinite (frac N fun i => a i)) * coset N (fun i => a i) y := by
  have n := l.ne_zero
  refine l.ext (.sum n _ fun a => (level_coset n _).const_mul _) (fun m => ?_) y
  obtain ⟨a, u⟩ := exists_residues (pow_ne_zero 2 n) m
  simp only [coset_frac n, u]
  simpa using l.frac_eq ((u a).2 rfl)

theorem coset_split [DecidableEq ι] (n : N ≠ 0) (l : L ≠ 0) (m : ι → ℤ) (y) :
    coset N m y = ∑ c : ι → Fin L, coset (N * L) (fun i => L * (m i + N ^ 2 * c i)) y := by
  have p := mul_ne_zero n l
  refine ((level_coset n m).mono (dvd_mul_right N L) p).ext (.sum p _ fun _ => level_coset p _) (fun x => ?_) y
  have key : ratToFinite (frac (N * L) x) - ratToFinite (frac N m) ∈ lattice ι N ↔ ∃ k : ι → ℤ, ∀ i, x i = L * (m i + N ^ 2 * k i) := by
    simp only [← map_sub, mem_lattice, ratToFinite_apply, algebraMap_mem_multiples, Classical.skolem, frac, Pi.sub_apply]
    refine exists_congr fun k => forall_congr' fun i => ?_
    rw [eq_sub_iff_add_eq, eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast p), eq_comm, ← Int.cast_inj (α := ℚ)]
    exact Eq.congr_right (by push_cast; field_simp; ring)
  simp only [coset_frac p]
  by_cases c : ratToFinite (frac (N * L) x) - ratToFinite (frac N m) ∈ lattice ι N
  · obtain ⟨k, e⟩ := key.1 c
    obtain ⟨a, u⟩ := exists_residues l k
    have (j : ℤ) (i) : (((N * L) ^ 2 : ℕ) : ℤ) ∣ x i - L * (m i + N ^ 2 * j) ↔ (L : ℤ) ∣ k i - j := by
      rw [← mul_dvd_mul_iff_left (a := (L * N ^ 2 : ℤ)) (b := L) (by positivity), e]; push_cast; ring_nf
    simp only [this, u]
    simp [coset, c]
  · rw [coset, ite_eq_right c, sum_eq_zero]
    refine fun a _ => ite_eq_right fun d => c (key.2 ?_)
    choose k e using d
    exact ⟨fun i => a i + L * k i, fun i => by have := e i; push_cast at this; linarith⟩

variable [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : 𝓢(Euc ι, E))

theorem Level.hasLevel (l : Level h N) : Test.HasLevel (fun x => h (finite x) • Φ (real x)) N :=
  ⟨l.ne_zero, fun z => l.support (left_ne_zero_of_smul z), fun a b => by rw [a, l.periodic b]⟩

open Classical in
def tens (h : (ι → 𝔸f) → ℂ) : Test ι E :=
  if l : ∃ N, Level h N then ⟨fun x => h (finite x) • Φ (real x), l.imp fun _ l => l.hasLevel Φ, fun y => ⟨h y • Φ, fun _ => rfl⟩⟩ else 0

theorem Level.coe_tens (l : Level h N) : ⇑(tens Φ h) = fun x => h (finite x) • Φ (real x) := by rw [tens, dif_pos ⟨N, l⟩]; rfl

theorem Level.dvd (l : Level h N) : (tens Φ h).level ∣ N := (Test.hasLevel_iff.1 (l.coe_tens Φ ▸ l.hasLevel Φ)).2

theorem Level.tens_eq [DecidableEq ι] (l : Level h N) :
    tens Φ h = ∑ a : ι → Fin (N ^ 2), h (ratToFinite (frac N fun i => a i)) • tens Φ (coset N fun i => a i) := by
  ext x
  simp only [l.coe_tens, Test.sum_apply, Test.smul_apply, (level_coset l.ne_zero _).coe_tens, smul_smul, ← sum_smul, ← l.eq_sum]

theorem tens_split [DecidableEq ι] (n : N ≠ 0) (l : L ≠ 0) (m : ι → ℤ) :
    tens Φ (coset N m) = ∑ c : ι → Fin L, tens Φ (coset (N * L) fun i => L * (m i + N ^ 2 * c i)) := by
  ext x
  simp only [(level_coset n _).coe_tens, Test.sum_apply, (level_coset (mul_ne_zero n l) _).coe_tens, ← sum_smul, ← coset_split n l]

end Grand.Series
