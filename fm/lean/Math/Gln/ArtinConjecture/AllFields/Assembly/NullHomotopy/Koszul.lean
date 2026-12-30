import Mathlib
noncomputable section
namespace ArtinAllFields.Top.HomotopyCayleyHamilton

theorem exists_antideriv {M : Type} [AddCommGroup M] (f : ℤ → M) : ∃ g : ℤ → M, ∀ n, g (n + 1) = g n + f n := by
  refine ⟨fun n => ∑ i ∈ Finset.Ico 0 n, f i - ∑ i ∈ Finset.Ico n 0, f i, fun n => ?_⟩
  rcases le_or_gt 0 n with h | h
  · have : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by ext; simp; omega
    simp [this, h, show 0 ≤ n + 1 by omega, -Finset.Ico_insert_right, add_comm]
  · have : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by ext; simp; omega
    simp [this, h.le, show n + 1 ≤ 0 by omega]

variable {Λ J : Type} [CommRing Λ] [DecidableEq J]
local notation "𝔹" => AddMonoidAlgebra Λ (J → ℤ)

variable (Λ) in
def mon (v : J → ℤ) : 𝔹 := AddMonoidAlgebra.single v 1

omit [DecidableEq J] in
theorem mon_add (v w : J → ℤ) : mon Λ (v + w) = mon Λ v * mon Λ w := by simp [mon, AddMonoidAlgebra.single_mul_single]
omit [DecidableEq J] in
@[simp] theorem mon_zero : mon Λ (0 : J → ℤ) = 1 := rfl

variable {P M : Type} [AddCommGroup P] [Module Λ P] [Module (AddMonoidAlgebra Λ (J → ℤ)) P] [IsScalarTower Λ (AddMonoidAlgebra Λ (J → ℤ)) P]
  [AddCommGroup M] [Module Λ M] [Module (AddMonoidAlgebra Λ (J → ℤ)) M] [IsScalarTower Λ (AddMonoidAlgebra Λ (J → ℤ)) M]

def br (j : J) (h : P →ₗ[Λ] M) : P →ₗ[Λ] M := h ∘ₗ (mon Λ (Pi.single j 1) • LinearMap.id) - mon Λ (Pi.single j 1) • h

theorem monomialCommutator_apply (j : J) (h : P →ₗ[Λ] M) (x : P) : br j h x = h (mon Λ (Pi.single j 1) • x) - mon Λ (Pi.single j 1) • h x := rfl

def Lin (S : Finset J) (h : P →ₗ[Λ] M) : Prop := ∀ j ∈ S, ∀ x, h (mon Λ (Pi.single j 1) • x) = mon Λ (Pi.single j 1) • h x

theorem exists_monomialCommutator_eq_self {S : Finset J} {j : J} (hj : j ∉ S) (h : 𝔹 →ₗ[Λ] M) (hh : Lin S h) : ∃ l, Lin S l ∧ br j l = h := by
  choose σ hσ using exists_antideriv (M := M)
  let F (v : J → ℤ) : M := mon Λ (-(Pi.single j 1 + v)) • h (mon Λ v)
  let G (v : J → ℤ) : M := σ (fun n => F (Function.update v j n)) (v j)
  let b := AddMonoidAlgebra.basis (J → ℤ) Λ
  have hb (v) : b v = mon Λ v := by simp [b, mon]
  let l := b.constr Λ fun v => mon Λ v • G v
  have hl (v) : l (mon Λ v) = mon Λ v • G v := by conv_lhs => rw [← hb, b.constr_basis]
  have key (i v) : br i l (b v) = mon Λ (Pi.single i 1 + v) • (G (Pi.single i 1 + v) - G v) := by
    rw [monomialCommutator_apply, hb, smul_eq_mul, ← mon_add, hl, hl, smul_smul, ← mon_add, smul_sub]
  refine ⟨l, fun i hi x => sub_eq_zero.1 (LinearMap.congr_fun (?_ : br i l = 0) x), b.ext fun v => ?_⟩
  · have ne : j ≠ i := fun e => hj (e ▸ hi)
    have hF (v) : F (Pi.single i 1 + v) = F v := by
      simp only [F]
      rw [mon_add, ← smul_eq_mul, hh i hi, smul_smul, ← mon_add]
      congr 2; abel
    refine b.ext fun v => ?_
    have (n : ℤ) : Function.update (Pi.single i 1 + v) j n = Pi.single i 1 + Function.update v j n := by
      ext x; by_cases e : x = j <;> simp [e, ne]
    rw [key]
    simp only [G, this, hF]
    simp [ne]
  · have (n : ℤ) : Function.update (Pi.single j 1 + v) j n = Function.update v j n := by
      ext x; by_cases e : x = j <;> simp [e]
    rw [key]
    simp only [G, this, Pi.add_apply, Pi.single_eq_same, add_comm (1 : ℤ), hσ, add_sub_cancel_left, Function.update_eq_self]
    simp only [F, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul, hb]

theorem exists_monomialCommutator_eq_of_projective [Module.Projective 𝔹 P] {S : Finset J} {j : J} (hj : j ∉ S) (h : P →ₗ[Λ] M) (hh : Lin S h) :
    ∃ l, Lin S l ∧ br j l = h := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective 𝔹 P›
  choose l hl e using fun p : P => exists_monomialCommutator_eq_self hj (h ∘ₗ (LinearMap.toSpanSingleton 𝔹 P p).restrictScalars Λ)
    fun i hi x => by simp [mul_smul, hh i hi]
  let L : (P →₀ 𝔹) →ₗ[Λ] M := Finsupp.lsum Λ l
  have key (i : J) (p c) : br i L (Finsupp.single p c) = br i (l p) c := by
    simp only [monomialCommutator_apply, Finsupp.smul_single, L, Finsupp.lsum_single]
  refine ⟨L ∘ₗ s.restrictScalars Λ, fun i hi x => ?_, ?_⟩
  · have : br i L = 0 := Finsupp.lhom_ext fun p c => (key i p c).trans (sub_eq_zero.2 (hl p i hi c))
    simpa [monomialCommutator_apply, sub_eq_zero] using congr($this (s x))
  · have : br j L = h ∘ₗ (Finsupp.linearCombination 𝔹 id).restrictScalars Λ := Finsupp.lhom_ext fun p c => by simp [key, e]
    ext x
    simpa [monomialCommutator_apply, hs x] using congr($this (s x))

theorem Lin.map_smul [Fintype J] {h : P →ₗ[Λ] M} (hh : Lin (Finset.univ : Finset J) h) (c : 𝔹) (x : P) : h (c • x) = c • h x := by
  let H : AddSubgroup (J → ℤ) :=
    { carrier := {v | ∀ x, h (mon Λ v • x) = mon Λ v • h x}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw x => by rw [mon_add, mul_smul, hv, hw, mul_smul]
      neg_mem' := fun {v} hv x => by
        simpa [smul_smul, ← mon_add] using congr(mon Λ (-v) • $(hv (mon Λ (-v) • x))).symm }
  have hH (v) : v ∈ H := by
    have : v = ∑ j, v j • (Pi.single j 1 : J → ℤ) := by ext; simp [Pi.single_apply]
    rw [this]
    exact H.sum_mem fun j hj => H.zsmul_mem (hh j hj) _
  induction c using AddMonoidAlgebra.induction_on
  next v => exact hH v x
  next a b ha hb => simp [add_smul, ha, hb]
  next r a ha => simp [ha]

theorem koszul [Fintype J] {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module Λ (C n)] [∀ n, Module 𝔹 (C n)]
    [∀ n, IsScalarTower Λ 𝔹 (C n)] [∀ n, Module.Projective 𝔹 (C n)] (d : ∀ i j, C i →ₗ[𝔹] C j) (φ : ∀ i, Module.End 𝔹 (C i))
    (hd : ∀ i j l x, d j l (d i j x) = 0) (hφ : ∀ i j x, φ j (d i j x) = d i j (φ i x)) (k : ℕ)
    (h : ∀ n, k ≤ n → n ≤ k + Fintype.card J → ∃ (h : C (n - 1) →ₗ[Λ] C n) (h' : C n → C (n + 1)),
      ∀ x, φ n x = h (d n (n - 1) x) + d (n + 1) n (h' x)) (S : Finset J) :
    ∀ n, k + S.card ≤ n → n ≤ k + Fintype.card J → ∀ c : C n →ₗ[Λ] M, Lin S c → (∀ x, c (d (n + 1) n x) = 0) →
      ∀ m, m = n - 1 → ∃ l : C m →ₗ[Λ] M, Lin S l ∧ ∀ x, l (d n m x) = c ((φ n ^ 2 ^ S.card) x) := by
  induction S using Finset.induction with
  | empty =>
    rintro n h1 h2 c - hc m rfl
    obtain ⟨l, l', e⟩ := h n h1 h2
    exact ⟨c ∘ₗ l, by simp [Lin], by simp [e, hc]⟩
  | insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    intro n h1 h2 c lin hc m hm
    obtain rfl : n = m + 1 := by omega
    obtain ⟨l, hl, e⟩ := ih (m + 1) (by omega) h2 c (fun i hi => lin i (by simp [hi])) hc m rfl
    obtain ⟨l₂, hl₂, e₂⟩ := ih m (by omega) (by omega) (br j l)
      (fun i hi x => by
        rw [monomialCommutator_apply, monomialCommutator_apply, smul_comm, hl i hi, hl i hi, smul_sub, smul_comm (mon Λ (Pi.single j 1))])
      (fun x => by rw [monomialCommutator_apply, ← (d _ _).map_smul, e, e, LinearMap.map_smul, lin j (by simp), sub_self]) _ rfl
    obtain ⟨l₃, hl₃, rfl⟩ := exists_monomialCommutator_eq_of_projective hj l₂ hl₂
    refine ⟨l ∘ₗ (φ m ^ 2 ^ S.card).restrictScalars Λ - l₃ ∘ₗ (d m (m - 1)).restrictScalars Λ, fun i hi x => ?_, fun x => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simpa [smul_sub] using sub_eq_sub_iff_sub_eq_sub.1 (e₂ x).symm
      · simp [hl i hi, hl₃ i hi, smul_sub]
    · have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
        (LinearMap.ext (hφ (m + 1) m) : φ m ∘ₗ d (m + 1) m = d (m + 1) m ∘ₗ φ (m + 1)) (2 ^ S.card)) x
      simp only [LinearMap.comp_apply] at this
      simp [hd, this, e, pow_succ, pow_mul]
end ArtinAllFields.Top.HomotopyCayleyHamilton
