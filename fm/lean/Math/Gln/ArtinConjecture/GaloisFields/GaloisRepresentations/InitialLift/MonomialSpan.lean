import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.LiftOfSeedRepresentation

section mon
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local instance instFintypeZMod_artinConjecture : Fintype (ZMod p) := ZMod.fintype p

def Mon (M : Matrix (ZMod p) (ZMod p) K) (w t : ZMod p) : Prop := ∀ a a', a' ≠ w * a + t → M a' a = 0

theorem Mon.mul {M N : Matrix (ZMod p) (ZMod p) K} {w t w' t' : ZMod p} (hM : Mon M w t) (hN : Mon N w' t') :
    Mon (M * N) (w * w') (w * t' + t) := by
  intro a a' h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = w' * a + t'
  · rw [hM b a' (fun e => h (by rw [e, hb]; ring)), zero_mul]
  · rw [hN a b hb, mul_zero]

theorem Mon.ne_zero {M N : Matrix (ZMod p) (ZMod p) K} {w t : ZMod p} (hM : Mon M w t) (hNM : N * M = 1)
    (a : ZMod p) : M (w * a + t) a ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun hNM a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [Finset.sum_eq_zero fun b _ => ?_] at h1
  · exact zero_ne_one h1
  · by_cases hb : b = w * a + t
    · rw [hb, h, mul_zero]
    · rw [hM a b hb, mul_zero]

theorem Mon.uniq {M N : Matrix (ZMod p) (ZMod p) K} {w t w' t' : ZMod p} (hM : Mon M w t) (hM' : Mon M w' t')
    (hNM : N * M = 1) (a : ZMod p) : w * a + t = w' * a + t' := by
  by_contra h
  exact hM.ne_zero hNM a (hM' a _ h)

theorem conj_shift {M N : Matrix (ZMod p) (ZMod p) K} {c : ZMod p} (hM : Mon M 1 c) (hMN : M * N = 1) (hNM : N * M = 1)
    (Y : Matrix (ZMod p) (ZMod p) K) (i j : ZMod p) :
    (M * Y * N) i j = M i (i - c) * (M j (j - c))⁻¹ * Y (i - c) (j - c) := by
  have hne : ∀ j, M j (j - c) ≠ 0 := fun j => by simpa using hM.ne_zero hNM (j - c)
  set Z : Matrix (ZMod p) (ZMod p) K := Matrix.of fun i j => M i (i - c) * (M j (j - c))⁻¹ * Y (i - c) (j - c) with hZ
  have h : Z * M = M * Y := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (j + c), Finset.sum_eq_single (i - c)]
    · have h1 := hne (j + c)
      rw [add_sub_cancel_right] at h1
      simp only [hZ, Matrix.of_apply, add_sub_cancel_right]
      field_simp
    · intro b _ hb
      rw [hM b i (fun e => hb (by rw [e]; ring)), zero_mul]
    · simp
    · intro b _ hb
      rw [hM j b (fun e => hb (by rw [e]; ring)), mul_zero]
    · simp
  rw [← h, mul_assoc, hMN, mul_one]
  rfl

theorem full [CharZero K] (hp : p ≠ 2) (S : Submodule K (Matrix (ZMod p) (ZMod p) K)) (m : ZMod p → K)
    (hm : ∀ a, a ≠ 0 → m a ≠ 0) (hm0 : m 0 = 1)
    (hP : (1 - Matrix.of (fun a' a => if a' = -a then m a else 0) : Matrix (ZMod p) (ZMod p) K) ∈ S)
    (T : Set (ZMod p → K)) (hT : ∀ u ∈ T, (∀ a, u a ≠ 0) ∧
      ∀ Y ∈ S, (Matrix.of fun i j => u i * (u j)⁻¹ * Y i j) ∈ S)
    (sep1 : ∀ a, a ≠ 0 → ∃ u ∈ T, u a ≠ u (-a))
    (sep2 : ∀ a, a ≠ 0 → ∀ a', a' ≠ 0 → a ≠ a' → ∃ u ∈ T, u a * u (-a') ≠ u a' * u (-a))
    (trans : ∀ c, ∃ u : ZMod p → K, (∀ a, u a ≠ 0) ∧
      ∀ Y ∈ S, (Matrix.of fun i j => u i * (u j)⁻¹ * Y (i - c) (j - c)) ∈ S) : S = ⊤ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
  have nn : ∀ a : ZMod p, a ≠ 0 → a ≠ -a := fun a ha h =>
    (mul_ne_zero h2 ha) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 h)
  set P : Matrix (ZMod p) (ZMod p) K := 1 - Matrix.of (fun a' a => if a' = -a then m a else 0) with hPdef
  have hsupp : ∀ i j, i ≠ j → j ≠ -i → P i j = 0 := by
    intro i j h h'
    have : i ≠ -j := fun e => h' (by rw [e, neg_neg])
    simp [hPdef, h, this]
  have hanti : ∀ a, a ≠ 0 → ((Matrix.single a (-a) 1 : Matrix (ZMod p) (ZMod p) K) ∈ S) := by
    intro a ha
    have key : ∀ Ks : Finset (ZMod p × ZMod p), (a, -a) ∉ Ks → ∃ Y ∈ S, Y a (-a) ≠ 0 ∧
        (∀ i j, P i j = 0 → Y i j = 0) ∧ ∀ k ∈ Ks, Y k.1 k.2 = 0 := by
      intro Ks
      induction Ks using Finset.induction with
      | empty =>
        intro _
        refine ⟨P, hP, ?_, fun _ _ h => h, by simp⟩
        simpa [hPdef, nn a ha] using hm (-a) (neg_ne_zero.2 ha)
      | insert k Ks hk ih =>
        intro h
        rw [Finset.mem_insert, not_or] at h
        obtain ⟨Y, hY, hY0, hYP, hYK⟩ := ih h.2
        obtain ⟨i, j⟩ := k
        by_cases hk0 : Y i j = 0
        · exact ⟨Y, hY, hY0, hYP, fun k hk => (Finset.mem_insert.1 hk).elim (fun e => e ▸ hk0) (hYK k)⟩
        have hPij : P i j ≠ 0 := fun e => hk0 (hYP i j e)
        obtain ⟨u, hu, hune⟩ : ∃ u ∈ T, u a * (u (-a))⁻¹ ≠ u i * (u j)⁻¹ := by
          by_cases hij : i = j
          · obtain ⟨u, hu, h'⟩ := sep1 a ha
            refine ⟨u, hu, ?_⟩
            rw [hij, mul_inv_cancel₀ ((hT u hu).1 j)]
            intro e
            apply h'
            field_simp [(hT u hu).1 (-a)] at e
            exact e
          · have hj : j = -i := by_contra fun e => hPij (hsupp i j hij e)
            have hi : i ≠ 0 := fun e => hij (by simp [hj, e])
            have hai : a ≠ i := fun e => h.1 (by rw [hj, e])
            obtain ⟨u, hu, h'⟩ := sep2 a ha i hi hai
            refine ⟨u, hu, fun e => h' ?_⟩
            rw [hj] at e
            field_simp [(hT u hu).1 (-a), (hT u hu).1 (-i)] at e
            linear_combination e
        refine ⟨(Matrix.of fun i' j' => u i' * (u j')⁻¹ * Y i' j') - (u i * (u j)⁻¹) • Y,
          S.sub_mem ((hT u hu).2 Y hY) (S.smul_mem _ hY), ?_, ?_, ?_⟩
        · simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← sub_mul]
          exact mul_ne_zero (sub_ne_zero.2 hune) hY0
        · intro i' j' hz
          simp [hYP i' j' hz]
        · intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · simp
          · simp [hYK k hk]
    obtain ⟨Y, hY, hY0, -, hYK⟩ := key (Finset.univ.erase (a, -a)) (Finset.notMem_erase _ _)
    have : Matrix.single a (-a) (1 : K) = (Y a (-a))⁻¹ • Y := by
      ext i j
      by_cases hij : (i, j) = (a, -a)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
        simp [inv_mul_cancel₀ hY0]
      · have h0 : Y i j = 0 := hYK (i, j) (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
        have : ¬(a = i ∧ -a = j) := fun e => hij (by rw [← e.1, ← e.2])
        simp [Matrix.single_apply, this, h0]
    rw [this]
    exact S.smul_mem _ hY
  have hoff : ∀ i j, i ≠ j → ((Matrix.single i j 1 : Matrix (ZMod p) (ZMod p) K) ∈ S) := by
    intro i j hij
    obtain ⟨u, hu, hc⟩ := trans ((i + j) / 2)
    have ha : (i - j) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hij) h2
    have h := hc _ (hanti _ ha)
    have : (Matrix.of fun i' j' => u i' * (u j')⁻¹ *
        (Matrix.single ((i - j) / 2) (-((i - j) / 2)) (1 : K)) (i' - (i + j) / 2) (j' - (i + j) / 2)) =
        (u i * (u j)⁻¹) • Matrix.single i j (1 : K) := by
      have e1 : i - (i + j) / 2 = (i - j) / 2 := by field_simp; ring
      have e2 : j - (i + j) / 2 = -((i - j) / 2) := by field_simp; ring
      ext i' j'
      have : ((i - j) / 2 = i' - (i + j) / 2 ∧ -((i - j) / 2) = j' - (i + j) / 2) ↔ (i = i' ∧ j = j') := by
        rw [← e2, ← e1, sub_left_inj, sub_left_inj]
      simp only [Matrix.of_apply, Matrix.single_apply, this, Matrix.smul_apply, smul_eq_mul]
      by_cases hh : i = i' ∧ j = j'
      · rw [hh.1, hh.2]
      · simp [hh]
    rw [this] at h
    have := S.smul_mem (u i * (u j)⁻¹)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hu i) (inv_ne_zero (hu j))), one_smul] at this
  have hD : (1 - Matrix.single 0 0 1 : Matrix (ZMod p) (ZMod p) K) ∈ S := by
    have e : (1 - Matrix.single 0 0 1 : Matrix (ZMod p) (ZMod p) K) =
        P + ∑ a ∈ Finset.univ.erase (0 : ZMod p), m a • Matrix.single (-a) a (1 : K) := by
      ext i j
      simp only [hPdef, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hj : j = 0
      · subst hj
        rw [Finset.sum_eq_zero fun a ha => if_neg fun e => (Finset.mem_erase.1 ha).1 e.2]
        by_cases hi : i = 0
        · simp [hi, hm0]
        · simp [hi, Ne.symm hi]
      · rw [Finset.sum_eq_single j (fun b _ hb => if_neg fun e => hb e.2) (fun h => absurd (Finset.mem_erase.2
          ⟨hj, Finset.mem_univ _⟩) h), if_neg (fun e : (0 : ZMod p) = i ∧ 0 = j => hj e.2.symm)]
        by_cases hi : i = -j
        · simp [hi]
        · simp [hi, Ne.symm hi]
    rw [e]
    refine S.add_mem hP (S.sum_mem fun a ha => S.smul_mem _ ?_)
    simpa using hanti (-a) (neg_ne_zero.2 (Finset.mem_erase.1 ha).1)
  have hdiag : ∀ c, (1 - Matrix.single c c 1 : Matrix (ZMod p) (ZMod p) K) ∈ S := by
    intro c
    obtain ⟨u, hu, hc⟩ := trans c
    convert hc _ hD using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, sub_left_inj]
    have e : ∀ i : ZMod p, (0 = i - c) ↔ c = i := fun i => by rw [eq_comm, sub_eq_zero, eq_comm]
    simp only [e]
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hu i)]
    · have : ¬(c = i ∧ c = j) := fun h => hij (h.1.symm.trans h.2)
      simp [hij, this]
  have hone : (1 : Matrix (ZMod p) (ZMod p) K) ∈ S := by
    have h := S.sum_mem fun c (_ : c ∈ (Finset.univ : Finset (ZMod p))) => hdiag c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card] at h
    have e : ∑ c : ZMod p, Matrix.single c c (1 : K) = 1 := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun e => hb e.1) (by simp)]
      simp
    rw [e, ← Nat.cast_smul_eq_nsmul K] at h
    replace h : ((p : K) - 1) • (1 : Matrix (ZMod p) (ZMod p) K) ∈ S := by rwa [sub_smul, one_smul]
    have hp1 : ((p : K) - 1) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Fact.out : p.Prime).ne_one)
    have := S.smul_mem ((p : K) - 1)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hp1, one_smul] at this
  refine eq_top_iff.2 fun Y _ => ?_
  rw [Matrix.matrix_eq_sum_single Y]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  rw [show Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1 : K) by simp]
  refine S.smul_mem _ ?_
  by_cases h : i = j
  · subst h
    simpa using S.sub_mem hone (hdiag i)
  · exact hoff i j h

end mon
end ArtinGaloisProofs.LiftOfSeedRepresentation
