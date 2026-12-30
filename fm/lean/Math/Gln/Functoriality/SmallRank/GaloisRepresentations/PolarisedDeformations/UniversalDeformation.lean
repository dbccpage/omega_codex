import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalFramedLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesTransport

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pow_le_aux {R : Type} [CommRing R] (I M : Ideal R) (hI : I ≤ M) (h : M ≤ I ⊔ M ^ 2) (n : ℕ) :
    M ^ (n + 1) ≤ I ^ (n + 1) ⊔ M ^ (n + 2) := by
  have hle : ∀ i j, i ≤ j → M ^ j ≤ M ^ i := fun i j h => Ideal.pow_le_pow_right h
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc M ^ (n + 1 + 1) = M * M ^ (n + 1) := pow_succ' _ _
      _ ≤ (I ⊔ M ^ 2) * (I ^ (n + 1) ⊔ M ^ (n + 2)) := Ideal.mul_mono h ih
      _ ≤ I ^ (n + 1 + 1) ⊔ M ^ (n + 1 + 2) := by
        have a1 : I * I ^ (n + 1) ≤ I ^ (n + 1 + 1) := (pow_succ' I (n + 1)).symm.le
        have a2 : I * M ^ (n + 2) ≤ M ^ (n + 1 + 2) := (Ideal.mul_mono_left hI).trans (by
          rw [← pow_succ'])
        have a3 : M ^ 2 * I ^ (n + 1) ≤ M ^ (n + 1 + 2) :=
          (Ideal.mul_mono_right (Ideal.pow_right_mono hI _)).trans (by
            rw [← pow_add]; exact hle _ _ (by omega))
        have a4 : M ^ 2 * M ^ (n + 2) ≤ M ^ (n + 1 + 2) := by
          rw [← pow_add]; exact hle _ _ (by omega)
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        exact sup_le (sup_le (le_sup_of_le_left a1) (le_sup_of_le_right a2))
          (sup_le (le_sup_of_le_right a3) (le_sup_of_le_right a4))

theorem approx (R : CompleteNoetherianLocalAlgebra E) (S₀ : Subalgebra (OE E) R.R)
    (h : maximalIdeal R.R ≤ Ideal.span {u | u ∈ S₀ ∧ u ∈ maximalIdeal R.R} ⊔ maximalIdeal R.R ^ 2) :
    ∀ (x : R.R) (n : ℕ), ∃ b ∈ S₀, x - b ∈ maximalIdeal R.R ^ n := by
  set M := maximalIdeal R.R
  set I := Ideal.span {u | u ∈ S₀ ∧ u ∈ M}
  have hI : I ≤ M := Ideal.span_le.2 fun u hu => hu.2
  have hle : ∀ i j, i ≤ j → M ^ j ≤ M ^ i := fun i j h => Ideal.pow_le_pow_right h
  have h1 : ∀ x, ∃ b ∈ S₀, x - b ∈ M := fun x => by
    obtain ⟨o, ho⟩ := R.res x
    exact ⟨_, Subalgebra.algebraMap_mem _ o, ho⟩
  have base : ∀ z ∈ I, ∃ b ∈ S₀, b ∈ M ^ 1 ∧ z - b ∈ M ^ 2 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem u hu => exact ⟨u, hu.1, by simpa using hu.2, by simp⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hb1, hb2⟩ := hx
      obtain ⟨b', hb', hb1', hb2'⟩ := hy
      exact ⟨b + b', add_mem hb hb', add_mem hb1 hb1', by
        rw [add_sub_add_comm]; exact add_mem hb2 hb2'⟩
    | smul c z _ hz =>
      obtain ⟨b, hb, hb1, hb2⟩ := hz
      obtain ⟨s, hs, hs1⟩ := h1 c
      refine ⟨s * b, mul_mem hs hb, Ideal.mul_mem_left _ _ hb1, ?_⟩
      have e : c • z - s * b = s * (z - b) + (c - s) * (b + (z - b)) := by
        rw [smul_eq_mul]; ring
      rw [e]
      refine add_mem (Ideal.mul_mem_left _ _ hb2) ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hs1 (add_mem (by simpa using hb1) (by simpa using hle 1 2 (by omega) hb2))
  have hP : ∀ n, ∀ z ∈ I ^ (n + 1), ∃ b ∈ S₀, b ∈ M ^ (n + 1) ∧ z - b ∈ M ^ (n + 2) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using base z (by simpa using hz)
    | succ n ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on (C := fun z => ∃ b ∈ S₀, b ∈ M ^ (n + 1 + 1) ∧
        z - b ∈ M ^ (n + 1 + 2)) hz (fun x hx y hy => ?_) (fun x y hx hy => ?_)
      · obtain ⟨b, hb, hb1, hb2⟩ := ih x hx
        obtain ⟨b', hb', hb1', hb2'⟩ := base y hy
        refine ⟨b * b', mul_mem hb hb', ?_, ?_⟩
        · rw [pow_succ]; exact Ideal.mul_mem_mul hb1 (by simpa using hb1')
        · have e : x * y - b * b' = b * (y - b') + (x - b) * b' + (x - b) * (y - b') := by ring
          rw [e]
          refine add_mem (add_mem ?_ ?_) ?_
          · have := Ideal.mul_mem_mul hb1 hb2'; rw [← pow_add] at this; exact this
          · have := Ideal.mul_mem_mul hb2 hb1'
            rw [← pow_add] at this; exact hle (n + 1 + 2) (n + 2 + 1) (by omega) this
          · have := Ideal.mul_mem_mul hb2 hb2'
            rw [← pow_add] at this; exact hle (n + 1 + 2) (n + 2 + 2) (by omega) this
      · obtain ⟨b, hb, hb1, hb2⟩ := hx
        obtain ⟨b', hb', hb1', hb2'⟩ := hy
        exact ⟨b + b', add_mem hb hb', add_mem hb1 hb1', by
          rw [add_sub_add_comm]; exact add_mem hb2 hb2'⟩
  have hQ : ∀ n x, ∃ b ∈ S₀, x - b ∈ M ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro x; simpa using h1 x
    | succ n ih =>
      intro x
      obtain ⟨b, hb, hxb⟩ := ih x
      obtain ⟨z, hz, m, hm, hzm⟩ := Submodule.mem_sup.1 (pow_le_aux I M hI h n hxb)
      obtain ⟨b', hb', -, hb2⟩ := hP n z hz
      refine ⟨b + b', add_mem hb hb', ?_⟩
      have e : x - (b + b') = (z - b') + m := by rw [← sub_sub, ← hzm]; ring
      rw [e]; exact add_mem hb2 (by simpa using hm)
  intro x n
  cases n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n => exact hQ n x

end PolarisedDeformation.df2

theorem PolarisedDeformation.D.univ : D.Univ := fun _ _ _ _ _ _ _ _ _ _ Q hR hQ =>
  ⟨df2.univEx' D.tWb Q hR hQ, fun R r hU x n => df2.approx R _ (df2.maximalIdeal_le_span_trace_sup_sq D.tWb hR hQ hU) x n⟩
