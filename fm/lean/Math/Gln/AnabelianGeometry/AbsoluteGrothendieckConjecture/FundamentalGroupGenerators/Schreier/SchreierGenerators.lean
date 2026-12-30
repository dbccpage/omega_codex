import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section

variable {G : Type} [Group G] {X : Type} [MulAction G X] {ι : Type}

def sc (g : ι → G) (t : X → G) (i : ι) (x : X) : G := (t (g i • x))⁻¹ * g i * t x

theorem stab_le (g : ι → G) (t : X → G) (b : X) (K : Subgroup G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hb : t b = 1) (hK : ∀ (i : ι) (x : X), sc g t i x ∈ K) : MulAction.stabilizer G b ≤ K := by
  let H' : Subgroup G :=
    { carrier := {h | ∀ x : X, (t (h • x))⁻¹ * h * t x ∈ K}
      one_mem' := by simp
      mul_mem' := by
        intro a a' ha ha'
        simp only [Set.mem_setOf_eq] at *
        intro x
        have := K.mul_mem (ha (a' • x)) (ha' x)
        rw [mul_smul]
        convert this using 1
        group
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        intro x
        have := K.inv_mem (ha (a⁻¹ • x))
        rw [smul_inv_smul] at this
        convert this using 1
        group }
  have hH : H' = ⊤ := by
    rw [eq_top_iff, ← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩ x
    exact hK i x
  intro v hv
  have h1 : v ∈ H' := hH ▸ Subgroup.mem_top v
  have h2 : (t (v • b))⁻¹ * v * t b ∈ K := h1 b
  rw [MulAction.mem_stabilizer_iff.mp hv, hb] at h2
  simpa using h2

theorem cyc_mem (g : ι → G) (t : X → G) (K : Subgroup G) (i : ι) (x : X) (m : ℕ) (hm : 1 ≤ m)
    (hx : g i ^ m • x = x) (hk : ∀ k : ℕ, 0 < k → k < m → sc g t i (g i ^ k • x) ∈ K)
    (hP : (t x)⁻¹ * g i ^ m * t x ∈ K) : sc g t i x ∈ K := by
  have claim : ∀ k : ℕ, 1 ≤ k → k ≤ m → (t (g i ^ k • x))⁻¹ * g i ^ k * t x * (sc g t i x)⁻¹ ∈ K := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk2
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp [sc]
      · have := K.mul_mem (hk k hk0 (by omega)) (ih hk0 (by omega))
        convert this using 1
        unfold sc
        rw [pow_succ', mul_smul]
        group
  have h3 := claim m hm le_rfl
  rw [hx] at h3
  have := K.mul_mem (K.inv_mem h3) hP
  convert this using 1
  group

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
