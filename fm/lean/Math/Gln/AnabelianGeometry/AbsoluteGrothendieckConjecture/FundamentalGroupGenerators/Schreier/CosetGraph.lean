import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section
open Classical

variable {G : Type} [Group G] [Finite G] {ι κ : Type}

def del (V : Subgroup G) (g : ι → G) (i : κ → ι) (w : κ → G) [Fintype κ] : Finset (ι × G ⧸ V) :=
  Finset.univ.image (fun j : κ => (i j, ((w j : G) : G ⧸ V)))

theorem per_ex {X : Type} [MulAction G X] (a : G) (x : X) : ∃ m : ℕ, 0 < m ∧ a ^ m • x = x :=
  ⟨orderOf a, orderOf_pos a, by rw [pow_orderOf_eq_one, one_smul]⟩

theorem del_off (V : Subgroup G) (g : ι → G) (i : κ → ι) (w : κ → G) [Fintype κ]
    (ha : ∀ (j j' : κ) (e : ℕ), i j = i j' → (w j')⁻¹ * g (i j) ^ e * w j ∈ V → j = j') (j : κ) (k : ℕ)
    (hk : 0 < k) (hk' : k < Nat.find (per_ex (g (i j)) ((w j : G) : G ⧸ V))) :
    (i j, g (i j) ^ k • ((w j : G) : G ⧸ V)) ∉ del V g i w := by
  intro h
  obtain ⟨j', _, h'⟩ := Finset.mem_image.mp h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at h2
  have hj := ha j j' k h1.symm (by rw [mul_assoc]; exact h2)
  subst hj
  apply Nat.find_min (per_ex (g (i j)) ((w j : G) : G ⧸ V)) hk'
  refine ⟨hk, ?_⟩
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  convert V.inv_mem h2 using 1
  group

theorem del_stable (V : Subgroup G) (g : ι → G) (i : κ → ι) (w : κ → G) [Fintype κ]
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (ha : ∀ (j j' : κ) (e : ℕ), i j = i j' → (w j')⁻¹ * g (i j) ^ e * w j ∈ V → j = j')
    [Fintype (G ⧸ V)] (A : Finset (G ⧸ V)) (hb : ((1 : G) : G ⧸ V) ∈ A)
    (hA : ∀ e : ι × G ⧸ V, e ∉ del V g i w → (e.2 ∈ A ↔ g e.1 • e.2 ∈ A)) : A = Finset.univ := by
  have hgen : ∀ (i' : ι) (x : G ⧸ V), x ∈ A → g i' • x ∈ A := by
    intro i' x hx
    by_cases he : (i', x) ∈ del V g i w
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨hm0, hm1⟩ := Nat.find_spec (per_ex (g (i j)) ((w j : G) : G ⧸ V))
      obtain ⟨m, hm⟩ : ∃ m, Nat.find (per_ex (g (i j)) ((w j : G) : G ⧸ V)) = m := ⟨_, rfl⟩
      rw [hm] at hm0 hm1
      have claim : ∀ d : ℕ, d + 1 ≤ m → g (i j) ^ (m - d) • ((w j : G) : G ⧸ V) ∈ A := by
        intro d
        induction d with
        | zero => intro _; rw [Nat.sub_zero, hm1]; exact hx
        | succ d ih =>
          intro hd
          have hoff := del_off V g i w ha j (m - (d + 1)) (by omega) (by omega)
          have h2 := (hA _ hoff).mpr
          dsimp only at h2
          apply h2
          rw [← mul_smul, ← pow_succ', show m - (d + 1) + 1 = m - d by omega]
          exact ih (by omega)
      have h3 := claim (m - 1) (by omega)
      rwa [show m - (m - 1) = 1 by omega, pow_one] at h3
    · exact (hA (i', x) he).mp hx
  have pw : ∀ h : G, (∀ x ∈ A, h • x ∈ A) → ∀ n : ℕ, ∀ x ∈ A, h ^ n • x ∈ A := by
    intro h hh n
    induction n with
    | zero => intro x hx; rwa [pow_zero, one_smul]
    | succ n ih => intro x hx; rw [pow_succ', mul_smul]; exact hh _ (ih x hx)
  have hall : ∀ h : G, ∀ x ∈ A, h • x ∈ A := by
    intro h
    have hh : h ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem y hy => obtain ⟨i', rfl⟩ := hy; exact hgen i'
    | one => intro x hx; rwa [one_smul]
    | mul y z _ _ hy hz => intro x hx; rw [mul_smul]; exact hy _ (hz x hx)
    | inv y _ hy =>
      have h1 : y ^ (orderOf y - 1) * y = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos y), pow_orderOf_eq_one]
      rw [← eq_inv_of_mul_eq_one_left h1]
      exact pw y hy _
  rw [Finset.eq_univ_iff_forall]
  intro x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  have h4 := hall h _ hb
  rwa [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h4

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
