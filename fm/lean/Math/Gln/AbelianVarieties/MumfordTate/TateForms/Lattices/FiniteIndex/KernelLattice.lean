import Mathlib

namespace MumfordTateTateForms.LU

theorem card_ker_mul_card_range₂ {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] (f : A →+ B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem avoid {U G C : Type*} [AddCommGroup U] [AddCommGroup G] [Finite U] (s : Finset C) (T : C → U →+ G) (N : ℕ) (l : s.card < N)
    (h : ∀ c ∈ s, N ≤ Nat.card (T c).range) : ∃ θ, ∀ c ∈ s, T c θ ≠ 0 := by
  classical
  have := Fintype.ofFinite U
  have hk : ∀ c ∈ s, N * (Finset.univ.filter fun θ => T c θ = 0).card ≤ Fintype.card U := by
    intro c hc
    have e : Nat.card (T c).ker = (Finset.univ.filter fun θ => T c θ = 0).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_ker (f := T c) (x := x)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← e, ← Nat.card_eq_fintype_card, ← card_ker_mul_card_range₂ (T c), mul_comm (Nat.card (T c).ker)]
    exact Nat.mul_le_mul_right _ (h c hc)
  by_contra hne
  push_neg at hne
  have hsub : (Finset.univ : Finset U) ⊆ s.biUnion (fun c => Finset.univ.filter fun θ => T c θ = 0) := by
    intro θ _
    obtain ⟨c, hc, h0⟩ := hne θ
    exact Finset.mem_biUnion.2 ⟨c, hc, by simp [h0]⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at h1
  have h2 : N * Fintype.card U ≤ s.card * Fintype.card U := by
    calc N * Fintype.card U ≤ N * ∑ c ∈ s, (Finset.univ.filter fun θ => T c θ = 0).card :=
          Nat.mul_le_mul_left _ h1
      _ = ∑ c ∈ s, N * (Finset.univ.filter fun θ => T c θ = 0).card := by rw [Finset.mul_sum]
      _ ≤ ∑ c ∈ s, Fintype.card U := Finset.sum_le_sum hk
      _ = s.card * Fintype.card U := by simp
  have hU : 0 < Fintype.card U := Fintype.card_pos
  exact absurd (Nat.le_of_mul_le_mul_right h2 hU) (not_le.2 l)

theorem box (J : Type*) [Fintype J] (t : ℕ) : ∃ s : Finset (J → ℤ), s.card < 2 ^ ((t + 2) * Fintype.card J) ∧ ∀ c, c ∈ s ↔ c ≠ 0 ∧ ∀ z, |c z| ≤ 2 ^ t := by
  classical
  refine ⟨(Fintype.piFinset fun _ : J => Finset.Icc (-(2 ^ t : ℤ)) (2 ^ t)).erase 0, ?_, ?_⟩
  · have h0 : (0 : J → ℤ) ∈ Fintype.piFinset fun _ : J => Finset.Icc (-(2 ^ t : ℤ)) (2 ^ t) := by
      simp only [Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
      intro _
      exact ⟨neg_nonpos.2 (by positivity), by positivity⟩
    rw [Finset.card_erase_of_mem h0, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Int.card_Icc]
    have e : (2 ^ t + 1 - -(2 ^ t : ℤ)) = ((2 ^ (t + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast, pow_mul]
    have hle : 2 ^ (t + 1) + 1 ≤ 2 ^ (t + 2) := by
      rw [pow_succ 2 (t + 1)]
      have := Nat.one_le_two_pow (n := t + 1)
      omega
    have hpos : 0 < (2 ^ (t + 1) + 1) ^ Fintype.card J := by positivity
    calc (2 ^ (t + 1) + 1) ^ Fintype.card J - 1 < (2 ^ (t + 1) + 1) ^ Fintype.card J :=
          Nat.sub_lt hpos one_pos
      _ ≤ (2 ^ (t + 2)) ^ Fintype.card J := Nat.pow_le_pow_left hle _
  · intro c
    simp [Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem card_range_mulLeft_pow_eq_card_ker_mul {O : Type*} [CommRing O] [Finite O] (π : O) (r a : ℕ) (ha : a < r)
    (k : ∀ y, π * y = 0 → π ^ (r - 1) ∣ y) :
    Nat.card (AddMonoidHom.mulLeft (π ^ a)).range =
      Nat.card (AddMonoidHom.mulLeft π).ker * Nat.card (AddMonoidHom.mulLeft (π ^ (a + 1))).range := by
  let g : (AddMonoidHom.mulLeft (π ^ a)).range →+ O :=
    (AddMonoidHom.mulLeft π).comp (AddMonoidHom.mulLeft (π ^ a)).range.subtype
  have hr : g.range = (AddMonoidHom.mulLeft (π ^ (a + 1))).range := by
    ext y
    simp only [AddMonoidHom.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨w, rfl⟩ := AddMonoidHom.mem_range.1 hx
      exact ⟨w, show π ^ (a + 1) * w = π * (π ^ a * w) by ring⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨π ^ a * w, AddMonoidHom.mem_range.2 ⟨w, rfl⟩⟩,
        show π * (π ^ a * w) = π ^ (a + 1) * w by ring⟩
  have hk : Nat.card g.ker = Nat.card (AddMonoidHom.mulLeft π).ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, AddMonoidHom.mem_ker.2 (AddMonoidHom.mem_ker.1 x.2)⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, AddMonoidHom.mem_ker.2 (AddMonoidHom.mem_ker.1 y.2)⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    have hy : π * y.1 = 0 := AddMonoidHom.mem_ker.1 y.2
    obtain ⟨w, hw⟩ := k _ hy
    refine AddMonoidHom.mem_range.2 ⟨π ^ (r - 1 - a) * w, ?_⟩
    show π ^ a * (π ^ (r - 1 - a) * w) = y.1
    rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [← card_ker_mul_card_range₂ g, hk, hr]

theorem card_pow {O : Type*} [CommRing O] [Finite O] [Nontrivial O] (π : O) (r : ℕ) (z : π ^ r = 0) (k : ∀ y, π * y = 0 → π ^ (r - 1) ∣ y) :
    ∃ q : ℕ, 2 ≤ q ∧ Nat.card O = q ^ r ∧ ∀ (a : ℕ) (Ω : Type) [Fintype Ω], Nat.card (Set.range fun y : Ω → O => π ^ a • y) = q ^ ((r - a) * Fintype.card Ω) := by
  classical
  set q := Nat.card (AddMonoidHom.mulLeft π).ker with hq
  have norms_le_uniformBound : ∀ a, r ≤ a → Nat.card (AddMonoidHom.mulLeft (π ^ a)).range = 1 := by
    intro a ha
    have hpa : π ^ a = 0 := by
      rw [← Nat.add_sub_cancel' ha, pow_add, z, zero_mul]
    have : (AddMonoidHom.mulLeft (π ^ a)).range = ⊥ := by
      ext y
      simp [AddMonoidHom.mem_range, hpa, eq_comm]
    rw [this, AddSubgroup.card_bot]
  have hind : ∀ d a, a + d = r → Nat.card (AddMonoidHom.mulLeft (π ^ a)).range = q ^ d := by
    intro d
    induction d with
    | zero => intro a ha; rw [norms_le_uniformBound a (by omega), pow_zero]
    | succ d ih =>
      intro a ha
      rw [card_range_mulLeft_pow_eq_card_ker_mul π r a (by omega) k, ih (a + 1) (by omega), pow_succ, mul_comm]
  have hc : ∀ a, Nat.card (AddMonoidHom.mulLeft (π ^ a)).range = q ^ (r - a) := by
    intro a
    rcases le_or_gt r a with ha | ha
    · rw [norms_le_uniformBound a ha, Nat.sub_eq_zero_of_le ha, pow_zero]
    · exact hind (r - a) a (by omega)
  have h0 : Nat.card O = q ^ r := by
    have : (AddMonoidHom.mulLeft (π ^ 0)).range = ⊤ := by
      ext y
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]
      exact ⟨y, by simp⟩
    rw [← AddSubgroup.card_top (G := O), ← this, hc 0, Nat.sub_zero]
  refine ⟨q, ?_, h0, ?_⟩
  · by_contra hlt
    have h1 : q ^ r ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    have h2 : 1 < Nat.card O := Finite.one_lt_card
    omega
  · intro a Ω _
    have e : (Set.range fun y : Ω → O => π ^ a • y) ≃ (Ω → (AddMonoidHom.mulLeft (π ^ a)).range) :=
      { toFun := fun x ω => ⟨x.1 ω, by
          obtain ⟨y, hy⟩ := x.2
          exact AddMonoidHom.mem_range.2 ⟨y ω, by rw [← hy]; rfl⟩⟩
        invFun := fun g => ⟨fun ω => (g ω).1,
          ⟨fun ω => Classical.choose (AddMonoidHom.mem_range.1 (g ω).2), funext fun ω =>
            Classical.choose_spec (AddMonoidHom.mem_range.1 (g ω).2)⟩⟩
        left_inv := fun x => rfl
        right_inv := fun g => rfl }
    rw [Nat.card_congr e, Nat.card_fun, hc a, Nat.card_eq_fintype_card, ← pow_mul]

theorem lattice {ι G : Type*} [Fintype ι] [AddCommGroup G] [Finite G] (a : (ι → ℤ) →+ G) :
    ∃ u : Matrix ι ι ℤ, Function.Injective (u.map fun z => (z : ℚ)).mulVec ∧ ∀ c, c ∈ Set.range u.mulVec ↔ a c = 0 := by
  classical
  let K : Submodule ℤ (ι → ℤ) := LinearMap.ker a.toIntLinearMap
  have hK : ∀ c, c ∈ K ↔ a c = 0 := fun c => LinearMap.mem_ker
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) K
  have hn : n = Fintype.card ι := by
    have h1 : Module.finrank ℤ K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 : Module.finrank ℤ K ≤ Fintype.card ι := by
      have := Submodule.finrank_le K
      rwa [Module.finrank_fintype_fun_eq_card] at this
    have h3 : Fintype.card ι ≤ Module.finrank ℤ K := by
      have hG : (Nat.card G : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
      rw [← Module.finrank_fintype_fun_eq_card (R := ℤ)]
      refine ((LinearMap.lsmul ℤ (ι → ℤ) (Nat.card G : ℤ)).codRestrict K fun x => ?_).finrank_le_finrank_of_injective ?_
      · rw [hK, LinearMap.lsmul_apply, map_zsmul, natCast_zsmul, card_nsmul_eq_zero']
      · exact (LinearMap.lsmul_injective hG).codRestrict _
    omega
  let v : Module.Basis ι ℤ K := b.reindex (Fintype.equivFinOfCardEq hn.symm).symm
  let u : Matrix ι ι ℤ := Matrix.of fun i j => (v j : ι → ℤ) i
  have hmv : ∀ d, u.mulVec d = ((∑ j, d j • v j : K) : ι → ℤ) := by
    intro d
    ext i
    simp [u, Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply, mul_comm]
  have hinj : ∀ d, u.mulVec d = 0 → d = 0 := by
    intro d hd
    rw [hmv, Submodule.coe_eq_zero] at hd
    exact funext (Fintype.linearIndependent_iff.1 v.linearIndependent d hd)
  have hdet : u.det ≠ 0 := by
    intro h0
    obtain ⟨d, hd0, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hd0 (hinj d hd)
  have hdetQ : (u.map fun z => (z : ℚ)).det ≠ 0 := by
    have := RingHom.map_det (Int.castRingHom ℚ) u
    rw [show (Int.castRingHom ℚ).mapMatrix u = u.map fun z => (z : ℚ) from rfl] at this
    rw [← this, eq_intCast]
    exact_mod_cast hdet
  refine ⟨u, ?_, ?_⟩
  · intro x y hxy
    by_contra hne
    have h0 : (u.map fun z => (z : ℚ)).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    exact hdetQ (Matrix.exists_mulVec_eq_zero_iff.1 ⟨x - y, sub_ne_zero.2 hne, h0⟩)
  · intro c
    constructor
    · rintro ⟨d, rfl⟩
      rw [← hK, hmv]
      exact Submodule.coe_mem _
    · intro hc
      refine ⟨fun j => v.repr ⟨c, (hK c).2 hc⟩ j, ?_⟩
      rw [hmv, v.sum_repr]

end MumfordTateTateForms.LU
