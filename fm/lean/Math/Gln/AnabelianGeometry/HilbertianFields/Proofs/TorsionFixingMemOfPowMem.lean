import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open MulAction

theorem TorsionFixingPowers.mem_torsionFixingSubgroup_iff {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] (m : ℕ) (g : G) :
    g ∈ torsionFixingSubgroup₃ G A m ↔ ∀ P : A, m • P = 0 → g • P = P := mem_fixingSubgroup_iff G

theorem TorsionFixingPowers.pow_mem_torsionFixingSubgroup_mul {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] (g : G) (M l : ℕ) (h1 : g ∈ torsionFixingSubgroup₃ G A M)
    (h2 : g ∈ torsionFixingSubgroup₃ G A (l ^ 2)) : g ^ l ∈ torsionFixingSubgroup₃ G A (l * M) := by
  rw [TorsionFixingPowers.mem_torsionFixingSubgroup_iff] at h1 h2 ⊢
  intro P hP
  have e1 : g • (l • P) = l • P := h1 _ (by rw [smul_smul, mul_comm]; exact hP)
  have e2 : l • (g • P - P) = 0 := by rw [smul_sub, smul_comm l g P, e1, sub_self]
  have e3 : g • (g • P - P) = g • P - P := h2 _ (by rw [sq, mul_smul, e2, smul_zero])
  have e4 : ∀ j : ℕ, g ^ j • P = P + j • (g • P - P) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, ih, smul_add, ← smul_comm j g, e3, succ_nsmul]
      abel
  rw [e4, e2, add_zero]

theorem TorsionFixingPowers.pow_mem_torsionFixingSubgroup_mul_of_primes {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] (g : G) (M : ℕ) (h1 : g ∈ torsionFixingSubgroup₃ G A M)
    (h2 : ∀ l : ℕ, l.Prime → g ∈ torsionFixingSubgroup₃ G A (l ^ 2)) (n : ℕ) : g ^ n ∈ torsionFixingSubgroup₃ G A (n * M) := by
  induction n using induction_on_primes with
  | zero => rw [pow_zero]; exact one_mem _
  | one => rwa [pow_one, one_mul]
  | prime_mul l a hl ih =>
    rw [mul_comm l a, pow_mul, mul_comm a l, mul_assoc]
    exact TorsionFixingPowers.pow_mem_torsionFixingSubgroup_mul _ _ l ih (pow_mem (h2 l hl) a)

theorem torsion_fixing_mem_of_pow_mem : HilbertianFields.TorsionFixingMemOfPowMem := by
  intro G A _ _ _ _ _ _ p V hp hs hV hfix
  have hc : IsCompact ((V : Set G)ᶜ) := hV.isClosed_compl.isCompact
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun P : {P : A // IsOfFinAddOrder P} => ((stabilizer G P.1 : Set G))ᶜ)
    (fun P => (Subgroup.isClosed_of_isOpen _ (hs P.1)).isOpen_compl) (fun a ha => by
      by_contra hn
      refine ha (hfix a fun P hP => ?_)
      by_contra h2
      exact hn (Set.mem_iUnion.2 ⟨⟨P, hP⟩, h2⟩))
  have N0 : ∏ P ∈ t, addOrderOf P.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P _ => P.2.addOrderOf_pos.ne'
  have hN : ∀ a ∈ torsionFixingSubgroup₃ G A (∏ P ∈ t, addOrderOf P.1), a ∈ V := fun a ha => by
    by_contra hn
    obtain ⟨P, hP, h2⟩ := Set.mem_iUnion₂.1 (ht hn)
    exact h2 ((TorsionFixingPowers.mem_torsionFixingSubgroup_iff _ _).1 ha P.1 (addOrderOf_dvd_iff_nsmul_eq_zero.1 (Finset.dvd_prod_of_mem _ hP)))
  obtain ⟨m, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 p hp.ne_one
  refine ⟨m, fun h h1 h2 h3 => ?_⟩
  have h4 : h ^ n ∈ V := hN _ (by rw [e, mul_comm]; exact TorsionFixingPowers.pow_mem_torsionFixingSubgroup_mul_of_primes h _ h1 h2 n)
  have cop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h5 := V.mul_mem (V.zpow_mem h3 (Nat.gcdA p n)) (V.zpow_mem h4 (Nat.gcdB p n))
  rwa [← zpow_natCast h p, ← zpow_natCast h n, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one,
    Nat.cast_one, zpow_one] at h5

end HilbertianFields.HilbertianProofs
