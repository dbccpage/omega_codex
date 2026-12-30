import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {S : Type} [Ring S] [Algebra (ZMod l) S] {I : ℕ → Submodule (ZMod l) S} {N : ℕ}

theorem filt_antitone (h : Filt l I N) {a b : ℕ} (hab : a ≤ b) : I b ≤ I a :=
  antitone_nat_of_succ_le h.2.1 hab

theorem filt_eq_zero_of_mem_of_le (h : Filt l I N) {k : ℕ} (hk : N ≤ k) {s : S} (hs : s ∈ I k) : s = 0 := by
  have h1 := filt_antitone l h hk hs
  rw [h.2.2.2] at h1
  exact (Submodule.mem_bot _).1 h1

theorem filt_pow_mem (h : Filt l I N) {s : S} (hs : s ∈ I 1) (k : ℕ) : s ^ k ∈ I k := by
  induction k with
  | zero => rw [pow_zero]; exact h.1
  | succ k ih => rw [pow_succ]; exact h.2.2.1 k 1 _ ih _ hs

theorem filt_pow_prime_pow_eq_one (h : Filt l I N) {s : S} (hs : s - 1 ∈ I 1) {k : ℕ} (hk : N ≤ k) :
    s ^ l ^ k = 1 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  haveI : CharP S l := charP_of_injective_algebraMap (algebraMap (ZMod l) S).injective l
  have h1 : 1 + (s - 1) = s := by abel
  have h2 : (s - 1) ^ l ^ k = 0 :=
    filt_eq_zero_of_mem_of_le l h (hk.trans (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le) (filt_pow_mem l h hs _)
  have h3 : (1 + (s - 1)) ^ l ^ k = 1 ^ l ^ k + (s - 1) ^ l ^ k := by
    apply add_pow_char_pow_of_commute
    exact Commute.one_left _
  rw [h1, h2, one_pow, add_zero] at h3
  exact h3

theorem filt_isUnit_of_sub_one_mem (h : Filt l I N) {s : S} (hs : s - 1 ∈ I 1) : IsUnit s :=
  IsUnit.of_pow_eq_one (filt_pow_prime_pow_eq_one l h hs le_rfl) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)

theorem unipotent_unit_pow_pow_eq_one (h : Filt l I N) {u : Sˣ} (hs : (u : S) - 1 ∈ I 1) {k : ℕ} (hk : N ≤ k) :
    u ^ l ^ k = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, filt_pow_prime_pow_eq_one l h hs hk, Units.val_one])

theorem filt_mul_sub_one_sub_add_mem_two (h : Filt l I N) {s t : S} (hs : s - 1 ∈ I 1) (ht : t - 1 ∈ I 1) :
    s * t - 1 - (s - 1 + (t - 1)) ∈ I 2 := by
  have e : s * t - 1 - (s - 1 + (t - 1)) = (s - 1) * (t - 1) := by noncomm_ring
  rw [e]
  exact h.2.2.1 1 1 _ hs _ ht

theorem filt_mul_sub_one_mem_one (h : Filt l I N) {s t : S} (hs : s - 1 ∈ I 1) (ht : t - 1 ∈ I 1) :
    s * t - 1 ∈ I 1 := by
  have h1 := add_mem (h.2.1 1 (filt_mul_sub_one_sub_add_mem_two l h hs ht)) (add_mem hs ht)
  rwa [sub_add_cancel] at h1

def filtrationUnipotentUnits (h : Filt l I N) : Subgroup Sˣ where
  carrier := {u : Sˣ | (u : S) - 1 ∈ I 1}
  one_mem' := by
    change ((1 : Sˣ) : S) - 1 ∈ I 1
    rw [Units.val_one, sub_self]; exact zero_mem _
  mul_mem' := fun {a b} ha hb => by
    change ((a * b : Sˣ) : S) - 1 ∈ I 1
    rw [Units.val_mul]; exact filt_mul_sub_one_mem_one l h ha hb
  inv_mem' := fun {u} hu => by
    have hp : ∀ k : ℕ, (u : S) ^ k - 1 ∈ I 1 := by
      intro k
      induction k with
      | zero => rw [pow_zero, sub_self]; exact zero_mem _
      | succ k ih => rw [pow_succ]; exact filt_mul_sub_one_mem_one l h ih hu
    have h1 : 1 ≤ l ^ N := Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
    have h2 : u ^ (l ^ N - 1) * u = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h1]; exact unipotent_unit_pow_pow_eq_one l h hu le_rfl
    change ((u⁻¹ : Sˣ) : S) - 1 ∈ I 1
    rw [← eq_inv_of_mul_eq_one_left h2, Units.val_pow_eq_pow_val]
    exact hp _

theorem isPGroup_filtrationUnipotentUnits (h : Filt l I N) : IsPGroup l (filtrationUnipotentUnits l h) := fun g =>
  ⟨N, Subtype.ext (unipotent_unit_pow_pow_eq_one l h g.2 le_rfl)⟩

theorem rep_map_sub_rep_mem_filtration_two {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (h : Filt l I N)
    (ρ : G →* Sˣ) (hρ : IsLocallyConstant ρ) (hu : ∀ g : G, (ρ g : S) - 1 ∈ I 1) (φ : G →* G)
    (hφ : Tr l φ) (y : G) : (ρ (φ y) : S) - ρ y ∈ I 2 := by
  refine (Submodule.Quotient.mk_eq_zero (I 2)).1 ?_
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod l) _).1 fun f => ?_
  let t : G →* Multiplicative (ZMod l) := MonoidHom.mk'
    (fun g : G => Multiplicative.ofAdd (f ((I 2).mkQ ((ρ g : S) - 1)))) (by
      intro a b
      have e : (I 2).mkQ ((ρ (a * b) : S) - 1) = (I 2).mkQ ((ρ a : S) - 1 + ((ρ b : S) - 1)) := by
        rw [map_mul, Units.val_mul]
        exact (Submodule.Quotient.eq (I 2)).2 (filt_mul_sub_one_sub_add_mem_two l h (hu a) (hu b))
      rw [e, map_add, map_add, ofAdd_add])
  have ht : IsLocallyConstant t :=
    hρ.comp fun u : Sˣ => Multiplicative.ofAdd (f ((I 2).mkQ ((u : S) - 1)))
  have h1 : f ((I 2).mkQ ((ρ (φ y) : S) - 1)) = f ((I 2).mkQ ((ρ y : S) - 1)) :=
    Multiplicative.ofAdd.injective (hφ t ht y)
  have e : (ρ (φ y) : S) - ρ y = ((ρ (φ y) : S) - 1) - ((ρ y : S) - 1) := by abel
  change f ((I 2).mkQ _) = 0
  rw [e, map_sub, map_sub, h1, sub_self]

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
