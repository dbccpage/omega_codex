import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {G X M : Type} [Group G] [MulAction G X] [AddCommMonoid M]

theorem exists_smul_eq_of_orbitQuotient_mk_eq {x y : X} (h : (Quotient.mk _ x : orbitRel.Quotient G X) = Quotient.mk _ y) :
    ∃ g : G, g • y = x := by
  have := Quotient.exact h
  exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 this)

theorem exists_smul_eq_orbitQuotient_out (x : X) : ∃ g : G, g • x = (Quotient.mk _ x : orbitRel.Quotient G X).out :=
  exists_smul_eq_of_orbitQuotient_mk_eq (by rw [Quotient.out_eq])

theorem orbitQuotient_mk_smul (g : G) (x : X) :
    (Quotient.mk _ (g • x) : orbitRel.Quotient G X) = Quotient.mk _ x :=
  Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

theorem finsum_orbit_eq_sum_representatives (h : X → M) (hh : ∀ (g : G) x, h (g • x) = h x) (R : Finset X)
    (hR1 : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ g : G, g • r1 = r2 → r1 = r2)
    (hR2 : ∀ x, h x ≠ 0 → ∃ g : G, g • x ∈ R) :
    ∑ᶠ o : orbitRel.Quotient G X, h o.out = ∑ r ∈ R, h r := by
  rw [finsum_eq_sum_of_support_subset (s := R.image fun r => (Quotient.mk _ r : orbitRel.Quotient G X))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨g, hg⟩ := exists_smul_eq_orbitQuotient_out (G := G) r
      rw [← hg, hh]
    · intro r1 h1 r2 h2 he
      obtain ⟨g, hg⟩ := exists_smul_eq_of_orbitQuotient_mk_eq (G := G) he
      exact (hR1 r2 h2 r1 h1 g hg).symm
  · intro o ho
    obtain ⟨g, hg⟩ := hR2 _ ho
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨_, hg, by rw [orbitQuotient_mk_smul, Quotient.out_eq]⟩

theorem exists_finset_orbit_representatives (h : X → M) (T : Finset X) (hT : ∀ x, h x ≠ 0 → ∃ g : G, g • x ∈ T) :
    ∃ R : Finset X, (∀ r1 ∈ R, ∀ r2 ∈ R, ∀ g : G, g • r1 = r2 → r1 = r2) ∧
      (∀ x, h x ≠ 0 → ∃ g : G, g • x ∈ R) := by
  refine ⟨T.image fun t => (Quotient.mk _ t : orbitRel.Quotient G X).out, ?_, ?_⟩
  · intro r1 h1 r2 h2 g hg
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨t1, -, rfl⟩ := h1
    obtain ⟨t2, -, rfl⟩ := h2
    have e := orbitQuotient_mk_smul (G := G) g (Quotient.mk _ t1 : orbitRel.Quotient G X).out
    rw [hg, Quotient.out_eq, Quotient.out_eq] at e
    rw [e]
  · intro x hx
    obtain ⟨g, hg⟩ := hT x hx
    obtain ⟨g', hg'⟩ := exists_smul_eq_orbitQuotient_out (G := G) (g • x)
    refine ⟨g' * g, ?_⟩
    rw [mul_smul, hg']
    exact Finset.mem_image_of_mem _ hg

theorem card_stabilizer_smul₂ (g : G) (x : X) : Nat.card (stabilizer G (g • x)) = Nat.card (stabilizer G x) := by
  refine Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, ?_⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, ?_⟩
      left_inv := fun h => by ext; simp [mul_assoc]
      right_inv := fun h => by ext; simp [mul_assoc] }
  · have := h.2
    rw [mem_stabilizer_iff] at this ⊢
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  · have := h.2
    rw [mem_stabilizer_iff] at this ⊢
    rw [mul_smul, mul_smul, inv_smul_smul, this]

theorem card_stabilizer_subgroup_of_le (S : Subgroup G) (x : X) (hx : stabilizer G x ≤ S) :
    Nat.card (stabilizer S x) = Nat.card (stabilizer G x) := by
  refine Nat.card_congr
    { toFun := fun s => ⟨(s.1 : G), ?_⟩
      invFun := fun h => ⟨⟨h.1, hx h.2⟩, ?_⟩
      left_inv := fun s => rfl
      right_inv := fun h => rfl }
  · exact mem_stabilizer_iff.2 (mem_stabilizer_iff.1 s.2)
  · exact mem_stabilizer_iff.2 (mem_stabilizer_iff.1 h.2)

end
