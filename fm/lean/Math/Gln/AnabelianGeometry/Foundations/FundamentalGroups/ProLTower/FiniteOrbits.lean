import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CountAtEveryPlace

noncomputable section

namespace PadicSections
namespace G
namespace CompositumOrbitFinite

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat Polynomial

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem charCl : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem kSet_pow {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (n : ℕ) : c ^ p ^ n ∈ HE.kSet (K := K) p := by
  obtain ⟨m, hm, h⟩ := hc
  exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem kSet_of_map (g : HE.GK K) {c : HE.Cl K} (hc : g c ∈ HE.kSet (K := K) p) : c ∈ HE.kSet (K := K) p := by
  obtain ⟨m, hm, h⟩ := hc
  exact ⟨m, hm, g.injective (by rw [map_pow, h])⟩

def frobeniusPowHom (n : ℕ) : HE.Cl K →+* HE.Cl K :=
  haveI := charCl (K := K) (p := p)
  { toFun := fun x => x ^ p ^ n
    map_one' := one_pow _
    map_mul' := fun x y => mul_pow x y _
    map_zero' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
    map_add' := fun x y => add_pow_char_pow x y p n }

theorem frobenius_on_constantField (g : HE.GK K) (n : ℕ) (hg : ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) :
    ∀ c ∈ kF (K := K) p, g c = c ^ p ^ n := by
  intro c hc
  have h : kF (K := K) p ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (frobeniusPowHom (K := K) (p := p) n) := by
    rw [kF, Subfield.closure_le]
    intro y hy; exact hg y hy
  exact h hc

variable (X : Cv K)

theorem map_mem_compositum (g : HE.GK K) (hgX : g ∈ X.G) (hk : ∀ c ∈ HE.kSet (K := K) p, g c ∈ HE.kSet (K := K) p) :
    ∀ x ∈ CompositumWithConstants₂ p X.F, g x ∈ CompositumWithConstants₂ p X.F := by
  intro x hx
  have h : CompositumWithConstants₂ p X.F ≤ (CompositumWithConstants₂ p X.F).comap (g : HE.Cl K →+* HE.Cl K) := by
    rw [CompositumWithConstants₂, Subfield.closure_le]
    rintro y (hy | hy)
    · show g y ∈ CompositumWithConstants₂ p X.F
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hgX y hy]
      exact Subfield.subset_closure (Or.inl hy)
    · exact Subfield.subset_closure (Or.inr (hk y hy))
  exact h hx

theorem pres (g : HE.GK K) (hgX : g ∈ X.G) (n : ℕ) (hg : ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) :
    ∀ x ∈ CompositumWithConstants₂ p X.F, g x ∈ CompositumWithConstants₂ p X.F ∧ g⁻¹ x ∈ CompositumWithConstants₂ p X.F := by
  intro x hx
  refine ⟨map_mem_compositum X g hgX (fun c hc => by rw [hg c hc]; exact kSet_pow hc n) x hx,
    map_mem_compositum X g⁻¹ (X.G.inv_mem hgX) (fun c hc => kSet_of_map g ?_) x hx⟩
  change g (g.symm c) ∈ _
  rw [AlgEquiv.apply_symm_apply]; exact hc

def finiteOrbitSubfield₃ (g : HE.GK K) : Subfield (HE.Cl K) where
  carrier := {x | {y | ∃ m : ℕ, (g ^ m) x = y}.Finite}
  zero_mem' := (Set.finite_singleton 0).subset (by rintro y ⟨m, rfl⟩; simp)
  one_mem' := (Set.finite_singleton 1).subset (by rintro y ⟨m, rfl⟩; simp)
  add_mem' := fun {a b} ha hb => (ha.image2 (· + ·) hb).subset (by
    rintro y ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, (map_add _ a b).symm⟩)
  mul_mem' := fun {a b} ha hb => (ha.image2 (· * ·) hb).subset (by
    rintro y ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, (map_mul _ a b).symm⟩)
  neg_mem' := fun {a} ha => (ha.image (- ·)).subset (by
    rintro y ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, (map_neg _ a).symm⟩)
  inv_mem' := fun a ha => (ha.image (·⁻¹)).subset (by
    rintro y ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, (map_inv₀ _ a).symm⟩)

theorem orb_fin (g : HE.GK K) (hgX : g ∈ X.G) : ∀ x ∈ CompositumWithConstants₂ p X.F, {y | ∃ m : ℕ, (g ^ m) x = y}.Finite := by
  classical
  intro x hx
  have h : CompositumWithConstants₂ p X.F ≤ finiteOrbitSubfield₃ g := by
    rw [CompositumWithConstants₂, Subfield.closure_le]
    rintro y (hy | hy)
    · refine (Set.finite_singleton y).subset ?_
      rintro z ⟨m, rfl⟩
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (X.G.pow_mem hgX m) y hy
    · obtain ⟨N, hN, hyN⟩ := hy
      have hq : (Polynomial.X ^ p ^ N - Polynomial.X : (HE.Cl K)[X]) ≠ 0 :=
        FiniteField.X_pow_card_pow_sub_X_ne_zero (HE.Cl K) (Nat.one_le_iff_ne_zero.1 hN) hp.out.one_lt
      refine (((Polynomial.X ^ p ^ N - Polynomial.X : (HE.Cl K)[X]).roots.toFinset : Set (HE.Cl K)).toFinite).subset ?_
      rintro z ⟨m, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot, eval_sub, eval_pow, eval_X,
        ← map_pow, hyN, sub_self]
  exact h hx

end CompositumOrbitFinite
end G
end PadicSections
