import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Submodule Module

section
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] {G : Type} [Group G]

def coinvariantsKer (ρ : G →* Module.End k V) (H : Subgroup G) : Submodule k V :=
  span k {x : V | ∃ h ∈ H, ∃ v : V, x = ρ h v - v}

theorem sub_mem_coinvariantsKer (ρ : G →* Module.End k V) {H : Subgroup G} {h : G} (hh : h ∈ H) (v : V) :
    ρ h v - v ∈ coinvariantsKer ρ H := subset_span ⟨h, hh, v, rfl⟩

theorem coinvariantsKer_le (ρ : G →* Module.End k V) {H : Subgroup G} {U : Submodule k V}
    (hU : ∀ h ∈ H, ∀ v : V, ρ h v - v ∈ U) : coinvariantsKer ρ H ≤ U :=
  span_le.2 (by rintro _ ⟨h, hh, v, rfl⟩; exact hU h hh v)

@[reducible] def annihilatorMulAction (ρ : G →* Module.End k V) (H : Subgroup G) (U : Submodule k V)
    (hU : ∀ h ∈ H, ∀ u ∈ U, ρ h u ∈ U) : MulAction H U.dualAnnihilator where
  smul h φ := ⟨φ.1 ∘ₗ ρ (h : G)⁻¹, (mem_dualAnnihilator _).2 fun u hu =>
    (mem_dualAnnihilator _).1 φ.2 _ (hU _ (H.inv_mem h.2) u hu)⟩
  one_smul φ := Subtype.ext (LinearMap.ext fun v => by
    change φ.1 (ρ ((1 : H) : G)⁻¹ v) = φ.1 v
    simp)
  mul_smul a b φ := Subtype.ext (LinearMap.ext fun v => by
    change φ.1 (ρ ((a * b : H) : G)⁻¹ v) = φ.1 (ρ (b : G)⁻¹ (ρ (a : G)⁻¹ v))
    simp)
end

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  {G : Type} [Group G]

theorem eq_top_of_J_sup_eq_top (ρ : G →* Module.End (ZMod p) V) (H : Subgroup G) {e : ℕ} (he : ∀ g : G, ρ (g ^ p ^ e) = 1)
    (U : Submodule (ZMod p) V) (hU : ∀ h ∈ H, ∀ u ∈ U, ρ h u ∈ U) (hJ : coinvariantsKer ρ H ⊔ U = ⊤) : U = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
  letI := annihilatorMulAction ρ H U hU
  have hs : ∀ (h : H) (φ : U.dualAnnihilator) (v : V), (h • φ).1 v = φ.1 (ρ (h : G)⁻¹ v) := fun _ _ _ => rfl
  haveI : Finite U.dualAnnihilator := Module.finite_of_finite (ZMod p)
  haveI : Nontrivial U.dualAnnihilator :=
    ⟨⟨⟨f, (mem_dualAnnihilator _).2 fun u hu => hf hu⟩, 0, fun h => hf0 (congrArg Subtype.val h)⟩⟩
  have hP : IsPGroup p (MulAction.toPermHom H U.dualAnnihilator).range := by
    rintro ⟨_, h, rfl⟩
    refine ⟨e, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, ← map_pow]
    refine Equiv.ext fun φ => Subtype.ext (LinearMap.ext fun v => ?_)
    change φ.1 (ρ ((h ^ p ^ e : H) : G)⁻¹ v) = φ.1 v
    rw [Subgroup.coe_pow, ← inv_pow, he]
    rfl
  have hd : p ∣ Nat.card U.dualAnnihilator := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p Module.finrank_pos.ne'
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd
    (a := (0 : U.dualAnnihilator)) (by rintro ⟨_, h, rfl⟩; exact Subtype.ext (LinearMap.ext fun v => rfl))
  refine hb0 (Subtype.ext (LinearMap.ker_eq_top.1 ?_).symm)
  rw [eq_top_iff, ← hJ]
  refine sup_le (coinvariantsKer_le ρ fun h hh v => ?_) fun u hu => (mem_dualAnnihilator _).1 b.2 u hu
  have h1 : (⟨h⁻¹, H.inv_mem hh⟩ : H) • b = b := hb ⟨_, ⟨h⁻¹, H.inv_mem hh⟩, rfl⟩
  have h2 := hs ⟨h⁻¹, H.inv_mem hh⟩ b v
  rw [h1, inv_inv] at h2
  rw [LinearMap.mem_ker, map_sub, ← h2, sub_self]

theorem finrank_le_relIndex_mul_finrank_coinvariants (ρ : G →* Module.End (ZMod p) V) (Z H : Subgroup G) {e : ℕ} (he : ∀ g : G, ρ (g ^ p ^ e) = 1)
    (hZ : ∀ z ∈ Z, ρ z = 1) (hi : Z.relIndex H ≠ 0) :
    finrank (ZMod p) V ≤ Z.relIndex H * finrank (ZMod p) (V ⧸ coinvariantsKer ρ H) := by
  classical
  haveI : Finite (H ⧸ Z.subgroupOf H) := Nat.finite_of_card_ne_zero hi
  letI := Fintype.ofFinite (H ⧸ Z.subgroupOf H)
  let b := Module.finBasis (ZMod p) (V ⧸ coinvariantsKer ρ H)
  choose v hv using fun i : Fin (finrank (ZMod p) (V ⧸ coinvariantsKer ρ H)) => (coinvariantsKer ρ H).mkQ_surjective (b i)
  let s : (H ⧸ Z.subgroupOf H) × Fin (finrank (ZMod p) (V ⧸ coinvariantsKer ρ H)) → V := fun x => ρ (x.1.out : H) (v x.2)
  have hg : ∀ (g : H) (i : Fin (finrank (ZMod p) (V ⧸ coinvariantsKer ρ H))), ρ g (v i) ∈ span (ZMod p) (Set.range s) := by
    intro g i
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Z.subgroupOf H) g
    refine subset_span ⟨(QuotientGroup.mk g, i), ?_⟩
    have h1 : ρ ((z : H) : G) = 1 := hZ _ z.2
    simp only [s, hz, Subgroup.coe_mul, map_mul, h1, mul_one]
  have htop : span (ZMod p) (Set.range s) = ⊤ := by
    refine eq_top_of_J_sup_eq_top ρ H he _ (fun h hh u hu => ?_) ?_
    · have h1 : (span (ZMod p) (Set.range s)).map (ρ h) ≤ span (ZMod p) (Set.range s) := by
        rw [map_span_le]
        rintro _ ⟨x, rfl⟩
        have h2 := hg (⟨h, hh⟩ * x.1.out) x.2
        rw [Subgroup.coe_mul, map_mul] at h2
        exact h2
      exact h1 (mem_map_of_mem hu)
    · rw [← map_mkQ_eq_top, eq_top_iff, ← b.span_eq, span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨v i, ?_, hv i⟩
      simpa using hg 1 i
  have h3 := finrank_range_le_card (R := ZMod p) s
  rw [Set.finrank, htop, finrank_top, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h3
  exact h3

end AbsoluteGrothendieck.SurfaceGroupFreeCover
