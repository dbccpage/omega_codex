import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RankOne
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem rot_pow {σ : AbsGaloisRat} (hσ : σ ∈ Gal D.F) (hω : A.ω σ = 1) (hc : A.cc σ = 1) (k : ℕ) :
    A.ω (σ ^ k) = 1 ∧ A.cc (σ ^ k) = k := by
  induction k with
  | zero =>
    refine ⟨?_, by rw [pow_zero, cc_one]; simp⟩
    have h := A.ωmul 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at h
    rcases A.ωpm 1 with h1 | h1
    · rw [pow_zero]; exact h1
    · rw [h1] at h; norm_num at h
  | succ k ih =>
    rw [pow_succ, A.ωmul _ (pow_mem hσ k) _ hσ, A.cocyc _ (pow_mem hσ k) _ hσ, ih.1, ih.2, hω, hc]
    simp

theorem cc_sub_eq {x y : AbsGaloisRat} (hx : x ∈ Gal D.F) (hy : y ∈ Gal D.F) : A.cc (x⁻¹ * y) = 0 ↔ A.cc x = A.cc y := by
  rw [cc_inv_mul A hx hy]
  constructor
  · intro h; exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (ω_unit A _))).symm
  · intro h; rw [h, sub_self, mul_zero]

theorem exists_coset {K : Fld} (hMid : A.Rot K) (x : Fin B.p) :
    ∃ s ∈ Gal K, (A.t x)⁻¹ * s ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨hk, σ, hσK, hc, hω⟩ := hMid
  have hσF : σ ∈ Gal D.F := gal_anti ((F_le_kF (D := D)).trans hk) hσK
  set s := σ ^ (A.cc (A.t x)).val
  have hs : A.cc s = A.cc (A.t x) := by rw [(rot_pow A hσF hω hc _).2, ZMod.natCast_zmod_val]
  have hsK : s ∈ Gal K := pow_mem hσK _
  refine ⟨s, hsK, mem_gal_sup.2 ⟨mul_mem (inv_mem (t_mem_gal_kF A x)) (gal_anti hk hsK), (mem_M A).2
    ⟨mul_mem (inv_mem (t_mem_F A x)) (gal_anti ((F_le_kF (D := D)).trans hk) hsK), ?_⟩⟩⟩
  exact (cc_sub_eq A (t_mem_F A x) (gal_anti ((F_le_kF (D := D)).trans hk) hsK)).2 hs.symm

theorem relIndex_p {K : Fld} (hMid : A.Rot K) : (Gal (K ⊔ A.M)).relIndex (Gal K) = B.p := by
  obtain ⟨hk, σ, hσK, hc, hω⟩ := hMid
  have hKF : ∀ y ∈ Gal K, y ∈ Gal D.F := fun y hy => gal_anti ((F_le_kF (D := D)).trans hk) hy
  set Hs := (Gal (K ⊔ A.M)).subgroupOf (Gal K)
  have key : ∀ x y : Gal K, x⁻¹ * y ∈ Hs ↔ A.cc x = A.cc y := by
    intro x y
    rw [Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mem_gal_sup, mem_M A, ← cc_sub_eq A (hKF x x.2) (hKF y y.2)]
    exact ⟨fun h => h.2.2, fun h => ⟨mul_mem (inv_mem x.2) y.2, mul_mem (inv_mem (hKF x x.2)) (hKF y y.2), h⟩⟩
  let f : Gal K ⧸ Hs → ZMod B.p := Quotient.lift (fun x : Gal K => A.cc x) (fun x y hxy => by
    exact (key x y).1 (QuotientGroup.leftRel_apply.1 hxy))
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientGroup.induction_on with | H x => ?_
      induction b using QuotientGroup.induction_on with | H y => ?_
      exact QuotientGroup.eq.2 ((key x y).2 hab)
    · intro z
      refine ⟨QuotientGroup.mk ⟨σ ^ z.val, pow_mem hσK _⟩, ?_⟩
      show A.cc (σ ^ z.val) = z
      rw [(rot_pow A (hKF σ hσK) hω hc _).2, ZMod.natCast_zmod_val]
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, ZMod.card]

end ArtinGaloisProofs.LocalInductionOfCharacter
