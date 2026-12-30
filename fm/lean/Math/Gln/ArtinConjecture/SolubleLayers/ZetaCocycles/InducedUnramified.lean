import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
noncomputable section
namespace ArtinSoluble.Z.Ind
open Polynomial Filter Function PartialLFunctionIdentity
variable {p : ℕ} [Fact p.Prime] {B : Base p} {G G₁ : Subgroup GQ} {ψ : GQ → ℂ_[p]} {π α : Form} {v : QPlace}

theorem resDeg_le [G₁.FiniteIndex] (le : G₁ ≤ G) (v) : resDeg G₁ v / resDeg G v ≤ G₁.relIndex (v.D ⊓ G) ∧
    (G₁.relIndex (v.D ⊓ G) ≤ resDeg G₁ v / resDeg G v → v.I ⊓ G ≤ G₁) := by
  have e : resDeg G₁ v / resDeg G v ≤ (v.D ⊓ G₁ ⊔ v.I).relIndex (v.D ⊓ G ⊔ v.I) := Nat.div_le_of_le_mul
    ((mul_comm _ _).trans (Subgroup.relIndex_mul_relIndex _ _ _ (by gcongr) (sup_le inf_le_left v.I_le_D))).ge
  let F : ↥(v.D ⊓ G) ⧸ G₁.subgroupOf _ → ↥(v.D ⊓ G ⊔ v.I) ⧸ (v.D ⊓ G₁ ⊔ v.I).subgroupOf _ := Quotient.map' (Subgroup.inclusion le_sup_left)
    fun a b h => by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h ⊢
      exact Subgroup.mem_sup_left ⟨(a⁻¹ * b).2.1, h⟩
  have s : Surjective F := QuotientGroup.mk_surjective.forall.2 fun x => by
    have d : x.1 ∈ v.D := sup_le inf_le_left v.I_le_D x.2
    obtain ⟨i, m, h⟩ := (mem_inf_sup v.I_le_D (fun _ a _ b => v.conj_mem_I a b) d).1 x.2
    exact ⟨QuotientGroup.mk ⟨x * i, v.D.mul_mem d (v.I_le_D m), h⟩,
      (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_right (by simpa using m)))).symm⟩
  refine ⟨e.trans (Nat.card_le_card_of_surjective F s), fun h i m => ?_⟩
  have : F (QuotientGroup.mk 1) = F (QuotientGroup.mk ⟨i, v.I_le_D m.1, m.2⟩) :=
    QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_right (show 1⁻¹ * i ∈ v.I by simpa using m.1)))
  simpa using show 1⁻¹ * i ∈ G₁ from Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ((s.bijective_of_nat_card_le (h.trans e)).1 this))

theorem sum_le [G₁.FiniteIndex] {s : Finset QPlace} (h : ∀ w ∈ s, ∃ g ∈ G, g • v = w) (inj : ∀ a ∈ s, ∀ b ∈ s, ∀ g ∈ G₁, g • a = b → a = b) :
    ∑ w ∈ s, G₁.relIndex (w.D ⊓ G) ≤ G₁.relIndex G := by
  have : ∀ w : s, ∃ g : G, g.1 • w.1 = v := fun w => let ⟨g, m, e⟩ := h w w.2; ⟨⟨g, m⟩⁻¹, inv_smul_eq_iff.2 e.symm⟩
  choose g e using this
  rw [← Finset.sum_coe_sort]
  refine Nat.card_sigma.ge.trans (Nat.card_le_card_of_injective (fun x : Σ w : s, ↥(w.1.D ⊓ G) ⧸ G₁.subgroupOf _ =>
    QuotientGroup.mk (s := G₁.subgroupOf G) (g x.1 * Subgroup.inclusion inf_le_right x.2.out)) ?_)
  rintro ⟨i, a⟩ ⟨j, b⟩ q
  have k : ((g i).1 * a.out.1)⁻¹ * (g j * b.out.1) ∈ G₁ := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 q)
  obtain rfl : j = i := Subtype.ext (inj _ j.2 _ i.2 _ k (by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, QPlace.mem_D.1 a.out.2.1, QPlace.mem_D.1 b.out.2.1, e, e]))
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b,
    (QuotientGroup.eq (a := a.out) (b := b.out)).2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using k)]

theorem finiteIndex (α : Form) : α.G.FiniteIndex :=
  have := α.G.quotient_finite_of_isOpen (PadicHeckeCharacter.open_grp (K := α.K)); α.G.finiteIndex_of_finite_quotient

theorem exists_wt (a : α.IsPadicAvatar B.ι ψ) : ∃ w : GQ → ℤ, ∀ g, α.wt g = {w g} :=
  Classical.skolem.1 fun g => Finset.card_eq_one.1 ((card_wt α g).trans a.rank)

theorem alg_mul_right {k} (h : C.IsAlg B G ψ k) (g a) (m : a ∈ G) : k (g * a) = k g := by
  obtain ⟨α, rfl, -, w⟩ := h
  simpa [w] using wt_mul g m

end ArtinSoluble.Z.Ind
