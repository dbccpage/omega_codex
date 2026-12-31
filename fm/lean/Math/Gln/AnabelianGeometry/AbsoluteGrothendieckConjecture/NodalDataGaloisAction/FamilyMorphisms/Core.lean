import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.FamilyMorphisms.Groupoid

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k n : ℕ} {S : NodalGraphShape k n} {Γ : Subgroup (padicAbsGaloisGroup p)} {δ : GaloisNodalDatum p Γ S} {ε : ℕ → Qb p}

theorem exists_flag_at_vertex₅ (hS : S.IsStableConnectedWithLeg) (v : Fin (S.r + 1)) : ∃ b : GraphFlag k n, S.vx b = v := by
  by_contra hc
  have h : ∀ b : GraphFlag k n, S.vx b ≠ v := fun b hb => hc ⟨b, hb⟩
  by_cases h0 : v = 0
  · have h1 := hS.2.2 {w : Fin (S.r + 1) | w = v} h0.symm
      (fun e => ⟨fun a => absurd a (h _), fun a => absurd a (h _)⟩) (S.vl ⟨0, hS.1⟩)
    exact h _ h1
  · exact hS.2.2 {w : Fin (S.r + 1) | w ≠ v} (fun a => h0 a.symm) (fun e => ⟨fun _ => h _, fun _ => h _⟩) v rfl

theorem datum_act_mul (hO : δ.IsTwistedLogPoint ε) (s t : Γ) : δ.act (s * t) = (δ.act t).trans (δ.act s) := hO.2.1 s t

theorem datum_act_one (hO : δ.IsTwistedLogPoint ε) : δ.act 1 = Mor.refl δ.X := by
  have h : δ.act 1 = (δ.act 1).trans (δ.act 1) := by rw [← datum_act_mul hO, one_mul]
  calc δ.act 1 = (δ.act 1).trans ((δ.act 1).trans (familyHomInv (δ.act 1))) := by rw [familyHom_trans_familyHomInv, familyHom_trans_refl]
    _ = Mor.refl δ.X := by rw [← familyHom_trans_assoc, ← h, familyHom_trans_familyHomInv]

theorem datum_act_inv (hO : δ.IsTwistedLogPoint ε) (s : Γ) : δ.act s⁻¹ = familyHomInv (δ.act s) := by
  have h : (δ.act s).trans (δ.act s⁻¹) = Mor.refl δ.X := by rw [← datum_act_mul hO, inv_mul_cancel, datum_act_one hO]
  rw [← familyHom_refl_trans (δ.act s⁻¹), ← inv_trans (δ.act s), familyHom_trans_assoc, h, familyHom_trans_refl]

theorem datum_act_flagPerm_mul (hO : δ.IsTwistedLogPoint ε) (s t : Γ) : (δ.act (s * t)).τ = (δ.act t).τ.trans (δ.act s).τ :=
  congrArg Mor.τ (datum_act_mul hO s t)

theorem datum_act_flagPerm_inv (hO : δ.IsTwistedLogPoint ε) (s : Γ) : (δ.act s⁻¹).τ = (δ.act s).τ.symm :=
  congrArg Mor.τ (datum_act_inv hO s)

theorem mem_datum_core_iff {γ : Γ} : γ ∈ δ.core ↔ (δ.act γ).τ = Equiv.refl _ := Iff.rfl

def datumCoreSubgroup (hO : δ.IsTwistedLogPoint ε) : Subgroup Γ where
  carrier := δ.core
  one_mem' := congrArg Mor.τ (datum_act_one hO)
  mul_mem' {s t} hs ht := by
    rw [mem_datum_core_iff] at hs ht ⊢
    rw [datum_act_flagPerm_mul hO, hs, ht]; rfl
  inv_mem' {s} hs := by
    rw [mem_datum_core_iff] at hs ⊢
    rw [datum_act_flagPerm_inv hO, hs]; rfl

theorem mem_datumCoreSubgroup (hO : δ.IsTwistedLogPoint ε) {γ : Γ} : γ ∈ datumCoreSubgroup hO ↔ γ ∈ δ.core := Iff.rfl

theorem familyHom_core_normal (hO : δ.IsTwistedLogPoint ε) : (datumCoreSubgroup hO).Normal := ⟨fun γ hγ s => by
  rw [mem_datumCoreSubgroup, mem_datum_core_iff] at hγ ⊢
  rw [datum_act_flagPerm_mul hO, datum_act_flagPerm_mul hO, datum_act_flagPerm_inv hO, hγ, Equiv.refl_trans, Equiv.symm_trans_self]⟩

theorem core_conj (hO : δ.IsTwistedLogPoint ε) (s γ : Γ) : s * γ * s⁻¹ ∈ δ.core ↔ γ ∈ δ.core :=
  ⟨fun h => (mem_datumCoreSubgroup hO).1 (by simpa [mul_assoc] using (familyHom_core_normal hO).conj_mem _ h s⁻¹),
    fun h => (familyHom_core_normal hO).conj_mem γ h s⟩

theorem datum_act_vertexPerm_apply_of_mem_core (hS : S.IsStableConnectedWithLeg) {γ : Γ} (hγ : γ ∈ δ.core) (v : Fin (S.r + 1)) : (δ.act γ).σ v = v := by
  obtain ⟨b, rfl⟩ := exists_flag_at_vertex₅ hS v
  rw [← (δ.act γ).hvx, mem_datum_core_iff.1 hγ]; rfl

theorem datum_act_vertexPerm_eq_refl_of_mem_core (hS : S.IsStableConnectedWithLeg) {γ : Γ} (hγ : γ ∈ δ.core) : (δ.act γ).σ = Equiv.refl _ :=
  Equiv.ext (datum_act_vertexPerm_apply_of_mem_core hS hγ)

end
end AbsoluteGrothendieck.MarkedExtensionEquivalence
