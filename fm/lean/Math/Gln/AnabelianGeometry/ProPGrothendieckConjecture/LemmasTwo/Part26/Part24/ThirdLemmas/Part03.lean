import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
theorem q3_avg {A P L : Type} [Group A] [Finite A] [Mul P] [TopologicalSpace P] [CommGroup L] (co : (Nat.card L).Coprime (Nat.card A)) (c : A → P → L) (K : P → L →* L) (S : A → L →* L)
    (r : A → P → P) (hc : ∀ a y z, c a (y * z) = K z (c a y) * c a z) (he : ∀ b a y, c (b * a) y = c b y * S b (c a (r b y))) (lc : ∀ a, IsLocallyConstant (c a)) :
    ∃ d : P → L, IsLocallyConstant d ∧ (∀ y z, d (y * z) = K z (d y) * d z) ∧ ∀ b y, d y = c b y * S b (d (r b y)) := by
  classical
  have := Fintype.ofFinite A
  have lC : IsLocallyConstant fun y => ∏ a, c a y := by
    have : ∀ s : Finset A, IsLocallyConstant fun y => ∏ a ∈ s, c a y := fun s => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const (1 : L)
      | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (lc a).mul ih
    exact this _
  have pw : ∀ x : L, ((powCoprime co).symm x) ^ Nat.card A = x := fun x => (powCoprime co).apply_symm_apply x
  refine ⟨fun y => (powCoprime co).symm (∏ a, c a y), lC.comp _, fun y z => (powCoprime co).injective ?_, fun b y => (powCoprime co).injective ?_⟩
  · show (_ : L) ^ Nat.card A = (_ : L) ^ Nat.card A
    rw [pw, mul_pow, ← map_pow, pw, pw, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => hc a y z
  · show (_ : L) ^ Nat.card A = (_ : L) ^ Nat.card A
    rw [pw, mul_pow, ← map_pow, pw, map_prod, ← Equiv.prod_comp (Equiv.mulLeft b), Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => he b a y
theorem q3_holds : Q3 := by
  intro P G A _ _ _ _ _ ρ σ L _ ψ nL ab co lψ h
  have cm : ∀ x y : L, x * y = y * x := fun x y => Subtype.ext (Subgroup.mem_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 ab y.2) x x.2)
  let _ : CommGroup L := { (inferInstance : Group L) with mul_comm := cm }
  have ri : ∀ a y, ρ a (ρ a⁻¹ y) = y := fun a y => by rw [map_inv]; exact MulAut.apply_inv_self _ _ _
  let c : A → P → L := fun a y => ⟨(ψ y)⁻¹ * σ a (ψ (ρ a⁻¹ y)), by have := (h a).2.2 (ρ a⁻¹ y); rwa [ri] at this⟩
  let K : P → L →* L := fun z => (MulAut.conjNormal (ψ z)⁻¹ : MulAut L).toMonoidHom
  let S : A → L →* L := fun a => ((σ a).toMonoidHom.comp L.subtype).codRestrict L fun z => (h a).2.1 z z.2
  obtain ⟨d, ld, d1, d2⟩ := q3_avg co.symm c K S (fun a y => ρ a⁻¹ y)
    (fun a y z => Subtype.ext (by simp [c, K, mul_assoc]))
    (fun b a y => Subtype.ext (by simp [c, S, mul_assoc]))
    (fun a => IsLocallyConstant.desc _ Subtype.val (lψ.inv.mul ((lψ.comp_continuous (h a⁻¹).1).comp (σ a))) Subtype.val_injective)
  refine ⟨MonoidHom.mk' (fun y => ψ y * d y) fun y z => by rw [d1, map_mul]; simp [K, mul_assoc], lψ.mul (ld.comp Subtype.val), fun y => ⟨?_, fun a => ?_⟩⟩
  · show (ψ y)⁻¹ * (ψ y * d y) ∈ L
    rw [inv_mul_cancel_left]; exact (d y).2
  · show ψ (ρ a y) * (d (ρ a y) : G) = σ a (ψ y * d y)
    rw [d2 a (ρ a y)]
    simp [c, S, mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
