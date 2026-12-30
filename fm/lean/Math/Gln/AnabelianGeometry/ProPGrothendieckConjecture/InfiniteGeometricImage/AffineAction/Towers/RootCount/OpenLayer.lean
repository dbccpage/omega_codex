import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.LefschetzNumbers

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O V B : Subgroup Y.Q}
theorem exists_open_normal_layer (oV : IsOpen (V : Set Y.Q)) (no : IsNormalIn O V) (st : IsSaturatedLatticePreimage V B) (ne : B ≠ V) (nB : O ≤ Subgroup.normalizer (B : Set Y.Q)) {J : Type} [Finite J] (f : J → Y.Q → Y.Q) (cf : ∀ j, Continuous (f j)) :
    ∃ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) ∧ B ≤ W ∧ W ≤ V ∧ O ≤ Subgroup.normalizer (W : Set Y.Q) ∧ (∃ y₀ ∈ V, y₀ ∉ W) ∧ ∀ j, (∃ y ∈ O, f j y ∈ W) → ∃ y ∈ O, f j y ∈ B := by
  classical
  have bV : B ≤ V := fun y m => ((st y).1 m).1
  have cB : IsClosed (B : Set Y.Q) := by
    have : (B : Set Y.Q) = (V : Set Y.Q) ∩ ⋂ l : {l : Y.Q → ℂ_[p] // IsZeroExtendedHom V l ∧ ∀ b ∈ B, l b = 0}, l.1 ⁻¹' {0} := Set.ext fun y => (st y).trans (and_congr_right fun _ => by simp [Set.mem_iInter])
    rw [this]
    exact (V.isClosed_of_isOpen oV).inter (isClosed_iInter fun l => isClosed_singleton.preimage l.2.1.1)
  have oO := Subgroup.isOpen_mono no.1 oV
  have kO : IsCompact (O : Set Y.Q) := (O.isClosed_of_isOpen oO).isCompact
  obtain ⟨y₀, m₀, n₀⟩ : ∃ y₀ ∈ V, y₀ ∉ B := by_contra fun h => ne (le_antisymm bV fun y m => by_contra fun n => h ⟨y, m, n⟩)
  let K : Set Y.Q := {y₀} ∪ ⋃ j : {j // ¬ ∃ y ∈ O, f j y ∈ B}, f j.1 '' O
  have kK : IsCompact K := isCompact_singleton.union (isCompact_iUnion fun j => kO.image (cf j.1))
  have dK : ∀ k ∈ K, k ∉ B := by
    rintro k (rfl | h)
    · exact n₀
    · obtain ⟨j, y, m, rfl⟩ := Set.mem_iUnion.1 h
      exact fun a => j.2 ⟨y, m, a⟩
  let S : Set Y.Q := (fun z : Y.Q × Y.Q => z.1⁻¹ * z.2) '' ((B : Set Y.Q) ×ˢ K)
  have cS : IsClosed S := ((cB.isCompact.prod kK).image (continuous_fst.inv.mul continuous_snd)).isClosed
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cS.isOpen_compl (show (1 : Y.Q) ∈ Sᶜ from by
    rintro ⟨⟨b, k⟩, ⟨hb, hk⟩, e⟩
    exact dK k hk ((show b = k from inv_mul_eq_one.1 e) ▸ hb))
  have ms : ∀ {n}, n ∈ B ⊔ M.toSubgroup ↔ ∃ b ∈ B, ∃ m ∈ M.toSubgroup, b * m = n := Subgroup.mem_sup_of_normal_right
  have dW : ∀ k ∈ K, k ∉ B ⊔ M.toSubgroup := fun k hk a => by
    obtain ⟨b, hb, m, hm, rfl⟩ := ms.1 a
    exact hM hm ⟨(b, b * m), ⟨hb, hk⟩, by simp⟩
  have key : ∀ y ∈ O, ∀ n ∈ V ⊓ (B ⊔ M.toSubgroup), y * n * y⁻¹ ∈ V ⊓ (B ⊔ M.toSubgroup) := fun y hy n hn => by
    obtain ⟨b, hb, m, hm, rfl⟩ := ms.1 hn.2
    exact ⟨(no.2 hy _).1 hn.1, by
      rw [show y * (b * m) * y⁻¹ = y * b * y⁻¹ * (y * m * y⁻¹) by group]
      exact Subgroup.mul_mem_sup ((nB hy b).1 hb) ((inferInstance : M.toSubgroup.Normal).conj_mem m hm y)⟩
  refine ⟨V ⊓ (B ⊔ M.toSubgroup), ?_, le_inf bV le_sup_left, inf_le_left, fun y hy n => ⟨key y hy n, fun h => by simpa [mul_assoc] using key y⁻¹ (inv_mem hy) _ h⟩, ⟨y₀, m₀, fun a => dW y₀ (Or.inl rfl) a.2⟩,
    fun j ⟨y, m, a⟩ => by_contra fun h => dW _ (Or.inr (Set.mem_iUnion.2 ⟨⟨j, h⟩, y, m, rfl⟩)) a.2⟩
  rw [Subgroup.coe_inf]
  exact oV.inter (Subgroup.isOpen_mono le_sup_right M.isOpen)
end ProPGrothendieck.SO.A.B
