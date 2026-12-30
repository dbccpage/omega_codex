import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.SubgroupTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {F1 : Subgroup F}

theorem sub_cusps {n m n' : ℕ} {x : Fin n → F} {y1 : Fin m → F1} (hC1 : CuspsOf x F1 y1)
    {U : Subgroup F} (hUF : U ≤ F1) {y : Fin n' → U} (hC : CuspsOf x U y) :
    CuspsOf y1 (U.comap F1.subtype) (fun e => (comapSubtypeMulEquiv hUF).symm (y e)) := by
  refine ⟨fun e => ?_, fun c t => ?_⟩
  · obtain ⟨c, t, ht⟩ := hC.1 e
    obtain ⟨e1, v, hv, he1⟩ := hC1.2 c t
    refine ⟨e1, ⟨v, hv⟩, sub_inf' _ _ ?_⟩
    show Cyc ((y e : U) : F) = Cyc (v * (y1 e1 : F) * v⁻¹) ⊓ U
    rw [ht, ← he1, inf_assoc, inf_eq_right.mpr hUF]
  · obtain ⟨c0, t0, ht0⟩ := hC1.1 c
    obtain ⟨e, v, hv, he⟩ := hC.2 c0 (t * t0)
    refine ⟨e, ⟨v, hUF hv⟩, hv, cyc_inf_comap_subtype_eq _ _ ?_⟩
    show Cyc ((t : F) * (y1 c : F) * (t : F)⁻¹) ⊓ U = Cyc (v * (y e : F) * v⁻¹)
    rw [← he]
    ext d
    simp only [Subgroup.mem_inf]
    rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.mem_cyc_conj_iff (t : F) (y1 c : F) d, ht0, Subgroup.mem_inf,
      show ((t : F) * t0) * x c0 * ((t : F) * t0)⁻¹ = (t : F) * (t0 * x c0 * t0⁻¹) * (t : F)⁻¹ by group,
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.mem_cyc_conj_iff (t : F) (t0 * x c0 * t0⁻¹) d]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, F1.mul_mem (F1.mul_mem (F1.inv_mem t.2) (hUF h3)) t.2⟩, h3⟩

theorem sub_orthB {U : Subgroup F} (hUF : U ≤ F1) {g n : ℕ} {α β : Fin g → U} {y : Fin n → U}
    {d d' : F1} (h : IsCappedOrthogonal p α β y (d : F) (d' : F)) :
    IsCappedOrthogonal p (fun j => (comapSubtypeMulEquiv hUF).symm (α j)) (fun j => (comapSubtypeMulEquiv hUF).symm (β j))
      (fun j => (comapSubtypeMulEquiv hUF).symm (y j)) d d' := by
  classical
  intro l hl hly hdual
  let L : F → ℤ_[p] := fun z => if hz : z ∈ F1 then l ⟨z, hz⟩ else 0
  have hLv : ∀ z : F1, L z = l z := fun z => dif_pos z.2
  have hL : IsHom p U L := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (U : Set F).domRestrict L = fun u : U => l ⟨u, hUF u.2⟩ :=
        funext fun u => hLv ⟨u, hUF u.2⟩
      rw [e]
      exact hl.1.comp_continuous (continuous_subtype_val.subtype_mk _) (fun u => u.2)
    · simp only [L, dif_pos (hUF ha), dif_pos (hUF hb), dif_pos (F1.mul_mem (hUF ha) (hUF hb))]
      exact hl.2 ⟨a, hUF ha⟩ ha ⟨b, hUF hb⟩ hb
  have hLy : ∀ e, L (y e) = 0 := fun e => by
    show L (y e : F) = 0
    rw [hLv ⟨_, hUF (y e).2⟩]; exact hly e
  have hdF : ∀ L'' : F → ℤ_[p], IsHom p U L'' → (∀ e, L'' (y e) = 0) → om p α β L L'' = L'' d := by
    intro L'' hL'' hL''y
    let l'' : F1 → ℤ_[p] := fun w => L'' w
    have hl'' : IsHom p (U.comap F1.subtype) l'' :=
      ⟨hL''.1.comp continuous_subtype_val.continuousOn (fun w hw => hw),
        fun a ha b hb => hL''.2 _ ha _ hb⟩
    have := hdual l'' hl'' (fun e => hL''y e)
    unfold om at this ⊢
    have e1 : ∀ j, L (α j : F) = l ((comapSubtypeMulEquiv hUF).symm (α j)) := fun j => hLv ((comapSubtypeMulEquiv hUF).symm (α j) : F1)
    have e2 : ∀ j, L (β j : F) = l ((comapSubtypeMulEquiv hUF).symm (β j)) := fun j => hLv ((comapSubtypeMulEquiv hUF).symm (β j) : F1)
    simp only [e1, e2]
    exact this
  have := h L hL hLy hdF
  rwa [hLv] at this
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
