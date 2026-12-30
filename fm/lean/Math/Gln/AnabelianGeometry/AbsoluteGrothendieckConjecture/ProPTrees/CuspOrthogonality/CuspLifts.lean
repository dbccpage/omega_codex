import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CuspOrthogonality.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def sd_S (H N : Subgroup D) [N.Normal] (z : D) (o : CuspCosetSpace N z) : Prop := ∃ h ∈ H, o = cuspCosetPoint N z h

theorem sd_S_smul (H N : Subgroup D) [N.Normal] (z : D) {g : D} (hg : g ∈ H) (o : CuspCosetSpace N z) :
    sd_S H N z (((g : D) : D ⧸ N) • o) ↔ sd_S H N z o := by
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, ?_⟩
    have := congrArg (HSMul.hSMul ((g⁻¹ : D) : D ⧸ N)) he
    rw [smul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul,
      smul_cuspCosetPoint] at this
    exact this
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g * h, H.mul_mem hg hh, smul_cuspCosetPoint N z g h⟩

theorem sd_S_pt (H N : Subgroup D) [N.Normal] (z : D) (hNH : N ≤ H) (hz : z ∈ H) (g : D) :
    sd_S H N z (cuspCosetPoint N z g) ↔ g ∈ H := by
  constructor
  · rintro ⟨h, hh, he⟩
    simp only [cuspCosetPoint] at he
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
    have h1 : ((z ^ m : D) : D ⧸ N) = ((g⁻¹ * h : D) : D ⧸ N) := by
      rw [QuotientGroup.mk_zpow, hm, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have h2 : (z ^ m)⁻¹ * (g⁻¹ * h) ∈ N := QuotientGroup.eq.mp h1
    have h3 : g = h * ((z ^ m)⁻¹ * (g⁻¹ * h))⁻¹ * (z ^ m)⁻¹ := by group
    rw [h3]
    exact H.mul_mem (H.mul_mem hh (H.inv_mem (hNH h2))) (H.inv_mem (H.zpow_mem hz m))
  · intro hg; exact ⟨g, hg, rfl⟩

open scoped Classical in
def sd_Ps (H N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (Dd : D → CuspCosetSpace N z → ZMod (p ^ k))
    [Fintype (CuspCosetSpace N z)] (u : D) : ZMod (p ^ k) :=
  ∑ o, if sd_S H N z o then Dd u o else 0

section
variable (H N : Subgroup D) [N.Normal] (z : D) (k : ℕ) (Dd : D → CuspCosetSpace N z → ZMod (p ^ k))
  [Fintype (CuspCosetSpace N z)]

theorem sd_Ps_mul (hc : IsCosetCocycle p N z k Dd) {u : D} (hu : u ∈ H) (u' : D) :
    sd_Ps p H N z k Dd (u * u') = sd_Ps p H N z k Dd u + sd_Ps p H N z k Dd u' := by
  classical
  unfold sd_Ps
  have h2 := sum_ite_smul (((u : D) : D ⧸ N)) (sd_S H N z) (sd_S H N z)
    (fun o => sd_S_smul H N z hu o) (Dd u')
  rw [← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [hc u u' o]
  split_ifs <;> simp

theorem sd_Ps_pow (hc : IsCosetCocycle p N z k Dd) {u : D} (hu : u ∈ H) (m : ℕ) :
    sd_Ps p H N z k Dd (u ^ m) = m * sd_Ps p H N z k Dd u := by
  induction m with
  | zero => simp [sd_Ps, cosetCocycle_one p N z k Dd hc]
  | succ m ih =>
    rw [pow_succ, sd_Ps_mul p H N z k Dd hc (H.pow_mem hu m), ih]
    push_cast; ring

open scoped Classical in
theorem sd_Ps_del (q : D ⧸ N) :
    (∑ o, if sd_S H N z o then basePointIndicator p N z k (q⁻¹ • o) else 0) =
      if sd_S H N z (q • cuspCosetPoint N z 1) then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (q • cuspCosetPoint N z 1)]
  · unfold basePointIndicator
    rw [inv_smul_smul]
    split_ifs <;> simp_all
  · intro o _ ho
    unfold basePointIndicator
    have : q⁻¹ • o ≠ cuspCosetPoint N z 1 := fun h => ho (by rw [← h, smul_inv_smul])
    split_ifs <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

open scoped Classical in
theorem exists_cocycleOrbitSum_not_dvd (W : Subgroup D) (hW : W.Normal) (hWH : W ≤ H) (e : ℕ) (hek : e < k) (u : ZMod (p ^ k))
    (hu : u = 1 ∨ u = -1) {w : D} (hs : sd_Ps p H N z k Dd w = (p : ZMod (p ^ k)) ^ e * u) :
    ∃ g, ¬ ∃ y, cocycleOrbitSum p W N z k Dd g w = (p : ZMod (p ^ k)) ^ (e + 1) * y := by
  classical
  by_contra hcon
  push Not at hcon
  choose y hy using hcon
  let S := cosetOrbitSetoid W N z
  let ν : CuspCosetSpace N z → Quotient S := Quotient.mk S
  let f : CuspCosetSpace N z → ZMod (p ^ k) := fun o => if sd_S H N z o then Dd w o else 0
  have hsplit := (Finset.sum_fiberwise Finset.univ ν f).symm
  have hξ : ∀ ξ : Quotient S, ∃ Y, ∑ o ∈ Finset.univ.filter (fun o => ν o = ξ), f o =
      (p : ZMod (p ^ k)) ^ (e + 1) * Y := by
    intro ξ
    obtain ⟨g, hg⟩ := cuspCosetPoint_surj N z ξ.out
    have hiff : ∀ o, ν o = ξ ↔ MemCosetOrbit W N z g o := by
      intro o
      rw [memCosetOrbit_iff, ← hg]
      constructor
      · intro h
        have h1 : ν o = ν ξ.out := h.trans (Quotient.out_eq ξ).symm
        exact S.symm (Quotient.exact h1)
      · intro h
        exact (Quotient.sound (S.symm h)).trans (Quotient.out_eq ξ)
    rw [Finset.sum_filter]
    by_cases hSg : sd_S H N z (cuspCosetPoint N z g)
    · refine ⟨y g, ?_⟩
      rw [← hy g]
      unfold cocycleOrbitSum
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : MemCosetOrbit W N z g o
      · rw [if_pos ((hiff o).mpr ho), if_pos ho]
        obtain ⟨w0, hw0, rfl⟩ := ho
        have : sd_S H N z (cuspCosetPoint N z (w0 * g)) := by
          rw [← smul_cuspCosetPoint]; exact (sd_S_smul H N z (hWH hw0) _).mpr hSg
        simp only [f, if_pos this]
      · rw [if_neg (fun h => ho ((hiff o).mp h)), if_neg ho]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      refine Finset.sum_eq_zero fun o _ => ?_
      by_cases ho : ν o = ξ
      · rw [if_pos ho]
        obtain ⟨w0, hw0, rfl⟩ := (hiff o).mp ho
        have : ¬ sd_S H N z (cuspCosetPoint N z (w0 * g)) := by
          rw [← smul_cuspCosetPoint, sd_S_smul H N z (hWH hw0)]; exact hSg
        simp only [f, if_neg this]
      · rw [if_neg ho]
  choose Y hY using hξ
  rw [Finset.sum_congr rfl (fun ξ _ => hY ξ), ← Finset.mul_sum] at hsplit
  have hs' : ∑ o, f o = (p : ZMod (p ^ k)) ^ e * u := hs
  rw [hsplit] at hs'
  exact zmod_pow_mul_sign_ne_pow_succ_mul p hek u _ hu hs'.symm

end
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
