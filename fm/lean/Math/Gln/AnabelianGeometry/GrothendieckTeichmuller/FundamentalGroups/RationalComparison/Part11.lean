import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalComparison.Part12
noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
theorem uniformizationLemma17_holds : UniformizationLemma17 := by
  intro l e0 n1 ry wk jk ka jn m B f K J _ _ _ a z0 U hz
  obtain ⟨U', hU⟩ := k_pre B U
  obtain ⟨-, k2⟩ := eq_one_of_commute_and_conj_mem_Gr ry f.toEl a
  have hΨ : ∀ z, (a.Ψ z).1.1 = z.1.1.1.1 := fun z => by rw [(a.h z).2.2.2]; exact ((a.h z).2.2.1 _).1.trans z.2.1
  filter_upwards [ka f.toEl K J a, jn f.toEl K J a] with q b1 b2 hq
  filter_upwards [b1 hq, b2 hq, eventually_gt_atTop (2 * (3 * q * a.n) * U'.toSubgroup.index)] with q' b1 b2 b3 hq'
  obtain ⟨κ, x, hat, i1', i2, hx, hG⟩ := b1 hq'
  refine ⟨κ x, hat, fun c c1 c2 p hp r hr => ?_⟩
  have back : ∀ g ∈ f.FibreMapGraph _ (a.ψ z0), (f.pr a.χ a.Ψ p)⁻¹ * g * f.pr a.χ a.Ψ p ∈ f.FibreMapGraph _ (a.ψ (κ x)) := fun g hg => by
    have := k2 _ _ _ (P.inv hp) g hg
    rwa [pr_map_inv, inv_inv] at this
  have h1 := back r hr
  rw [← hG] at h1
  obtain ⟨s, hs, e⟩ := h1
  obtain ⟨γ, y, y1, y2, hy⟩ := wk f.toEl _ J _ _ _ q' x U' (Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) a.den.1.1) i1' i2 hq' b3 hx s hs
  rw [ContinuousMap.comp_apply, (a.h _).2.1] at y1
  have dq : ∀ (c : ℤ) (n : ℕ) k, ∃ t : ℚ, dg (2 * c / n) k = t := fun c n k => ⟨2 * c / n, by fin_cases k <;> simp [dg]⟩
  have hN := jk m B f _ J (κ x).1.2 (a.Ψ (κ x)) c _ (fun i k => by
      have : ∃ c : ℤ, (κ x).1.2.1.2 i = dg (2 * c / (3 * q * q' : ℕ)) := by
        cases i with
        | none => simpa [hat.2.2] using exists_add_smul_dg_eq_dg (n := a.n) hq.pos hq'.pos (α := 1) (β := 0) ⟨a.n, by simp⟩ ⟨0, by simp⟩
        | some i => simpa [(κ x).2.2 i, hat.2.1] using exists_add_smul_dg_eq_dg (n := a.n) hq.pos hq'.pos (α := 0) ⟨0, by simp⟩ (a.den.1.2 (some i))
      obtain ⟨c, hc⟩ := this
      rw [hc]; exact dq _ _ _) (fun j k => by
      have : ∃ c : ℤ, (a.Ψ (κ x)).1.2 j = dg (2 * c / (3 * q * q' : ℕ)) := by
        rw [(a.h _).2.2.2, ((a.h _).2.2.1 _).2 j, hat.2.1]
        simpa [fb0, hat.2.2] using exists_add_smul_dg_eq_dg hq.pos hq'.pos (a.den.2.1.2 j) (a.den.2.2.2 j)
      obtain ⟨c, hc⟩ := this
      rw [hc]; exact dq _ _ _) c1 c2 (k_n2 n1 f.toEl a _).1 (b2 hq' _ hat) γ y y1 y2
  have p2 : profinitePathMap a.χ p ∈ P (κ x).1.2 z0.1.2 := by simpa [(a.h _).2.1] using P.map a.χ hp
  have t1 : (κ x).1.1.1.1 = z0.1.1.1.1 := hat.1.trans (hz ▸ f.ht.1.1.symm)
  refine ⟨_, conj_mem_Nm_of_conj_mem (p := f.pr a.χ a.Ψ p) hN (P.map _ p2) (P.map _ (P.map a.Ψ hp)) ?_ (k2 _ _ _ hp) back, ?_⟩
  · exact ((e0 f.toEl _ _ _).1 ((κ x).2.1.trans (t1.trans z0.2.1.symm)) _ p2).trans
      ((e0 f.toEl _ _ _).1 ((hΨ _).trans (t1.trans (hΨ _).symm)) _ (P.map a.Ψ hp)).symm
  · have := U.isNormal'.conj_mem _ (hU c _ hy) (f.pr a.χ a.Ψ p)
    rw [k_t2_mul, k_t2_inv, e] at this
    rw [k_t2_m2]
    have e : ∀ a b d : G (MM (Option K)) × G (MM J), (a * b * a⁻¹)⁻¹ * (a * d * a⁻¹) = a * (b⁻¹ * d) * a⁻¹ := fun a b d => by group
    rw [e]; exact this
end PadicSections.GrothendieckTeichmullerTheory.R
