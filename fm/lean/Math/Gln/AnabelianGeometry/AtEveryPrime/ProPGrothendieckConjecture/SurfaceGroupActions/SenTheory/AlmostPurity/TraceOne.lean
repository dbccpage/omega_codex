import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.TraceOne
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem traceOneElementsExist_of_almostPurity_atEveryPrime : ChartAlmostPurityAtEveryPrime → AbhyankarTameRootsAtEveryPrime → TraceOneElementsExistAtEveryPrime := by
  intro ap ab p _ X hp c S hS st J hJ M hM
  obtain ⟨e, c', he, hτ, hY, -, -, hA, hi, ho⟩ := ab p X hp c S hS st
  have le : c'.G ≤ c.G := fun s hs => mem_chartGroup_iff_fixes_coord.2 (by rw [← hτ 0, map_pow, mem_chartGroup_iff_fixes_coord.1 hs])
  have lh : c'.H ≤ c.H := fun s hs => mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun ⟨m, e'⟩ => by rw [← e', ← hτ m, map_pow, mem_Fx_iff_forall_apply_eq.1 hs _ (.inl ⟨m, rfl⟩)]) fun m => mem_Fx_iff_forall_apply_eq.1 hs x (.inr m)
  obtain ⟨-, -, -, x, ⟨x1, x2⟩, x3, -⟩ := ap p X hp c' S M ⟨st.1, fun s hs => st.2 s (le hs)⟩ hA hM
  have x3 : c.Bd x M := fun V hV => x3 V (hY ▸ hV)
  have e0 : e ≠ 0 := fun h => he (h ▸ dvd_zero _)
  have f1 : Finite (c.H ⧸ (X.PointwiseFixingSubgroup S).subgroupOf c.H) := st_fin st c.H.subtype fun s => h_le_g s.2
  have f2 : (c'.H.subgroupOf c.H).FiniteIndex := ⟨fun h => e0 (hi.symm.trans h)⟩
  have f3 : Finite (c.H ⧸ (c'.H ⊓ X.PointwiseFixingSubgroup S).subgroupOf c.H) := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := (X.PointwiseFixingSubgroup S).subgroupOf c.H)
    rw [Subgroup.subgroupOf, Subgroup.comap_inf]
    exact (inferInstance : Finite (c.H ⧸ (c'.H.subgroupOf c.H ⊓ (X.PointwiseFixingSubgroup S).subgroupOf c.H)))
  have hx : ∀ s ∈ c.H ⊓ (c'.H ⊓ X.PointwiseFixingSubgroup S), s • x = x := fun s hs => x1 s hs.2
  have t1 : trc c.H (c'.H ⊓ X.PointwiseFixingSubgroup S) x = e := by
    rw [← trc_trc_inf_eq (K := c'.H) hx fun s hs => hs.2.1, inf_eq_right.2 lh, show trc c'.H (c'.H ⊓ X.PointwiseFixingSubgroup S) x = 1 by rw [trc, Subgroup.inf_subgroupOf_left]; exact x2, trc_eq_relIndex_smul fun s _ => smul_one s, hi, nsmul_one]
  have f4 := finite_quotient_subgroupOf_of_le (H := c.H) (N := c'.H ⊓ X.PointwiseFixingSubgroup S) (H' := c.H ⊓ X.PointwiseFixingSubgroup S) inf_le_left inf_le_right
  let u : X.Ω := X.c (e : Qb p)⁻¹
  have ue : u = (e : X.Ω)⁻¹ := by simp [u]
  have uf : ∀ s : X.Au, s • u = u := fun s => by rw [ue]; exact (map_inv₀ s _).trans (by rw [map_natCast])
  have un : ‖(e : Qb p)⁻¹‖ = 1 := by
    rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he), inv_one]
  have M0 : 0 ≤ M := by linarith
  have b1 : c.Bd (u * trc (c.H ⊓ X.PointwiseFixingSubgroup S) (c'.H ⊓ X.PointwiseFixingSubgroup S) x) M := by
    have := chart_Bd_mul (chart_Bd_c_norm (e : Qb p)⁻¹) (trc_induction (H := c.H ⊓ X.PointwiseFixingSubgroup S) (N := c'.H ⊓ X.PointwiseFixingSubgroup S) (x := x) (P := (c.Bd · M)) (chart_Bd_zero M0) (fun _ _ => chart_Bd_add) fun s hs => Bd_apply_of_mem_G (h_le_g hs.1) x3)
    rwa [un, one_mul] at this
  obtain ⟨y, y1, y2, y3⟩ := exists_fixed_trc_eq_trc (H := c.H) (N := X.PointwiseFixingSubgroup S) (fun s hs => by rw [smul_mul', uf, smul_trc_eq_of_mem (fun s hs => x1 s hs.2) hs]) (fun g hg => st_conj st (h_le_g hg)) hJ (P := (c.Bd · M))
    (chart_Bd_zero M0) (fun _ _ => chart_Bd_add) fun s hs => Bd_apply_of_mem_G (h_le_g hs) b1
  rw [trc_mul_left_of_fixed fun s _ => uf s, trc_trc_inf_eq hx fun s hs => hs.2.2, t1, ue, inv_mul_cancel₀ (by exact_mod_cast e0)] at y3
  exact ⟨y, mem_chart_subfield_of_fixed (fun m V hV s hs e' => by rw [← hτ m, map_pow, ho m V hV s hs e']) hS fun s hs => y2 s ⟨(hg_iff.1 hs.1).1, hs.2⟩, ⟨fun s hs => y2 s ⟨hJ hs.1, hs.2⟩, y3⟩, y1, y2⟩

end ProPGrothendieck.SenTheoryCharts
