import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.VertexConjugates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem vertex_eq_origin_or_terminus {r : ℕ} {z : Fin 1 → F} {D : Fin r → Subgroup F} {o t : Fin 1 → Fin r}
    {u u' : Fin 1 → F} {nv : Fin r → ℕ} {y : ∀ v, Fin (nv v) → D v} (hPa : Paired z D o t u u' nv y)
    (hn : ∀ v, 1 ≤ nv v) (v : Fin r) : v = o 0 ∨ v = t 0 := by
  obtain ⟨φ, -⟩ := hPa v
  obtain ⟨⟨s, bo⟩, hv⟩ := φ ⟨0, hn v⟩
  have hs : s = 0 := Subsingleton.elim _ _
  subst hs
  cases bo
  · exact Or.inl hv.symm
  · exact Or.inr hv.symm

theorem ht_gen [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {r : ℕ}
    {z : Fin 1 → F} {D : Fin r → Subgroup F} {o t : Fin 1 → Fin r} {u u' : Fin 1 → F}
    {gv nv : Fin r → ℕ} {α β : ∀ v, Fin (gv v) → D v} {y : ∀ v, Fin (nv v) → D v}
    (hG : GraphOf p (Fin.elim0 : Fin 0 → F) z D o t u u' gv nv α β y)
    (hPa : Paired z D o t u u' nv y) {v1 v2 : F} (hv1 : v1 ∈ D (o 0)) (hv2 : v2 ∈ D (t 0)) {τ : F}
    (hτ : o 0 ≠ t 0 ∨ τ = (u' 0 * v2) * (u 0 * v1)⁻¹) (K : Subgroup F) (hK : IsClosed (K : Set F))
    (h1 : conjMapSubgroup (u 0 * v1) (D (o 0)) ≤ K) (h2 : conjMapSubgroup (u' 0 * v2) (D (t 0)) ≤ K) (hτK : τ ∈ K) :
    K = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra hh
    push Not at hh
    exact hne (eq_top_iff.2 fun x _ => hh x)
  obtain ⟨m, hm, ⟨x0, hx0⟩, hmK⟩ := frattini_exists_hom_zmod_vanishing_on_closed_proper p hP K hK hx
  have hmul := hm.2
  have hone : m 1 = 0 := by
    have h3 := hmul 1 1
    rw [mul_one] at h3
    exact (add_eq_left.1 h3.symm)
  have hinv : ∀ x, m x⁻¹ = - m x := fun x => by
    have h3 := hmul x x⁻¹
    rw [mul_inv_cancel, hone] at h3
    linear_combination -h3
  have hcj : ∀ (γ : F) (E : Subgroup F), conjMapSubgroup γ E ≤ K → ∀ d ∈ E, m d = 0 := by
    intro γ E hE d hd
    have h3 := hmK (γ * d * γ⁻¹) (hE ((mem_conjMapSubgroup γ E _).2 (by
      rwa [show γ⁻¹ * (γ * d * γ⁻¹) * γ = d by group])))
    rw [hmul, hmul, hinv] at h3
    linear_combination h3
  have hD : ∀ v, ∀ d ∈ D v, m d = 0 := by
    intro v d hd
    rcases vertex_eq_origin_or_terminus hPa (fun v => (hG.1 v).2.1) v with rfl | rfl
    · exact hcj _ _ h1 d hd
    · exact hcj _ _ h2 d hd
  have huu : t 0 = o 0 → m (u 0) = m (u' 0) := by
    intro hto
    rcases hτ with hτ | hτ
    · exact absurd hto.symm hτ
    · have h3 := hmK τ hτK
      rw [hτ] at h3
      simp only [hmul, hinv, mul_inv_rev, hD _ v1 hv1, hD _ v2 hv2] at h3
      linear_combination -h3
  have key := hG.2.2.2.2 (fun v γ => m γ - if v = o 0 then m (u 0) else m (u' 0))
    (fun v => hm.1.comp fun x => x - if v = o 0 then m (u 0) else m (u' 0))
    (fun v γ d hd => by simp only [hmul, hD v d hd, add_zero]) (fun s γ => by
      have hs : s = 0 := Subsingleton.elim _ _
      subst hs
      simp only [hmul]
      rw [if_pos trivial]
      split_ifs with hto
      · rw [huu hto]
      · ring) (o 0) (o 0) x0 1
  simp only [hone] at key
  exact hx0 (by linear_combination key)
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
