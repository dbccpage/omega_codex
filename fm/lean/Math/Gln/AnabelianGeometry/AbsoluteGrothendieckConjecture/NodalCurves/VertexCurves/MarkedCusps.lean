import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.StabiliserExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

theorem extension_character_ker_mul_mul_ker (e : E) (d d' : π.ker) : chE π ((d : E) * e * d') = chE π e := by
  unfold chE
  rw [map_mul, map_mul, MonoidHom.mem_ker.1 d.2, MonoidHom.mem_ker.1 d'.2, one_mul, mul_one]

theorem conj_cusp_by_vertexStabiliser [T2Space E] [CompactSpace π.ker] [TotallyDisconnectedSpace π.ker] (hP : ProP p π.ker)
    {v : Fin (G.r + 1)} {b : GraphFlag k n}
    (hSt : ∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) (chE π γ) (MulAut.conjNormal γ (G.y b)))
    (hdec : ∀ γ ∈ VertexStabiliser₂ G v, ∃ d ∈ G.D v, ((d : π.ker) : E)⁻¹ * γ ∈ St G b)
    {u : ℤ_[p]} {d0 z : π.ker} (hd0 : d0 ∈ G.D v) (hu : IsPadicPower₄ p (G.y b) u (d0⁻¹ * z * d0))
    {e : E} (he : e ∈ VertexStabiliser₂ G v) :
    ∃ t ∈ G.D v, ∃ w : π.ker, IsPadicPower₄ p z (chE π e) w ∧ e * (z : E) * e⁻¹ = ((t * w * t⁻¹ : π.ker) : E) := by
  have hd0E : ((d0 : π.ker) : E) ∈ VertexStabiliser₂ G v := (inc G v ⟨d0, hd0⟩).2
  obtain ⟨d1, hd1, hγ⟩ := hdec (e * d0) (mul_mem he hd0E)
  have h1 := hSt _ hγ
  have hχ : chE π (((d1 : π.ker) : E)⁻¹ * (e * d0)) = chE π e := by
    rw [← mul_assoc, ← Subgroup.coe_inv]
    exact extension_character_ker_mul_mul_ker e d1⁻¹ d0
  rw [hχ] at h1
  set γ : E := ((d1 : π.ker) : E)⁻¹ * (e * d0) with hγdef
  have hcn : Continuous (MulAut.conjNormal γ : MulAut π.ker) := ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ
  obtain ⟨w', hw'⟩ := exists_padicPower hP (d0⁻¹ * z * d0) (chE π e)
  have h2 := padicPower_trans hu hw'
  have h3 := padicPower_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) hcn hu
  have h4 := padicPower_trans h1 h3
  rw [mul_comm] at h4
  have h5 := padicPower_unique h2 h4
  rw [h5] at hw'
  have h6 := padicPower_conj d0 hw'
  have ez : d0 * (d0⁻¹ * z * d0) * d0⁻¹ = z := by group
  rw [ez] at h6
  refine ⟨d1 * d0⁻¹, mul_mem hd1 (inv_mem hd0), _, h6, ?_⟩
  simp only [MonoidHom.coe_coe, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, hγdef]
  group

theorem vertex_cusps_marked_extension [T2Space E] [CompactSpace π.ker] [TotallyDisconnectedSpace π.ker] (hP : ProP p π.ker)
    (v : Fin (G.r + 1)) (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) (hcl : IsClosed (G.D v : Set π.ker))
    (hfl : ∀ b : GraphFlag k n, (∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) (chE π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b)
    {u : ℤ_[p]} (hu : ∀ j : Fin (G.nv v), ∃ d ∈ G.D v, IsPadicPower₄ p (G.y (G.ev v j).1) u (d⁻¹ * G.z v j * d)) :
    CrossedProductExtension.IsMarkedExtension p (vertexStabilizerProj G v) (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j)) := by
  apply marked_extension_of_cyclotomic_powers
  intro j e
  have hb := (G.ev v j).2
  obtain ⟨hSt, hdec⟩ := hfl (G.ev v j).1
  rw [hb] at hdec
  obtain ⟨d0, hd0, hu0⟩ := hu j
  obtain ⟨t, ht, w, hw, heq⟩ := conj_cusp_by_vertexStabiliser hP hSt hdec hd0 hu0 e.2
  have hwD : w ∈ G.D v := by
    have e1 : (w : E) = ((t : π.ker) : E)⁻¹ * ((e : E) * ((G.z v j : π.ker) : E) * (e : E)⁻¹) * (t : E) := by
      rw [heq]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have htE : ((t : π.ker) : E) ∈ VertexStabiliser₂ G v := (inc G v ⟨t, ht⟩).2
    have hzE : ((G.z v j : π.ker) : E) ∈ VertexStabiliser₂ G v := (inc G v (G.z v j)).2
    have hm : ((w : π.ker) : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := by
      refine ⟨?_, w.2⟩
      rw [e1]
      exact (VertexStabiliser₂ G v).mul_mem ((VertexStabiliser₂ G v).mul_mem ((VertexStabiliser₂ G v).inv_mem htE)
        ((VertexStabiliser₂ G v).mul_mem ((VertexStabiliser₂ G v).mul_mem e.2 hzE) ((VertexStabiliser₂ G v).inv_mem e.2))) htE
    rw [hv] at hm
    obtain ⟨d, hd, e2⟩ := hm
    have : d = w := Subtype.ext e2
    exact this ▸ hd
  refine ⟨vertexGroupEquivKer hv ⟨t, ht⟩, vertexGroupEquivKer hv ⟨w, hwD⟩, ?_, ?_⟩
  · exact padicPower_map (vertexGroupEquivKer hv).toMonoidHom (vertexGroupEquivKer_cont hv)
      (padic_pow_in_closed_subgroup (y := G.z v j) (w := ⟨w, hwD⟩) hcl hw)
  · apply Subtype.ext
    exact heq
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
