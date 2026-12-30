import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement

namespace AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

theorem markU_of_conj_eq_pow [T2Space E] (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (c : Γ →* ℤ_[p]ˣ)
    (h : ∀ (j : Fin n) (e : E), ∃ t w : π.ker,
      IsPadicPower₄ p (x j) ((c (π e) : ℤ_[p]ˣ) : ℤ_[p]) w ∧ e * (x j : E) * e⁻¹ = ((t * w * t⁻¹ : π.ker) : E)) :
    IsWeakMarking p π x c := by
  intro j
  obtain ⟨t0, w0, hw0, -⟩ := h j 1
  obtain ⟨u, hu, hu1, -⟩ := padicPower_one_self hw0
  refine ⟨u, hu, hu1, fun e => ?_⟩
  obtain ⟨t, w, hw, he⟩ := h j e
  refine ⟨t, he.trans ?_⟩
  rw [padicPower_unique hw ⟨u, hu, hu1, rfl⟩]

theorem vertexStabilizerImage_le (G : CuspidalGraphOfGroups π.ker k n) (v : Fin (G.r + 1)) : vertexStabilizerImage G v ≤ Γ := by
  rintro _ ⟨a, rfl⟩
  exact (π a).2

theorem exists_conj_vertex_cusp_eq_conj_pow [T2Space E] [CompactSpace π.ker] [TotallyDisconnectedSpace π.ker] (hP : ProP p π.ker)
    (c : Γ →* ℤ_[p]ˣ) {v : Fin (G.r + 1)} {b : GraphFlag k n}
    (hSt : ∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) ((c (π γ) : ℤ_[p]ˣ) : ℤ_[p]) (MulAut.conjNormal γ (G.y b)))
    (hdec : ∀ γ ∈ VertexStabiliser₂ G v, ∃ d ∈ G.D v, ((d : π.ker) : E)⁻¹ * γ ∈ St G b)
    {u : ℤ_[p]} {d0 z : π.ker} (hd0 : d0 ∈ G.D v) (hu : IsPadicPower₄ p (G.y b) u (d0⁻¹ * z * d0))
    {e : E} (he : e ∈ VertexStabiliser₂ G v) :
    ∃ t ∈ G.D v, ∃ w : π.ker, IsPadicPower₄ p z ((c (π e) : ℤ_[p]ˣ) : ℤ_[p]) w ∧ e * (z : E) * e⁻¹ = ((t * w * t⁻¹ : π.ker) : E) := by
  have hd0E : ((d0 : π.ker) : E) ∈ VertexStabiliser₂ G v := (inc G v ⟨d0, hd0⟩).2
  obtain ⟨d1, hd1, hγ⟩ := hdec (e * d0) (mul_mem he hd0E)
  have h1 := hSt _ hγ
  have hχ : π (((d1 : π.ker) : E)⁻¹ * (e * d0)) = π e := by
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 d1.2, MonoidHom.mem_ker.1 d0.2, inv_one, one_mul, mul_one]
  rw [hχ] at h1
  set γ : E := ((d1 : π.ker) : E)⁻¹ * (e * d0) with hγdef
  have hcn : Continuous (MulAut.conjNormal γ : MulAut π.ker) := ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ
  obtain ⟨w', hw'⟩ := exists_padicPower hP (d0⁻¹ * z * d0) ((c (π e) : ℤ_[p]ˣ) : ℤ_[p])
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

theorem mark_v [T2Space E] [CompactSpace π.ker] [TotallyDisconnectedSpace π.ker] (hP : ProP p π.ker)
    (c : Γ →* ℤ_[p]ˣ) (v : Fin (G.r + 1)) (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) (hcl : IsClosed (G.D v : Set π.ker))
    (hfl : ∀ b : GraphFlag k n, (∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) ((c (π γ) : ℤ_[p]ˣ) : ℤ_[p]) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b)
    {u : ℤ_[p]} (hu : ∀ j : Fin (G.nv v), ∃ d ∈ G.D v, IsPadicPower₄ p (G.y (G.ev v j).1) u (d⁻¹ * G.z v j * d)) :
    IsWeakMarking p (vertexStabilizerProj G v) (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j))
      (c.comp (Subgroup.inclusion (vertexStabilizerImage_le G v))) := by
  apply markU_of_conj_eq_pow
  intro j e
  have hb := (G.ev v j).2
  obtain ⟨hSt, hdec⟩ := hfl (G.ev v j).1
  rw [hb] at hdec
  obtain ⟨d0, hd0, hu0⟩ := hu j
  obtain ⟨t, ht, w, hw, heq⟩ := exists_conj_vertex_cusp_eq_conj_pow hP c hSt hdec hd0 hu0 e.2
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
end AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
