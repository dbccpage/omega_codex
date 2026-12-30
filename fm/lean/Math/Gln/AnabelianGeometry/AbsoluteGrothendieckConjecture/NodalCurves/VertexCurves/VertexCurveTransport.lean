import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.StabiliserExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.UnramifiedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.CanonicalGenerators

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

theorem exists_curve_at_vertex (hI : In p) (v : Fin (G.r + 1)) (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype)
    [CompactSpace (G.D v)] (hcl : IsClosed (G.D v : Set π.ker)) {ε : ℕ → Qb p} (hε : CurveSurfaceGroup.Eps p ε)
    {u : ℤ_[p]ˣ} (hu : ∀ j : Fin (G.nv v), ∃ d ∈ G.D v, IsPadicPower₄ p (G.y (G.ev v j).1) u (d⁻¹ * G.z v j * d))
    (hC : CrossedProductExtension.IsCurveE p (vertexStabilizerProj G v).ker.subtype (vertexStabilizerProj G v) (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j)) (G.gv v)) :
    ∃ (C : Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)) (h : ℤ_[p]ˣ),
      C.IsCurveGaloisGroup ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h : ℤ_[p]) (G.gv v) := by
  obtain ⟨M, i1, i2, i3, i4, i5, b, S, πM, a, ε0, Φ, hgen, hbinj, hS, hπc, hπs, hπk, ha, hΦi, hΦo,
    hΦγ, hΦa, hΦT, hε0, hcus⟩ := hC
  let π' : GaM M →* G.D v := (vertexGroupEquivKer hv).symm.toMonoidHom.comp πM
  let bb : FlagAtVertex G v → Place (Qb p) M := fun c => b ((G.ev v).symm c)
  let A : VertexStabiliser₂ G v →* RingAut M := a.comp (vertexStabilizerProj G v)
  have hker : π'.ker = πM.ker := by
    ext γ
    simp only [MonoidHom.mem_ker]
    exact (vertexGroupEquivKer hv).symm.map_eq_one_iff
  have hfx : Fx πM = Fx π' := by
    unfold Fx
    rw [hker]
  have hP1 : fieldActionProperties (Fx πM) (fun γ => (vertexStabilizerProj G v).ker.subtype (πM γ)) A Φ :=
    ⟨hΦi, hΦo, hΦγ, fun e z => hΦa e z, fun T hT => hΦT T fun z hz => hT z fun e => hz _⟩
  obtain ⟨Φ', hP2⟩ := exists_fieldActionProperties_transport hfx _ A Φ hP1
  have hG : CurveSurfaceGroup.Grp p S π' := ⟨(vertexGroupEquivKer_symm_cont hv).comp hπc, (vertexGroupEquivKer hv).symm.surjective.comp hπs,
    fun γ => by
      show (vertexGroupEquivKer hv).symm (πM γ) = 1 ↔ _
      rw [MulEquiv.map_eq_one_iff, hπk, unramified_elements_iff]⟩
  have hu' : ∀ c : FlagAtVertex G v, ∃ d : G.D v,
      IsPadicPower₄ p (yAt G v c) u (d⁻¹ * G.z v ((G.ev v).symm c) * d) := by
    intro c
    obtain ⟨d, hd, hpw⟩ := hu ((G.ev v).symm c)
    simp only [Equiv.apply_symm_apply] at hpw
    exact ⟨⟨d, hd⟩, padic_pow_in_closed_subgroup hcl hpw⟩
  have hc' : ∀ c : FlagAtVertex G v, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ0 : GaM M),
      CurveSurfaceGroup.NuO p ε0 (bb c) O γ0 ∧ IsConj (π' γ0) (G.z v ((G.ev v).symm c)) := by
    intro c
    obtain ⟨O, γ0, h1, h2, h3, h4⟩ := hcus ((G.ev v).symm c)
    refine ⟨O, γ0, ⟨⟨h1, h2⟩, h4⟩, ?_⟩
    have h5 : IsConj ((vertexGroupEquivKer hv).symm (πM γ0))
        ((vertexGroupEquivKer hv).symm (vertexGroupEquivKer hv (G.z v ((G.ev v).symm c)))) :=
      MonoidHom.map_isConj (vertexGroupEquivKer hv).symm.toMonoidHom h3
    rw [MulEquiv.symm_apply_apply] at h5
    exact h5
  obtain ⟨h, hh⟩ := nu_v hI.grp hI.pow π' S hG bb hε hε0 (yAt G v)
    (fun c => G.z v ((G.ev v).symm c)) hu' hc'
  refine ⟨⟨M, bb, S, π', A, Φ'⟩, h, hgen, fun c c' hcc => (G.ev v).symm.injective (hbinj hcc),
    fun V => ?_, hG, fun e => ⟨(ha (vertexStabilizerProj G v e)).1, fun c z => (ha _).2 _ z⟩, hP2.1, hP2.2.1,
    hP2.2.2.1, hP2.2.2.2.1, hP2.2.2.2.2, hh⟩
  rw [hS V]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨G.ev v j, by simp only [bb, Equiv.symm_apply_apply]; exact hj⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, hc⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
