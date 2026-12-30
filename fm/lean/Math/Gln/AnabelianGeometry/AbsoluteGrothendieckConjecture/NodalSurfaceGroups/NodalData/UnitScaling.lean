import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.VertexCurve

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [Group E]
  [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {y w : J → F}
  {u h : ℤ_[p]ˣ} {g : ℕ}

theorem as_scale (hC : C.IsCurveGaloisGroup ε ι pr y ((u * h : ℤ_[p]ˣ) : ℤ_[p]) g) (hw : ∀ c : J, IsPadicPower₄ p (y c) u (w c)) :
    C.IsCurveGaloisGroup ε ι pr w h g := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hC
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun c => ?_⟩
  obtain ⟨γ, z, b1, b2, b3⟩ := a11 c
  refine ⟨γ, z, b1, ?_, b3⟩
  have := padicPower_trans (padicPower_symm (hw c)) b2
  rwa [Units.val_mul, Units.inv_mul_cancel_left] at this

theorem as_scale_h (hV : CvH p ι pr y g) (hw : ∀ c : J, IsPadicPower₄ p (y c) u (w c)) : CvH p ι pr w g := by
  obtain ⟨a1, a2, a3, a4, a5, a6, m, α, β, z, ev, b1, b2⟩ := hV
  refine ⟨a1, a2, a3, a4, a5, a6, m, α, β, z, ev, b1, fun j => ?_⟩
  obtain ⟨t, ht⟩ := b2 j
  exact ⟨t, ht.trans (cyc_conj_eq_cyc_conj t (cyc_eq_of_padicPower_unit (hw _)).symm)⟩
end

theorem as_scale_th {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n} {C : Cvs G} {ε : ℕ → Qb p} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
    {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {s1 : (C v).M} {s2 : (C w).M}
    {θ : E → ℤ_[p]} (u : ℤ_[p]ˣ) (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ) :
    ∃ θ1 : E → ℤ_[p], IsThicknessCharacter C ε (fun v : Fin (G.r + 1) => u * h v) b1 b2 t s1 s2 θ1 := by
  obtain ⟨O1, O2, κ1, κ2, a1, a2, a3, a4, a5⟩ := hθ
  refine ⟨fun e => u * θ e, O1, O2, κ1, κ2, a1, a2, a3, a4, fun γ γ' b c => ?_⟩
  simp only [a5 γ γ' b c, Units.val_mul]
  ring

end
end AbsoluteGrothendieck.NodalSurfaceGroup
