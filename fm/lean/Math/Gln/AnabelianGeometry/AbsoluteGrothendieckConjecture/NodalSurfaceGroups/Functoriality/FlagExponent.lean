import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexExponent

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {g g' k k' : ℕ} {G : CuspidalGraphOfGroups F k 0} {G' : CuspidalGraphOfGroups F' k' 0}
  {α : Fin g → (⊤ : Subgroup F)} {β : Fin g → (⊤ : Subgroup F)}
  {α' : Fin g' → (⊤ : Subgroup F')} {β' : Fin g' → (⊤ : Subgroup F')}

theorem fn_exp_uniq (hP : ProP p F) (hM : SurfSys p ⊤ g α β)
    {y w s s' : F} {μ ν : ℤ_[p]} (hy : MaxCyc y) (hw : w ≠ 1) (h : IsPadicPower₄ p y μ (s⁻¹ * w * s))
    (h' : IsPadicPower₄ p y ν (s'⁻¹ * w * s')) : μ = ν := by
  have e : s'⁻¹ * s * (s⁻¹ * w * s) * (s'⁻¹ * s)⁻¹ = s'⁻¹ * w * s' := by group
  have h1 := (malnormal_main p F g α β hP hM).2.1 y (s'⁻¹ * s) _ hy
    (fun h1 => hw (by simpa [mul_assoc] using congrArg (fun a => s * a * s⁻¹) h1)) (power_mem_aux h)
    (e ▸ power_mem_aux h')
  rw [as_comm hP h1 (power_mem_aux h), mul_inv_cancel_right] at e
  exact padicPow_exponent_unique hP hM hy.1 h (e ▸ h')

theorem exists_common_flag_exponent (hP : ProP p F) (hM' : SurfSys p ⊤ g' α' β') (hG : G.Good p (nl F) g)
    (hG' : G'.Good p (nl F') g') (φ : F ≃* F') (hφ : Continuous φ) (I : CuspidalGraphOfGroups.Iso G G') (hN : MapsVertexAndFlagGroups G G' φ I) :
    ∃ u : ℤ_[p]ˣ, G.NatBy p G' φ u I := by
  classical
  obtain ⟨f, hf, hd⟩ := hN
  have hP' := fn_prop p φ hφ hP
  choose d hd hc using hd
  choose μ hμ using fun b : GraphFlag k 0 => exists_padicPower_of_mem_cyc (p := p) hP' (hc b ▸ grp_self _ :
    (f (G.vx b) * d b)⁻¹ * φ (G.y b) * (f (G.vx b) * d b) ∈ Cyc (G'.y (I.τ b)))
  have hmax := flag_generator_maximal_procyclic hG'.1 hG'.2.1
  have hne : ∀ b : GraphFlag k 0, φ (G.y b) ≠ 1 := fun b => (as_max φ hφ (flag_generator_maximal_procyclic hG.1 hG.2.1 b)).1
  have hedge : ∀ a : Fin k × Bool, μ (MarkedGraphOfGroups.flip (Sum.inl a)) = μ (Sum.inl a) := by
    intro a
    obtain ⟨t, ht⟩ := fn_flip hG.1 a
    have h2 := hμ (MarkedGraphOfGroups.flip (Sum.inl a))
    have h1 := hμ (Sum.inl a)
    rw [I.hfl] at h2
    rcases hτ : I.τ (Sum.inl a) with a' | j
    · rw [hτ] at h1 h2
      obtain ⟨t', ht'⟩ := fn_flip hG'.1 a'
      have h3 := padicPower_conj t' (padicPower_inv_inv h1)
      rw [← ht', show ∀ s : F', t' * (s⁻¹ * φ (G.y (Sum.inl a)) * s)⁻¹ * t'⁻¹ =
        (φ t * s * t'⁻¹)⁻¹ * φ (G.y (MarkedGraphOfGroups.flip (Sum.inl a))) * (φ t * s * t'⁻¹) from fun s => by
          rw [ht, map_mul, map_mul, map_inv, map_inv]; group] at h3
      exact fn_exp_uniq hP' hM' (hmax _) (hne _) h2 h3
    · exact j.elim0
  have hv : ∀ b1 b2 : GraphFlag k 0, G.vx b2 = G.vx b1 → μ b1 = μ b2 := by
    intro b1 b2 h
    refine flag_exponent_eq_of_vertex_eq hG.1 hG'.1 hG.2.2.2.2.2 hG'.2.2.2.2.2
      ((MulAut.conj (f (G.vx b1))⁻¹).toMonoidHom.comp φ.toMonoidHom)
      ((continuous_const.mul hφ).mul continuous_const) I.τ (G.vx b1) (I.σ (G.vx b1))
      (fun a ha => by simpa using (hf _ a).1 ha) (fun b hb => hb ▸ I.hvx b) μ (fun b hb => ?_) rfl h
    rw [← hb]
    refine ⟨d b, hd b, ?_⟩
    simpa [mul_assoc] using hμ b
  choose fl hfl using fn_flag hG.1
  have hm : ∀ b : GraphFlag k 0, μ (fl (G.vx b)) = μ b := fun b => (hv b _ (hfl _)).symm
  obtain ⟨u, hu⟩ := exists_unit_padicPow_of_procyclic_eq hP' hM' (hmax (I.τ (fl 0))).1 (hc (fl 0))
  have hu0 : μ (fl 0) = u := padicPow_exponent_unique hP' hM' (hmax _).1 (hμ _) hu
  have hall : ∀ b : GraphFlag k 0, μ b = u := by
    intro b
    have h := hG.2.2.1 (fun v _ => if μ (fl v) = u then (1 : ZMod p) else 0)
      (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e _ => by
        have h1 : μ (Sum.inl (e, true)) = μ (Sum.inl (e, false)) := hedge (e, false)
        simp only [CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, hm, h1]) (G.vx b) 0 1 1
    simp only [hm, hu0, if_true] at h
    by_contra h1
    rw [if_neg h1] at h
    exact zero_ne_one h
  exact ⟨u, f, hf, fun b => ⟨d b, hd b, hall b ▸ hμ b⟩⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
