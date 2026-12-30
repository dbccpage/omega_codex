import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexExponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexEdges
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.StabiliserImages

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inducedFlagExponent_holds : InducedFlagExponent p := by
  classical
  intro hp F _ _ _ _ _ _ g n α β x F' _ _ _ _ _ _ g' α' β' x' k k' G G' φ u I hP hM hM' hG hG' hφ hmk hL
    ⟨f, hf, hd⟩
  have hP' := fn_prop p φ hφ hP
  choose d hd hc using hd
  choose μ hμ using fun b : GraphFlag k n => exists_padicPower_of_mem_cyc (p := p) hP' (hc b ▸ grp_self _ :
    (f (G.vx b) * d b)⁻¹ * φ (G.y b) * (f (G.vx b) * d b) ∈ Cyc (G'.y (I.τ b)))
  have hmax := maxCyc_flag_generator hp hP' hM' hG'.1 hG'.2.1
  have hne : ∀ b : GraphFlag k n, φ (G.y b) ≠ 1 := fun b => (as_max φ hφ (maxCyc_flag_generator hp hP hM hG.1 hG.2.1 b)).1
  have hleg : ∀ j : Fin n, μ (Sum.inr j) = u := by
    intro j
    obtain ⟨s, hs⟩ := hmk j
    obtain ⟨a, ha⟩ := isConj_iff.1 (hG.2.2.2.2.2.2 j)
    obtain ⟨a', ha'⟩ := isConj_iff.1 (hG'.2.2.2.2.2.2 j)
    have h1 := padicPower_conj a'⁻¹ hs
    rw [← ha, ← ha', map_mul, map_mul, map_inv,
      show a'⁻¹ * (a' * G'.y (Sum.inr j) * a'⁻¹) * a'⁻¹⁻¹ = G'.y (Sum.inr j) by group,
      show a'⁻¹ * (s⁻¹ * (φ a * φ (G.y (Sum.inr j)) * (φ a)⁻¹) * s) * a'⁻¹⁻¹ =
        ((φ a)⁻¹ * s * a')⁻¹ * φ (G.y (Sum.inr j)) * ((φ a)⁻¹ * s * a') by group] at h1
    have h2 := hμ (Sum.inr j)
    rw [hL j] at h2
    exact fn_exp_uniq hP' hM' (hmax _) (hne _) h2 h1
  have hedge : ∀ a : Fin k × Bool, a.2 = false → μ (flip (Sum.inl a)) = μ (Sum.inl a) := by
    intro a ha
    obtain ⟨t, ht⟩ := fn_flip hG.1 a
    have h2 := hμ (flip (Sum.inl a))
    have h1 := hμ (Sum.inl a)
    rw [I.hfl] at h2
    rcases hτ : I.τ (Sum.inl a) with a' | j
    · rw [hτ] at h1 h2
      obtain ⟨t', ht'⟩ := fn_flip hG'.1 a'
      have h3 := padicPower_conj t' (padicPower_inv_inv h1)
      rw [← ht', show ∀ s : F', t' * (s⁻¹ * φ (G.y (Sum.inl a)) * s)⁻¹ * t'⁻¹ =
        (φ t * s * t'⁻¹)⁻¹ * φ (G.y (flip (Sum.inl a))) * (φ t * s * t'⁻¹) from fun s => by
          rw [ht, map_mul, map_mul, map_inv, map_inv]; group] at h3
      exact fn_exp_uniq hP' hM' (hmax _) (hne _) h2 h3
    · have h3 := I.hfl (Sum.inl a)
      rw [hτ] at h3
      have h4 := I.τ.injective (h3.trans hτ.symm)
      obtain ⟨e, s⟩ := a
      subst ha
      simp [flip] at h4
  have hv : ∀ b1 b2 : GraphFlag k n, G.vx b2 = G.vx b1 → μ b1 = μ b2 := by
    intro b1 b2 h
    refine flag_exponent_eq_of_vertex_eq hG.1 hG'.1 hG.2.2.2.2.2 hG'.2.2.2.2.2
      ((MulAut.conj (f (G.vx b1))⁻¹).toMonoidHom.comp φ.toMonoidHom)
      ((continuous_const.mul hφ).mul continuous_const) I.τ (G.vx b1) (I.σ (G.vx b1))
      (fun a ha => by simpa using (hf _ a).1 ha) (fun b hb => hb ▸ I.hvx b) μ (fun b hb => ?_) rfl h
    rw [← hb]
    refine ⟨d b, hd b, ?_⟩
    simpa [mul_assoc] using hμ b
  choose fl hfl using fn_flag_at hG.2.2.1 hM.1
  have hm : ∀ b : GraphFlag k n, μ (fl (G.vx b)) = μ b := fun b => (hv b _ (hfl _)).symm
  have hall : ∀ b : GraphFlag k n, μ b = u := by
    intro b
    have h := hG.2.2.1 (fun v _ => if μ (fl v) = u then (1 : ZMod p) else 0)
      (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e _ => by
        have h1 : μ (Sum.inl (e, true)) = μ (Sum.inl (e, false)) := hedge (e, false) rfl
        simp only [CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, hm, h1]) (G.vx b) (G.vx (Sum.inr ⟨0, hM.1⟩)) 1 1
    simp only [hm, hleg, if_true] at h
    by_contra h1
    rw [if_neg h1] at h
    exact zero_ne_one h
  exact ⟨f, hf, fun b => ⟨d b, hd b, hall b ▸ hμ b⟩⟩
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
