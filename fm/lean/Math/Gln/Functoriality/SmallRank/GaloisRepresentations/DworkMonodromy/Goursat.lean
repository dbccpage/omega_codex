import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements

namespace DworkFamily.M

theorem goursatSimpleFactor_holds : DworkFamily.M.GoursatSimpleFactor := by
  intro G₁ G₂ _ _ H h1 h2 hs _ hno a
  have hnorm : (H.comap (MonoidHom.inl G₁ G₂)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨b, hb⟩ := h1 g
    have hn' : ((n, 1) : G₁ × G₂) ∈ H := hn
    have h := H.mul_mem (H.mul_mem hb hn') (H.inv_mem hb)
    have e : ((g, b) * (n, 1) * (g, b)⁻¹ : G₁ × G₂) = (g * n * g⁻¹, 1) := by
      ext <;> simp
    rw [e] at h
    exact h
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exfalso
    have hone : ∀ x : G₁, ((x, 1) : G₁ × G₂) ∈ H → x = 1 := by
      intro x hx
      have : x ∈ H.comap (MonoidHom.inl G₁ G₂) := hx
      rw [hbot] at this
      exact Subgroup.mem_bot.mp this
    have huniq : ∀ {x y : G₁} {b : G₂}, (x, b) ∈ H → (y, b) ∈ H → x = y := by
      intro x y b hx hy
      have h := H.mul_mem hx (H.inv_mem hy)
      have e : ((x, b) * (y, b)⁻¹ : G₁ × G₂) = (x * y⁻¹, 1) := by
        ext <;> simp
      rw [e] at h
      exact mul_inv_eq_one.mp (hone _ h)
    choose f hf using h2
    refine hno ⟨MonoidHom.mk' f fun b c => ?_, fun x => ?_⟩
    · exact huniq (hf (b * c)) (H.mul_mem (hf b) (hf c))
    · obtain ⟨b, hb⟩ := h1 x
      exact ⟨b, huniq (hf b) hb⟩
  · have : a ∈ H.comap (MonoidHom.inl G₁ G₂) := by
      rw [htop]; exact Subgroup.mem_top a
    exact this

end DworkFamily.M
