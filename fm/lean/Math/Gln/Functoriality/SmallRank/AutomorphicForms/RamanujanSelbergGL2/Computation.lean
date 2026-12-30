import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
open scoped ContDiff
noncomputable section
open GT GT.MatrixGroupCalculus in
theorem GT.calc : GT.Calc := fun 𝕜 _ => by
  refine ⟨fun α X ⟨F, a, b⟩ => ?_, fun u X Y ⟨F, a, b⟩ => ?_, fun ι _ c X Y α hc ⟨F, a, b⟩ g => ad hc ⟨a, b⟩ g⟩
  · have h : Rep ∞ α F := ⟨a, b⟩
    exact ⟨⟨_, (h.R (m := ∞) (by simp) (by simp) X).1, (h.R (m := ∞) (by simp) (by simp) X).2⟩,
      ⟨_, (h.L (m := ∞) (by simp) (by simp) X).1, (h.L (m := ∞) (by simp) (by simp) X).2⟩, h.cont,
      fun g => ⟨h.dL (by simp) X g, h.hasDerivAt_rightLieDeriv (by simp) X g⟩⟩
  · have h : Rep 2 u F := ⟨a, b⟩
    have h1 := h.R (m := 1) (by norm_num) (by simp) Y
    have h0 := h1.R (m := 0) (by simp) (by simp) X
    exact ⟨h.cont, h1.cont, h0.cont, fun g => ⟨h.hasDerivAt_rightLieDeriv (by simp) Y g, h1.hasDerivAt_rightLieDeriv (by simp) X g⟩⟩
