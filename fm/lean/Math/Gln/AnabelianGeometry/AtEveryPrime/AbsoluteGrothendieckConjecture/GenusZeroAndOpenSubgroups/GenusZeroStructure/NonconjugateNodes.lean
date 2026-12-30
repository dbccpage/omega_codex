import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.NonconjugateNodes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.NodeWeightClass


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_count_atEveryPrime (hC : z0_Cuts_atEveryPrime p) (hM : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) {k : ℕ} (f : Fin k → F)
    (hf : ∀ j, isNoncuspidalMaxProcyclic p ρ x (f j)) (hpw : ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)) : k + 3 ≤ n := by
  have h := (z0_tree_atEveryPrime p hC hM (fun w => w = 1) (fun a b (ha : a = 1) (hb : b = 1) => by omega)
    (Fin.append f f) (Fin.append (fun _ => true) (fun _ => false))
    (fun s => by
      induction s using Fin.addCases with
      | left j => rw [Fin.append_left]; exact (hf j).1
      | right j => rw [Fin.append_right]; exact (hf j).1)
    (fun s => by
      induction s using Fin.addCases with
      | left j => rw [Fin.append_left]; exact (hf j).2.1
      | right j => rw [Fin.append_right]; exact (hf j).2.1)
    (fun s => by
      induction s using Fin.addCases with
      | left j => rw [Fin.append_left]; exact ⟨1, rfl, weight_one_of_noncuspidal_maxProcyclic_atEveryPrime p hC hM (hf j)⟩
      | right j => rw [Fin.append_right]; exact ⟨1, rfl, weight_one_of_noncuspidal_maxProcyclic_atEveryPrime p hC hM (hf j)⟩)
    (fun s s' hss hsd => by
      induction s using Fin.addCases with
      | left j =>
        induction s' using Fin.addCases with
        | left l =>
          rw [Fin.append_left, Fin.append_left]
          exact hpw j l (fun h => hss (by rw [h]))
        | right l => rw [Fin.append_left, Fin.append_right] at hsd; exact absurd hsd (by simp)
      | right j =>
        induction s' using Fin.addCases with
        | left l => rw [Fin.append_left, Fin.append_right] at hsd; exact absurd hsd (by simp)
        | right l =>
          rw [Fin.append_right, Fin.append_right]
          exact hpw j l (fun h => hss (by rw [h])))).1
  omega

theorem z0_mod_atEveryPrime (hM : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) {c : F} {I : Finset (Fin n)} {u : ℤ_[p]}
    (hrel : ∀ l, IsHom p ⊤ l → l c = u * ∑ b ∈ I, l (x b)) {χ : F → ZMod p}
    (hχ : χ ∈ locallyConstantHomsZMod p F) : χ c = PadicInt.toZMod u * ∑ b ∈ I, χ (x b) := by
  obtain ⟨l, hl, hlz⟩ := z0_lift p hM.2.1 hχ
  simp only [hlz]
  rw [hrel l hl, map_mul, map_sum]

theorem z0_dist_atEveryPrime (hC : z0_Cuts_atEveryPrime p) (hM : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) {c c' : F} (hc : isNoncuspidalMaxProcyclic p ρ x c)
    (hc' : isNoncuspidalMaxProcyclic p ρ x c') (hncc : ¬ ConjCyc c c') {I : Finset (Fin n)} {u u' : ℤ_[p]ˣ}
    (hrel : ∀ l, IsHom p ⊤ l → l c = (u : ℤ_[p]) * ∑ b ∈ I, l (x b))
    (hrel' : ∀ l, IsHom p ⊤ l → l c' = (u' : ℤ_[p]) * ∑ b ∈ I, l (x b)) : False := by
  classical
  have hnd : ∀ j : Fin 3, isNoncuspidalMaxProcyclic p ρ x ((![c, c, c'] : Fin 3 → F) j) := by
    intro j; fin_cases j
    · exact hc
    · exact hc
    · exact hc'
  obtain ⟨-, -, -, h3⟩ := z0_tree_atEveryPrime p hC hM (fun w => w = 1)
    (fun a b (ha : a = 1) (hb : b = 1) => by omega) (![c, c, c'] : Fin 3 → F)
    (![true, false, true] : Fin 3 → Bool) (fun j => (hnd j).1) (fun j => (hnd j).2.1)
    (fun j => ⟨1, rfl, weight_one_of_noncuspidal_maxProcyclic_atEveryPrime p hC hM (hnd j)⟩) (by
      intro j l hjl hs
      fin_cases j <;> fin_cases l <;>
      first
        | exact absurd rfl hjl
        | exact absurd hs (by decide)
        | exact hncc
        | exact fun h => hncc (conjCyc_symm₂ h))
  have hu0 : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := ((Units.isUnit u).map PadicInt.toZMod).ne_zero
  obtain ⟨b, hb, hb'⟩ := h3 0 1 2 1 (PadicInt.toZMod (u' : ℤ_[p]) * (PadicInt.toZMod (u : ℤ_[p]))⁻¹)
    (by decide) (by decide) (by decide) (fun χ hχ => by
      refine ⟨(one_mul _).symm, ?_⟩
      show χ c' = _ * χ c
      rw [z0_mod_atEveryPrime p hM hrel hχ, z0_mod_atEveryPrime p hM hrel' hχ]
      field_simp)
  have hpg : ∃ a a' : Fin 3, a ≠ a' ∧ (b a ∈ I ↔ b a' ∈ I) := by
    by_cases h0 : b 0 ∈ I <;> by_cases h1 : b 1 ∈ I <;> by_cases h2 : b 2 ∈ I <;>
    first
      | exact ⟨0, 1, by decide, iff_of_true h0 h1⟩
      | exact ⟨0, 1, by decide, iff_of_false h0 h1⟩
      | exact ⟨0, 2, by decide, iff_of_true h0 h2⟩
      | exact ⟨0, 2, by decide, iff_of_false h0 h2⟩
      | exact ⟨1, 2, by decide, iff_of_true h1 h2⟩
      | exact ⟨1, 2, by decide, iff_of_false h1 h2⟩
  obtain ⟨a, a', haa, hiff⟩ := hpg
  have hbne : b a ≠ b a' := fun h => haa (hb h)
  obtain ⟨l, hl, hx⟩ := z0_ex p hM.2.1 (z0_v p (b a) (b a')) (z0_v_zero p _ _)
  refine hb' a a' haa _ (z0_red p hl) ?_ (fun e he he' => ?_) ?_
  · show PadicInt.toZMod (l (x (b a))) = 1
    rw [hx]; simp [z0_v, hbne]
  · show PadicInt.toZMod (l (x e)) = 0
    rw [hx, z0_v_ne p he he', map_zero]
  · show PadicInt.toZMod (l c) = 0
    rw [hrel l hl]
    simp only [hx]
    rw [z0_v_I]
    by_cases h : b a ∈ I
    · rw [if_pos h, if_pos (hiff.1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp

end

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
