import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.NodeSwap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section

theorem pre_conn {F Z : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n k R : ℕ}
    (I : Fin R → Prop) (S : Fin R → Subgroup F) (ωs : Fin (n + (k + k)) × Bool → Fin R)
    (a : Fin (n + (k + k)) × Bool → F) (σ : Fin R → Fin R) (m : Fin R → F)
    (h3 : ∀ (j : Fin k) (s : Bool), I (ωs (Fin.natAdd n (Fin.castAdd k j), s)) ∧
      ¬ I (ωs (Fin.natAdd n (Fin.natAdd k j), s)))
    (h4 : ∀ b : Fin n, I (ωs (Fin.castAdd (k + k) b, false)) ↔ ¬ I (ωs (Fin.castAdd (k + k) b, true)))
    (h5 : ∀ ω : Fin R, ¬ I ω → I (σ ω))
    (h6 : ∀ ω : Fin R, ¬ I ω → ∀ d ∈ S ω, (m ω)⁻¹ * d * m ω ∈ S (σ ω))
    (h7 : ∀ j : Fin k, ∃ sw : Bool, ∀ s : Bool,
      σ (ωs (Fin.natAdd n (Fin.natAdd k j), s)) = ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s) ∧
      (a (Fin.natAdd n (Fin.castAdd k j), xor sw s))⁻¹ * a (Fin.natAdd n (Fin.natAdd k j), s) *
        m (ωs (Fin.natAdd n (Fin.natAdd k j), s)) ∈ S (ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s)))
    (h8 : ∀ (b : Fin n) (s : Bool), ¬ I (ωs (Fin.castAdd (k + k) b, s)) →
      σ (ωs (Fin.castAdd (k + k) b, s)) = ωs (Fin.castAdd (k + k) b, !s) ∧
      (a (Fin.castAdd (k + k) b, !s))⁻¹ * a (Fin.castAdd (k + k) b, s) * m (ωs (Fin.castAdd (k + k) b, s)) ∈
        S (ωs (Fin.castAdd (k + k) b, !s)))
    (h9 : ∀ bb : Fin R → F → Z, (∀ ω : Fin R, IsLocallyConstant (bb ω)) →
      (∀ (ω : Fin R) (z : F), ∀ d ∈ S ω, bb ω (z * d) = bb ω z) →
      (∀ (s : Fin (n + (k + k))) (z : F),
        bb (ωs (s, false)) (z * a (s, false)) = bb (ωs (s, true)) (z * a (s, true))) →
      ∀ (ω ω' : Fin R) (z z' : F), bb ω z = bb ω' z')
    (b : Fin R → F → Z) (hb : ∀ ω : Fin R, IsLocallyConstant (b ω))
    (hi : ∀ ω : Fin R, I ω → ∀ z : F, ∀ d ∈ S ω, b ω (z * d) = b ω z)
    (he : ∀ (j : Fin k) (z : F),
      b (ωs (Fin.natAdd n (Fin.castAdd k j), false)) (z * a (Fin.natAdd n (Fin.castAdd k j), false)) =
      b (ωs (Fin.natAdd n (Fin.castAdd k j), true)) (z * a (Fin.natAdd n (Fin.castAdd k j), true)))
    (ω ω' : Fin R) (hω : I ω) (hω' : I ω') (z z' : F) : b ω z = b ω' z' := by
  classical
  let bb : Fin R → F → Z := fun ω => if I ω then b ω else fun z => b (σ ω) (z * m ω)
  have e1 : ∀ ω : Fin R, I ω → bb ω = b ω := fun ω h => if_pos h
  have e2 : ∀ ω : Fin R, ¬ I ω → bb ω = fun z => b (σ ω) (z * m ω) := fun ω h => if_neg h
  have fold : ∀ f f' : Fin (n + (k + k)) × Bool, ¬ I (ωs f) →
      (σ (ωs f) = ωs f' ∧ (a f')⁻¹ * a f * m (ωs f) ∈ S (ωs f')) →
      ∀ z : F, bb (ωs f) (z * a f) = b (ωs f') (z * a f') := by
    rintro f f' hf ⟨q1, q2⟩ z
    rw [e2 _ hf]
    show b (σ (ωs f)) (z * a f * m (ωs f)) = _
    rw [q1, ← hi _ (q1 ▸ h5 _ hf) (z * a f') _ q2]
    congr 1
    group
  rw [← e1 ω hω, ← e1 ω' hω']
  refine h9 bb (fun ω => ?_) (fun ω z d hd => ?_) ?_ ω ω' z z'
  · by_cases h : I ω
    · rw [e1 ω h]
      exact hb ω
    · rw [e2 ω h]
      exact (hb _).comp_continuous (continuous_id.mul continuous_const)
  · by_cases h : I ω
    · rw [e1 ω h]
      exact hi ω h z d hd
    · rw [e2 ω h]
      show b (σ ω) (z * d * m ω) = b (σ ω) (z * m ω)
      rw [← hi _ (h5 ω h) (z * m ω) _ (h6 ω h d hd)]
      congr 1
      group
  · refine pre_fam_cases _ (fun c z => ?_) (fun j z => ?_) (fun j z => ?_)
    · by_cases h : I (ωs (Fin.castAdd (k + k) c, true))
      · have h' : ¬ I (ωs (Fin.castAdd (k + k) c, false)) := fun q => (h4 c).1 q h
        rw [fold _ _ h' (h8 c false h'), e1 _ h]
        rfl
      · rw [fold _ _ h (h8 c true h), e1 _ ((h4 c).2 h)]
        rfl
    · rw [e1 _ (h3 j false).1, e1 _ (h3 j true).1]
      exact he j z
    · obtain ⟨sw, hsw⟩ := h7 j
      rw [fold _ _ (h3 j false).2 (hsw false), fold _ _ (h3 j true).2 (hsw true)]
      cases sw
      · exact he j z
      · exact (he j z).symm
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
