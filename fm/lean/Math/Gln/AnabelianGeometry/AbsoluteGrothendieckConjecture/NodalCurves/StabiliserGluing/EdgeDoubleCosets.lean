import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] {k k' n g m : ℕ}
  {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {α β : Fin g → F'} {x : Fin m → F'}

omit [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] in
theorem ex_cen {y z t s a b : F'} (h1 : t * y * t⁻¹ * z = 1)
    (h2 : s * (b * y * b⁻¹) * s⁻¹ * (a * z * a⁻¹) = 1) : t⁻¹ * a⁻¹ * s * b * y * (t⁻¹ * a⁻¹ * s * b)⁻¹ = y := by
  have h3 := eq_inv_of_mul_eq_one_left h2
  rw [eq_inv_of_mul_eq_one_right h1] at h3
  calc _ = t⁻¹ * a⁻¹ * (s * (b * y * b⁻¹) * s⁻¹) * a * t := by group
    _ = y := by rw [h3]; group

omit [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] in
theorem conj_eq_conj_mul_inv_of_conj_eq {y c : F'} (h : c * y * c⁻¹ = y) (a : F') : a * y * a⁻¹ = a * c⁻¹ * y * (a * c⁻¹)⁻¹ :=
  calc _ = a * c⁻¹ * (c * y * c⁻¹) * (a * c⁻¹)⁻¹ := by group
    _ = _ := by rw [h]

theorem ex_A (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hp : ProP p F') (hM : MarkSys p α β x) (hR : ex_Rel G')
    (hc : ∀ w : Fin (G'.r + 1), IsClosed (G'.D w : Set F')) (hm : ∀ b : GraphFlag k' n, MaxCyc (G'.y b))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → F')
    (h1 : ∀ b : GraphFlag k n, ∃ a : G'.D (I.σ (G.vx b)), (φ _ (G.yD b) : F') = a * G'.y (I.τ b) * (a : F')⁻¹)
    (h2 : ∀ e : Fin k, s e * φ _ (G.yD (Sum.inl (e, false))) * (s e)⁻¹ * φ _ (G.yD (Sum.inl (e, true))) = 1) :
    ∃ A : ∀ b : GraphFlag k n, G.D (G.vx b),
      (∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹) ∧
      ∀ e : Fin k, s e = φ _ (A (Sum.inl (e, true))) * ex_T G' (I.τ (Sum.inl (e, true))) *
        (φ _ (A (Sum.inl (e, false))) : F')⁻¹ := by
  choose a ha using h1
  have h3 : ∀ b : GraphFlag k n, ∃ c : G'.D (I.σ (G.vx b)), (φ _ (G.yD b) : F') = c * G'.y (I.τ b) * (c : F')⁻¹ ∧
      (∀ e : Fin k, b = Sum.inl (e, true) → c = a b) ∧ ∀ e : Fin k, b = Sum.inl (e, false) →
        s e = a (Sum.inl (e, true)) * ex_T G' (I.τ (Sum.inl (e, true))) * (c : F')⁻¹ := by
    rintro (⟨e, _ | _⟩ | j)
    · obtain ⟨a', e1⟩ := (ex_leg hL).1 (e, true)
      have e2 : I.τ (Sum.inl (e, false)) = flip (Sum.inl a') := by rw [← e1]; exact I.hfl (Sum.inl (e, true))
      have h4 := ex_T_rel hR a'
      rw [← e2, ← e1] at h4
      have h5 := h2 e
      rw [ha, ha] at h5
      have h6 := ex_cen h4 h5
      have h7 := as_norm hp hM (hm _) (s := (ex_T G' (I.τ (Sum.inl (e, true))))⁻¹ * (a (Sum.inl (e, true)) : F')⁻¹ *
        s e * a (Sum.inl (e, false))) (by rw [h6]; exact CuspGroups₂.grp_self _)
      have h8 : Cyc (G'.y (I.τ (Sum.inl (e, false)))) ≤ G'.D (I.σ (G.vx (Sum.inl (e, false)))) := by
        rw [← I.hvx]
        exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G'.hy _)) (hc _)
      refine ⟨a _ * (⟨_, h8 h7⟩ : G'.D _)⁻¹, ?_, fun _ h => by simp at h, fun e3 h => ?_⟩
      · rw [ha, Subgroup.coe_mul, Subgroup.coe_inv]
        exact conj_eq_conj_mul_inv_of_conj_eq h6 _
      · obtain rfl : e = e3 := by simpa using h
        rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
    · exact ⟨a _, ha _, fun _ _ => rfl, fun _ h => by simp at h⟩
    · exact ⟨a _, ha _, fun _ _ => rfl, fun _ h => by simp at h⟩
  choose c c1 c2 c3 using h3
  refine ⟨fun b => (φ _).symm (c b), fun b => ?_, fun e => ?_⟩
  · rw [MulEquiv.apply_symm_apply]; exact c1 b
  · rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, c2 _ e rfl]; exact c3 _ e rfl

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
