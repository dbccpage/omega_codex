import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k k' n : ℕ}
  {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n}

theorem ex_inv (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hP : G'.IsProPPresentation p) (hR : ex_Rel G) (hp : ProP p F)
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (hφ : ∀ v : Fin (G.r + 1), Continuous (φ v).symm)
    (A : ∀ b : GraphFlag k n, G.D (G.vx b))
    (hy : ∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹) :
    ∃ (ψ : F' →* F) (q : Fin (G'.r + 1) → F), Continuous ψ ∧
      (∀ (v : Fin (G.r + 1)) (d : G.D v), ψ (φ v d) = q (I.σ v) * d * (q (I.σ v))⁻¹) ∧
      ∀ a : Fin k × Bool, ψ (ex_T G' (I.τ (Sum.inl a))) = q (I.σ (G.vx (Sum.inl a))) *
        ((A (Sum.inl a) : F)⁻¹ * ex_T G (Sum.inl a) * A (flip (Sum.inl a))) *
        (q (I.σ (G.vx (flip (Sum.inl a)))))⁻¹ := by
  have h0 : ∀ w : Fin (G'.r + 1), ∃ χ : G'.D w →* F, Continuous χ ∧
      ∀ (v : Fin (G.r + 1)) (d : G.D v) (d' : G'.D w), I.σ v = w → (d' : F') = φ v d → χ d' = d := fun w => by
    obtain ⟨v, rfl⟩ := I.σ.surjective w
    refine ⟨(G.D v).subtype.comp (φ v).symm.toMonoidHom, continuous_subtype_val.comp (hφ v),
      fun v1 d d' h e => ?_⟩
    obtain rfl := I.σ.injective h
    obtain rfl : d' = φ v1 d := Subtype.ext e
    exact congrArg Subtype.val ((φ v1).symm_apply_apply d)
  choose χ hχ hs using h0
  let S : GraphFlag k n → F := fun b => (A b : F)⁻¹ * ex_T G b * A (flip b)
  have hS : ∀ b : GraphFlag k n, S (flip b) = (S b)⁻¹ := fun b => by
    have e : (A (flip (flip b)) : F) = A b := congrArg (fun b => (A b : F)) (graphFlag_flip_flip b)
    change (A (flip b) : F)⁻¹ * ex_T G (flip b) * A (flip (flip b)) = ((A b : F)⁻¹ * ex_T G b * A (flip b))⁻¹
    rw [e, ex_T_flip]; group
  have h1 : ∀ (b : GraphFlag k n) (b' : GraphFlag k' n), I.τ b = b' → χ _ (G'.yD b') = (A b : F)⁻¹ * G.y b * A b := by
    rintro b _ rfl
    refine hs _ (G.vx b) ((A b)⁻¹ * G.yD b * A b) _ (I.hvx b).symm ?_
    rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hy]
    change G'.y (I.τ b) = _
    group
  have hc : G'.Cmp χ fun e => S (I.τ.symm (Sum.inl (e, true))) := fun e => by
    obtain ⟨a, ha⟩ := (ex_leg hL).2 (e, true)
    have hb : I.τ (flip (Sum.inl a)) = Sum.inl (e, false) := by rw [I.hfl, ha]; rfl
    have h2 := ex_T_rel hR a
    change S (I.τ.symm (Sum.inl (e, true))) * _ * (S (I.τ.symm (Sum.inl (e, true))))⁻¹ * _ = 1
    rw [h1 _ _ ha, h1 _ _ hb, ← ha, Equiv.symm_apply_apply, eq_inv_of_mul_eq_one_right h2]
    simp only [S]; group
  obtain ⟨⟨ψ, q⟩, ⟨hψ, -, o1, o2⟩, -⟩ := hP F hp χ _ hχ hc
  refine ⟨ψ, q, hψ, fun v d => ?_, fun a => ?_⟩
  · exact (o1 _ (φ v d)).trans (by rw [hs _ v d _ rfl rfl])
  · obtain ⟨a', ha⟩ := (ex_leg hL).1 a
    have h3 := ex_half (Q := fun b' : GraphFlag k' n => ψ (ex_T G' b') =
        q (G'.vx b') * S (I.τ.symm b') * (q (G'.vx (flip b')))⁻¹) (fun b' h => by
      obtain ⟨b, rfl⟩ := I.τ.surjective b'
      rw [Equiv.symm_apply_apply] at h
      rw [ex_T_flip, map_inv, h, graphFlag_flip_flip, ← I.hfl, Equiv.symm_apply_apply, hS]; group) o2 a'
    rw [← ha, Equiv.symm_apply_apply, ← I.hfl, I.hvx, I.hvx] at h3
    exact h3

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
