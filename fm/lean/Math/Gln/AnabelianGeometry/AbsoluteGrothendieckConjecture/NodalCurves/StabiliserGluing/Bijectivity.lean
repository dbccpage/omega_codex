import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.InverseMap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n}

theorem ex_bij (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hP : G.IsProPPresentation p) (hP' : G'.IsProPPresentation p) (hR : ex_Rel G)
    (hR' : ex_Rel G') (hp : ProP p F) (hp' : ProP p F')
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (hφ : ∀ v : Fin (G.r + 1), Continuous (φ v).symm)
    (A : ∀ b : GraphFlag k n, G.D (G.vx b))
    (hy : ∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹)
    (ψ : F →* F') (q : Fin (G.r + 1) → F') (hψ : Continuous ψ)
    (hd : ∀ (v : Fin (G.r + 1)) (d : G.D v), ψ d = q v * φ v d * (q v)⁻¹)
    (ht : ∀ e : Fin k, ψ (G.t e) = q (G.vt e) * (φ _ (A (Sum.inl (e, true))) * ex_T G' (I.τ (Sum.inl (e, true))) *
      (φ _ (A (Sum.inl (e, false))) : F')⁻¹) * (q (G.vo e))⁻¹) : Function.Bijective ψ := by
  obtain ⟨χ, r, hχ, c1, c2⟩ := ex_inv I hL hP' hR hp φ hφ A hy
  have ht1 := ex_half (Q := fun b : GraphFlag k n => ψ (ex_T G b) = q (G.vx b) * (φ _ (A b) * ex_T G' (I.τ b) *
      (φ _ (A (flip b)) : F')⁻¹) * (q (G.vx (flip b)))⁻¹) (fun b h => by
    have e : (φ _ (A (flip (flip b))) : F') = φ _ (A b) := congrArg (fun b => (φ _ (A b) : F')) (graphFlag_flip_flip b)
    have e1 : q (G.vx (flip (flip b))) = q (G.vx b) := by rw [graphFlag_flip_flip]
    rw [ex_T_flip, map_inv, h, e, e1, I.hfl, ex_T_flip]; group) ht
  constructor
  · have h := (ex_uniq hP hR hp (MonoidHom.id F) (χ.comp ψ) continuous_id (hχ.comp hψ)
      (fun v => χ (q v) * r (I.σ v)) (fun v d hd1 => by
        change χ (ψ d) = _ * d * _
        rw [hd v ⟨d, hd1⟩, map_mul, map_mul, map_inv, c1]; group) (fun e => by
        change χ (ψ (G.t e)) = _ * G.t e * _
        rw [ht, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, c1, c1, c2]
        change _ * (_ * (_ * (_ * G.t e * (A (Sum.inl (e, false)) : F)) * (r (I.σ (G.vo e)))⁻¹) * _) * _ = _
        simp only [CuspidalGraphOfGroups.vt, CuspidalGraphOfGroups.vo]; group)).2
    refine (injective_iff_map_eq_one ψ).2 fun f hf => ?_
    have h1 : χ (ψ f) = _ * f * _ := h f
    rw [hf, map_one] at h1
    exact conj_eq_one_iff.1 h1.symm
  · have h := (ex_uniq hP' hR' hp' (MonoidHom.id F') (ψ.comp χ) continuous_id (hψ.comp hχ)
      (fun w => ψ (r w) * q (I.σ.symm w)) (fun w d hd1 => by
        obtain ⟨v, rfl⟩ := I.σ.surjective w
        obtain ⟨d1, e⟩ := (φ v).surjective ⟨d, hd1⟩
        obtain rfl : (φ v d1 : F') = d := congrArg Subtype.val e
        change ψ (χ (φ v d1)) = _ * (φ v d1 : F') * _
        rw [c1, map_mul, map_mul, map_inv, hd, Equiv.symm_apply_apply]; group) (fun e => by
        obtain ⟨a, ha⟩ := (ex_leg hL).2 (e, true)
        have e1 : G'.vt e = I.σ (G.vx (Sum.inl a)) := by rw [← I.hvx, ha]; rfl
        have e2 : G'.vo e = I.σ (G.vx (flip (Sum.inl a))) := by rw [← I.hvx, I.hfl, ha]; rfl
        have e3 : G'.t e = ex_T G' (I.τ (Sum.inl a)) := by rw [ha]; rfl
        change ψ (χ (G'.t e)) = _ * G'.t e * _
        rw [e1, e2, e3, c2, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hd, hd, ht1,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]; group)).2
    intro f
    obtain ⟨c, hc⟩ : ∃ c : F', ∀ f : F', ψ (χ f) = c * f * c⁻¹ := ⟨_, h⟩
    exact ⟨χ (c⁻¹ * f * c), by rw [hc]; group⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
