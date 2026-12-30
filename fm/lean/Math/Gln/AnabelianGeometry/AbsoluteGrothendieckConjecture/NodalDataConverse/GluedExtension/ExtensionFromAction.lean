import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.NormalizingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
noncomputable section

section
variable {H F Γ : Type} [Group H] [Group F] [Group Γ] (ρ : H →* MulAut F) (σ : H →* Γ) (c : σ.ker →* F)

theorem am_ext' {a b : galoisSemidirect ρ} (h1 : galoisSemidirectLeft ρ a = galoisSemidirectLeft ρ b) (h2 : galoisSemidirectRight ρ a = galoisSemidirectRight ρ b) : a = b :=
  (galoisSemidirectEquivProd ρ).injective (Prod.ext h1 h2)
theorem am_sl_inv (a : galoisSemidirect ρ) : galoisSemidirectLeft ρ a⁻¹ = ρ (galoisSemidirectRight ρ a)⁻¹ (galoisSemidirectLeft ρ a)⁻¹ := rfl

def am_n (hc : ∀ (h : σ.ker) (f : F), ρ h f = c h * f * (c h)⁻¹) : σ.ker →* galoisSemidirect ρ :=
  MonoidHom.mk' (fun h => semidirectMk ρ (c h)⁻¹ h) fun a b => am_ext' ρ (by
    change (c (a * b))⁻¹ = (c a)⁻¹ * ρ a (c b)⁻¹
    rw [hc, map_mul]; group) rfl

theorem am_n_normal (hc : ∀ (h : σ.ker) (f : F), ρ h f = c h * f * (c h)⁻¹)
    (he : ∀ (g : H) (h : σ.ker), c (MulAut.conjNormal g h) = ρ g (c h)) : (am_n ρ σ c hc).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨h, rfl⟩ x
  refine ⟨MulAut.conjNormal (galoisSemidirectRight ρ x) h, am_ext' ρ ?_ ?_⟩
  · change (c (MulAut.conjNormal (galoisSemidirectRight ρ x) h))⁻¹ =
      galoisSemidirectLeft ρ x * ρ (galoisSemidirectRight ρ x) (c h)⁻¹ * ρ (galoisSemidirectRight ρ x * h) (ρ (galoisSemidirectRight ρ x)⁻¹ (galoisSemidirectLeft ρ x)⁻¹)
    have e := hc (MulAut.conjNormal (galoisSemidirectRight ρ x) h) (galoisSemidirectLeft ρ x)⁻¹
    rw [MulAut.conjNormal_apply, map_mul, MulAut.mul_apply] at e
    rw [e, he, map_inv]; group
  · simp only [map_mul, map_inv]
    rfl
end

theorem am_ext {H F Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (ρ : H →* MulAut F) (σ : H →* Γ) (c : σ.ker →* F) (hA : Continuous fun q : H × F => ρ q.1 q.2)
    (hσ : Continuous σ) (hs : Function.Surjective σ) (hcc : Continuous c)
    (hc : ∀ (h : σ.ker) (f : F), ρ h f = c h * f * (c h)⁻¹)
    (he : ∀ (g : H) (h : σ.ker), c (MulAut.conjNormal g h) = ρ g (c h)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (j : F →* π.ker) (l : H →* E),
      Continuous π ∧ Function.Surjective π ∧ Continuous j ∧ Function.Bijective j ∧ Continuous l ∧
      (∀ h : H, π (l h) = σ h) ∧ (∀ h : σ.ker, l h = j (c h)) ∧
      ∀ (h : H) (f : F), l h * j f = j (ρ h f) * l h := by
  have := isTopologicalGroup_galoisSemidirect ρ hA
  have : CompactSpace (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.compactSpace
  have : T2Space (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.t2Space
  have : TotallyDisconnectedSpace (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.totallyDisconnectedSpace
  have : CompactSpace σ.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hσ : IsClosed (σ.ker : Set H)).isCompact
  have hmk : Continuous fun q : F × H => semidirectMk ρ q.1 q.2 := (semidirectHomeomorph ρ).symm.continuous
  let N := (am_n ρ σ c hc).range
  have : N.Normal := am_n_normal ρ σ c hc he
  have hN : IsClosed (N : Set (galoisSemidirect ρ)) :=
    (isCompact_range (hmk.comp (hcc.inv.prodMk continuous_subtype_val))).isClosed
  have hT : TotallyDisconnectedSpace (galoisSemidirect ρ ⧸ N) := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ N hN
  let r := QuotientGroup.mk' N
  have hr : Continuous r := continuous_quotient_mk'
  let π : galoisSemidirect ρ ⧸ N →* Γ := QuotientGroup.lift N (σ.comp (galoisSemidirectRight ρ)) (by
    rintro _ ⟨h, rfl⟩
    exact h.2)
  have hπ : ∀ x, π (r x) = σ (galoisSemidirectRight ρ x) := fun _ => rfl
  let il : F →* galoisSemidirect ρ := SemidirectProduct.inl
  let ir : H →* galoisSemidirect ρ := SemidirectProduct.inr
  let j : F →* π.ker := (r.comp il).codRestrict _ fun f => (hπ _).trans (map_one σ)
  have hl : ∀ h : σ.ker, r (ir h) = r (il (c h)) := fun h => by
    symm
    refine QuotientGroup.eq.2 ⟨h, am_ext' ρ ?_ ?_⟩
    · change (c h)⁻¹ = ρ 1⁻¹ (c h)⁻¹ * ρ 1⁻¹ 1
      simp
    · change (h : H) = 1⁻¹ * h
      simp
  refine ⟨galoisSemidirect ρ ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT, π, j,
    r.comp ir, ?_, fun g => ?_, ?_, ⟨?_, ?_⟩, ?_, fun _ => rfl, hl, fun h f => ?_⟩
  · exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 (hσ.comp (sr_cont ρ))
  · obtain ⟨h, rfl⟩ := hs g
    exact ⟨r (ir h), rfl⟩
  · exact (hr.comp (hmk.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  · refine (injective_iff_map_eq_one j).2 fun f hf => ?_
    obtain ⟨h, hh⟩ := (QuotientGroup.eq_one_iff (il f)).1 (congrArg Subtype.val hf)
    have h1 : h = 1 := Subtype.ext (congrArg (galoisSemidirectRight ρ) hh)
    have h2 : (c h)⁻¹ = f := congrArg (galoisSemidirectLeft ρ) hh
    rw [← h2, h1, map_one, inv_one]
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine ⟨galoisSemidirectLeft ρ x * c ⟨galoisSemidirectRight ρ x, hx⟩, Subtype.ext ?_⟩
    change r (il (galoisSemidirectLeft ρ x * c ⟨galoisSemidirectRight ρ x, hx⟩)) = r x
    rw [map_mul, map_mul, ← hl, ← map_mul]
    exact congrArg r (SemidirectProduct.inl_left_mul_inr_right x)
  · exact hr.comp (hmk.comp (continuous_const.prodMk continuous_id))
  · change r (ir h) * r (il f) = r (il (ρ h f)) * r (ir h)
    rw [← map_mul, ← map_mul]
    congr 1
    refine am_ext' ρ ?_ ?_
    · change 1 * ρ h f = ρ h f * ρ 1 1
      simp
    · change h * 1 = 1 * h
      simp

end
end AbsoluteGrothendieck.NodalDataConverse
