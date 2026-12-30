import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves

theorem monoidHom_ext_of_isLocallyConstant_of_dense {Q G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group G] {n : ℕ} (y : Fin n → Q)
    (hy : (Subgroup.closure (Set.range y)).topologicalClosure = ⊤) (s t : Q →* G) (hs : IsLocallyConstant s) (ht : IsLocallyConstant t)
    (h : s ∘ y = t ∘ y) : s = t := by
  have hc : IsClosed ((s.eqLocus t : Subgroup Q) : Set Q) := by
    have h1 : IsOpen ((fun q => (s q, t q)) ⁻¹' {p : G × G | p.1 ≠ p.2}) := (hs.prodMk ht) _
    rw [← isOpen_compl_iff]
    exact h1
  have hle : Subgroup.closure (Set.range y) ≤ s.eqLocus t := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  have h2 := Subgroup.topologicalClosure_minimal _ hle hc
  rw [hy] at h2
  ext q
  exact h2 (Subgroup.mem_top q)

theorem punctured_curve_extension_holds : HB' := by
  intro P Q _ _ _ _ _ n x y R hR hx hy
  rw [hR] at hx ⊢
  intro G _ _ hG a
  choose T hT _ using fun b => (hx G hG b)
  have hinj : Function.Injective fun b : Fin n → G => (T b : Q → G) ∘ y := by
    intro b c h
    have := monoidHom_ext_of_isLocallyConstant_of_dense y hy _ _ (hT b).1 (hT c).1 h
    rw [← (hT b).2, ← (hT c).2, this]
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj a
  refine ⟨T b, ⟨(hT b).1, hb⟩, fun t ht => monoidHom_ext_of_isLocallyConstant_of_dense y hy _ _ ht.1 (hT b).1 (ht.2.trans hb.symm)⟩

end ProPGrothendieck.HyperbolicCurves
