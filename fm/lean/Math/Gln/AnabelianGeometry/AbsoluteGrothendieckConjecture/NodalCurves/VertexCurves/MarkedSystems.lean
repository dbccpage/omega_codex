import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.CuspsAndCapping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']

theorem marked_system_map_homeomorphic_iso (φ : F ≃* F') (hφ : Continuous φ) (hψ : Continuous φ.symm) {g n : ℕ}
    {α β : Fin g → F} {x : Fin n → F} (h : MarkSys p α β x) :
    MarkSys p (fun i : Fin g => φ (α i)) (fun i : Fin g => φ (β i)) (fun c : Fin n => φ (x c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · have e := AbsoluteGrothendieck.CurveSurfaceGroup.as_rel_map φ.toMonoidHom α β x
    rw [h3, map_one] at e
    exact e.symm
  · intro P _ _ hPp a b ξ hr
    obtain ⟨t, ⟨ht1, ht2, ht3, ht4⟩, hu⟩ := h4 P hPp a b ξ hr
    refine ⟨t.comp φ.symm.toMonoidHom, ⟨ht1.comp_continuous hψ, fun i => ?_, fun i => ?_, fun c => ?_⟩,
      fun t' ht' => ?_⟩
    · simp [ht2]
    · simp [ht3]
    · simp [ht4]
    · obtain ⟨h1', h2', h3', h4'⟩ := ht'
      have e : t'.comp φ.toMonoidHom = t :=
        hu _ ⟨h1'.comp_continuous hφ, fun i => h2' i, fun i => h3' i, fun c => h4' c⟩
      ext y
      rw [← e]
      simp

theorem proP_map [CompactSpace F] [TotallyDisconnectedSpace F] (φ : F ≃* F') (hφ : Continuous φ)
    (hψ : Continuous φ.symm) (hP : ProP p F) : ProP p F' :=
  AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.proP_ind p φ.symm.toMonoidHom
    (Function.LeftInverse.isEmbedding (f := φ) (fun y => φ.apply_symm_apply y) hφ hψ).isInducing hP
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem padic_pow_in_closed_subgroup {D : Subgroup F} (hD : IsClosed (D : Set F)) {y w : D} {u : ℤ_[p]}
    (h : IsPadicPower₄ p (y : F) u (w : F)) : IsPadicPower₄ p y u w := by
  obtain ⟨e, he, he1, heu⟩ := h
  have hsub : ∀ a, e a ∈ D := by
    have hc : Cyc (y : F) ≤ D :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 y.2) hD
    intro a
    have : e a ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
      have h0 : IsPadicPower₄ p (e (Multiplicative.ofAdd 1)) (Multiplicative.toAdd a) (e a) := ⟨e, he, rfl, rfl⟩
      exact power_mem_aux h0
    rw [he1] at this
    exact hc this
  refine ⟨e.codRestrict D hsub, he.subtype_mk _, Subtype.ext he1, Subtype.ext heu⟩
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem marked_extension_of_cyclotomic_powers [T2Space E] (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker)
    (h : ∀ (c : Fin n) (e : E), ∃ t w : π.ker,
      IsPadicPower₄ p (x c) ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) w ∧ e * (x c : E) * e⁻¹ = ((t * w * t⁻¹ : π.ker) : E)) :
    CrossedProductExtension.IsMarkedExtension p π x := by
  intro c
  obtain ⟨t0, w0, hw0, -⟩ := h c 1
  obtain ⟨u, hu, hu1, -⟩ := padicPower_one_self hw0
  refine ⟨u, hu, hu1, fun e => ?_⟩
  obtain ⟨t, w, hw, he⟩ := h c e
  refine ⟨t, he.trans ?_⟩
  rw [padicPower_unique hw ⟨u, hu, hu1, rfl⟩]
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
