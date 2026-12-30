import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.CoboundaryConstruction

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem E_rel {n : ℕ} :
    Multiplicative.toAdd ((FreeGroup.lift fun j : ProPSurfaceGroupDuality.Gen 0 (n + 1) =>
      Multiplicative.ofAdd (if j = ProPSurfaceGroupDuality.gx (Fin.last n) then (1 : ℤ_[p]) else 0))
        (ProPSurfaceGroupDuality.surfaceRelator₄ fun j : ProPSurfaceGroupDuality.Gen 0 (n + 1) => FreeGroup.of j)) = 1 := by
  rw [surfaceRelator_genus_zero_eq_prod, map_mul, map_list_prod, List.map_ofFn]
  rw [List.prod_eq_one]
  · simp
  · intro y hy
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    simp [Fin.castSucc_ne_last]

theorem exists_coboundary_eq_mul_of_free_proP {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ)) (l l' : Φ → ℤ_[p])
    (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') :
    ∃ z : Φ → ℤ_[p], Continuous z ∧ ∀ y y' : Φ, z (y * y') = z y + z y' + l y * l' y' := by
  classical
  obtain ⟨n, x, hx⟩ := hF
  have ha : ∀ y y' : Φ, l (y * y') = l y + l y' := fun y y' =>
    hl.2 y (Subgroup.mem_top _) y' (Subgroup.mem_top _)
  have ha' : ∀ y y' : Φ, l' (y * y') = l' y + l' y' := fun y y' =>
    hl'.2 y (Subgroup.mem_top _) y' (Subgroup.mem_top _)
  have hc : Continuous l := by
    have := hl.1
    rwa [Subgroup.coe_top, continuousOn_univ] at this
  have hc' : Continuous l' := by
    have := hl'.1
    rwa [Subgroup.coe_top, continuousOn_univ] at this
  have hl1 : l 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  let s := puncturedSphereGenerators x
  let H := freeGroupHeisenbergHom p s l l'
  let E : FreeGroup (ProPSurfaceGroupDuality.Gen 0 (n + 1)) →* Multiplicative ℤ_[p] :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (if j = ProPSurfaceGroupDuality.gx (Fin.last n) then (1 : ℤ_[p]) else 0)
  let w0 : ℤ_[p] := (H (ProPSurfaceGroupDuality.surfaceRelator₄ fun j => FreeGroup.of j)).z
  let Z : FreeGroup (ProPSurfaceGroupDuality.Gen 0 (n + 1)) → ℤ_[p] := fun v => (H v).z - w0 * Multiplicative.toAdd (E v)
  obtain ⟨z, hzc, hz, -⟩ := AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections.twistedExtension_sections_exist p Φ 0 (n + 1) s hP (presentation_puncturedSphereGenerators p x hx) ℤ_[p]
    (AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality.naturality_lemma1 (p := p)) 1
    (by simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const)
    (fun v w => l v * l' w) ((hc.comp continuous_fst).mul (hc'.comp continuous_snd))
    (by simp only [hl1, zero_mul])
    (by
      intro v w y
      simp only [MonoidHom.one_apply, Units.val_one, one_mul, ha, ha']
      ring)
    Z
    (by
      intro v w
      show (H (v * w)).z - w0 * Multiplicative.toAdd (E (v * w)) =
        ((H v).z - w0 * Multiplicative.toAdd (E v)) +
          (((1 : Φ →* ℤ_[p]ˣ) (FreeGroup.lift s v) : ℤ_[p])) *
            ((H w).z - w0 * Multiplicative.toAdd (E w)) + l (FreeGroup.lift s v) * l' (FreeGroup.lift s w)
      rw [freeGroupHeisenbergHom_z_mul p s l l' ha ha' v w, map_mul E, toAdd_mul]
      simp only [MonoidHom.one_apply, Units.val_one, one_mul]
      ring)
    (by
      show (H (ProPSurfaceGroupDuality.surfaceRelator₄ fun j => FreeGroup.of j)).z -
        w0 * Multiplicative.toAdd (E (ProPSurfaceGroupDuality.surfaceRelator₄ fun j => FreeGroup.of j)) = 0
      rw [E_rel p, mul_one, sub_self])
  refine ⟨z, hzc, fun y y' => ?_⟩
  have := hz y y'
  simpa only [MonoidHom.one_apply, Units.val_one, one_mul] using this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
