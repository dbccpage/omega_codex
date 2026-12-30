import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable (A : Type) {G Γ : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  [CommGroup Γ] [TopologicalSpace Γ] {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p Γ] [PComplete p A] (π : G →ₜ* Γ)

noncomputable def shear : Iwasawa A G →ₐ[A] Iwasawa (Iwasawa A Γ) G :=
  (prodEquiv A Γ G).toAlgHom.comp (push A (π.prod (.id G)))

@[simp] theorem shear_of (g : G) :
    shear A π (of A g) = algebraMap (Iwasawa A Γ) _ (of A (π g)) * of (Iwasawa A Γ) g := by
  simp [shear]

variable {A} [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

theorem aug_shear (x : Iwasawa A G) : aug _ G (shear A π x) = push A π x := by
  have : (push A π).toRingHom = (aug _ G).toRingHom.comp (shear A π).toRingHom :=
    ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
      (fun g h => by simpa using h.map (aug A Γ))
      (fun a => by simp [Iwasawa.algebraMap_apply (R := A) (A := Iwasawa A Γ)]) fun x => by simp
  exact congr($this x).symm

theorem mapCoeff_aug_shear (x : Iwasawa A G) : mapCoeff G (aug A Γ).toRingHom (shear A π x) = x := by
  have : RingHom.id _ = (mapCoeff G (aug A Γ).toRingHom).comp (shear A π).toRingHom :=
    ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
      (fun g h => by simpa using h.map (aug A G))
      (fun a => by simp [Iwasawa.algebraMap_apply (R := A) (A := Iwasawa A Γ)]) fun x => by simp
  exact congr($this x).symm

theorem isPrimitive_shear {θ : Iwasawa A G} (h : IsPrimitive θ) : IsPrimitive (shear A π θ) := by
  have : IsLocalHom (aug A Γ).toRingHom := ⟨fun x => (isUnit_iff (p := p) x).2⟩
  rwa [← isPrimitive_mapCoeff (p := p) (aug A Γ).toRingHom, mapCoeff_aug_shear]

variable (A) in
theorem exists_series [Fact p.Prime] [IsMulTorsionFree Γ] :
    ∃ (n : ℕ) (Φ : MvPowerSeries (Fin n) (Iwasawa A G) ≃+* Iwasawa (Iwasawa A Γ) G),
      ∀ x, Φ (MvPowerSeries.C x) = shear A π x := by
  obtain ⟨n, ⟨b⟩⟩ := IsFiniteZpModule.exists_basis (p := p) Γ
  let e : G × Γ ≃ₜ* Γ × G :=
    { toFun x := (x.2 * π x.1, x.1)
      invFun x := (x.2, x.1 / π x.2)
      left_inv x := by simp
      right_inv x := by simp
      map_mul' x y := by simp [mul_mul_mul_comm]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨n, (coords (Iwasawa A G) b).symm.toRingEquiv.trans
    ((prodEquiv A G Γ).symm.trans ((pushEquiv A e).trans (prodEquiv A Γ G))).toRingEquiv, fun x => ?_⟩
  have h1 : (coords (Iwasawa A G) b).symm (MvPowerSeries.C x) = algebraMap _ _ x :=
    (coords (Iwasawa A G) b).symm.commutes x
  have h2 : (e : G × Γ →ₜ* Γ × G).comp (.inl G Γ) = π.prod (.id G) :=
    ContinuousMonoidHom.ext fun g => Prod.ext (one_mul _) rfl
  rw [← prodEquiv_push_inl (p := p)] at h1
  simp [h1, push_push, h2, shear]

end ArtinSoluble.R.Divides
