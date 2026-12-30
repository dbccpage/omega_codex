import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.UniqueLifting
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinAllFields.RelPerf
open Function ArtinSoluble Iwasawa

theorem group_ext {Γ R : Type} [CommGroup Γ] [Semiring R] {x y : MonoidAlgebra ℤ Γ →+* R} :
    x = y ↔ ∀ g, x (.single g 1) = y (.single g 1) :=
  ⟨fun h _ => by rw [h], fun h => MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext h)⟩

theorem lift_comp {Γ B C : Type} [CommGroup Γ] [CommRing B] [CommRing C] (δ : Γ →* B) (g : B →+* C) :
    (MonoidAlgebra.lift ℤ C Γ (g.toMonoidHom.comp δ)).toRingHom = g.comp (MonoidAlgebra.lift ℤ B Γ δ).toRingHom := by
  simp [group_ext]

theorem exists_unram {p n : ℕ} [Fact p.Prime] (A : Type) {Γ T : Type} [CommRing A] [PComplete p A] [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup T] [TopologicalSpace T] [DiscreteTopology T] [IsFiniteZpModule p T] (e : Γ ≃ₜ* T × Multiplicative (Fin n → ℤ_[p])) :
    ∃ (u : MvPolynomial (Fin n) (Iwasawa A T) →+* MonoidAlgebra A Γ) (Φ : MvPowerSeries (Fin n) (Iwasawa A T) ≃+* Iwasawa A Γ), Unram p u ∧
      (MonoidAlgebra.lift A (Iwasawa A Γ) Γ (of A)).toRingHom.comp u = Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
  obtain ⟨Ψ, hΨ⟩ := exists_coords (Iwasawa A T) (ContinuousMulEquiv.refl (Multiplicative (Fin n → ℤ_[p])))
  replace hΨ (i) : Ψ (of _ (.ofAdd (Pi.single i 1))) = 1 + .X i := hΨ i
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Iwasawa A Γ ≃ₐ[A] MvPowerSeries (Fin n) (Iwasawa A T),
      ∀ g, Φ (of A (e.symm g)) = algebraMap _ _ (of A g.1) * Ψ (of _ g.2) :=
    ⟨((pushEquiv A e).trans (prodEquiv A _ _)).trans (Ψ.restrictScalars A), fun g => by simp [pushEquiv_apply]⟩
  obtain ⟨j, hj⟩ : ∃ j : Iwasawa A T →ₐ[A] MonoidAlgebra A Γ, ∀ t, j (of A t) = .single (e.symm (t, 1)) 1 :=
    ⟨toGroupRing A (e.symm.toMonoidHom.comp (.inl _ _)) (isOpen_discrete _), toGroupRing_of _ _⟩
  have sur : Surjective (MonoidAlgebra.lift A (Iwasawa A T) T (of A)) := fun x => by
    have : (toGroupRing A (.id T) (isOpen_discrete _)).comp (MonoidAlgebra.lift A (Iwasawa A T) T (of A)) = .id _ _ :=
      (MonoidAlgebra.lift A _ T).symm.injective (MonoidHom.ext fun t => by simp [toGroupRing_of])
    exact ⟨toGroupRing A (.id T) (isOpen_discrete _) x, toGroupRing_bijective.1 (AlgHom.congr_fun this _)⟩
  have c : Φ.toAlgHom.comp ((MonoidAlgebra.lift A (Iwasawa A Γ) Γ (of A)).comp j) = IsScalarTower.toAlgHom _ _ _ :=
    (AlgHom.cancel_right sur).1 ((MonoidAlgebra.lift A _ T).symm.injective (MonoidHom.ext fun t => by simp [hj, hΦ]))
  refine ⟨MvPolynomial.eval₂Hom j.toRingHom fun i => .single (e.symm (1, .ofAdd (Pi.single i 1))) 1 - 1, Φ.symm.toRingEquiv, ?_,
    MvPolynomial.ringHom_ext (fun a => Φ.eq_symm_apply.2 ?_) fun i => Φ.eq_symm_apply.2 (by simp [hΦ, hΨ])⟩
  · intro S h0 h1 _ b
    let N := S.toSubmonoid.comap ((MonoidAlgebra.of A Γ).comp e.symm.toMonoidHom)
    have mem (g) : g ∈ N ↔ MonoidAlgebra.single (e.symm g) 1 ∈ S := Iff.rfl
    have all (g) : g ∈ N := by
      choose w hw using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (g.2.toAdd i))
      have : g = (g.1, 1) * (∏ i, (1, .ofAdd (Pi.single i 1)) ^ (g.2.toAdd i).appr 1) * (1, .ofAdd w) ^ p := by
        refine Prod.ext (by simp [Prod.fst_prod]) (Multiplicative.toAdd.injective (funext fun i => ?_))
        simpa [Prod.snd_prod, Pi.single_apply] using sub_eq_iff_eq_add'.1 (hw i)
      rw [this]
      refine mul_mem (mul_mem ((mem _).2 ?_) (prod_mem fun i _ => pow_mem ((mem _).2 ?_) _)) ?_
      · simpa [hj] using h0 (.C (of A g.1))
      · simpa using h0 (.X i + 1)
      · rw [Submonoid.mem_comap, map_pow]; exact h1 _
    refine MonoidAlgebra.induction_on b (fun g => by simpa [mem] using all (e g)) (fun _ _ => add_mem) fun a b hb => ?_
    rw [Algebra.smul_def, ← j.commutes]
    exact mul_mem (by have := h0 (.C (algebraMap A _ a)); rwa [MvPolynomial.eval₂Hom_C] at this) hb
  · simpa [MvPowerSeries.algebraMap_apply] using AlgHom.congr_fun c a

end ArtinAllFields.RelPerf
