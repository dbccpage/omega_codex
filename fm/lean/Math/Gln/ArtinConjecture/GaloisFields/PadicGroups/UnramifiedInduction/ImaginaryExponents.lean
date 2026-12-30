import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.ZelevinskyIrreducibility
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIrreducibility
variable {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)

theorem eq_dia_one_det (g : (lf w).G 1) : g = RamanujanSelberg.blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det g) := by
  rw [LocalCorrespondence.GenericIrreducibleCharacters.diagonal_eq_generalLinearGroup_scalar]
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.det_unique]

theorem act_eq (σ : LocalCorrespondence.Irr (lf w) 1) (c : (lf w).Kˣ →* ℂˣ) (s : ℂ) (h : σ.IsCentralCharacter c) (hc : c = nuC w s)
    (g : (lf w).G 1) (y : σ.V) : σ.π g y = ((‖g.val.det‖ : ℂ) ^ s) • y := by
  have := h (Matrix.GeneralLinearGroup.det g) y
  rw [← eq_dia_one_det w g] at this
  rw [this, hc, nuC_apply_eq_norm_cpow, Matrix.GeneralLinearGroup.val_det_apply]

theorem main_of {N : ℕ} (χ : Fin N → LocalCorrespondence.Irr (lf w) 1) (s : Fin N → ℂ) (hs0 : ∀ i, (s i).re = 0)
    (hs : ∀ i (g : (lf w).G 1) (y : (χ i).V), (χ i).π g y = ((‖g.val.det‖ : ℂ) ^ (s i)) • y) :
    (∃ σ : LocalCorrespondence.Irr (lf w) N, LocalCorrespondence.IsQuotientOfInduced χ 0 σ) ∧
    ∀ (σ : LocalCorrespondence.Irr (lf w) N) (E : (Σ _ : Fin N, Fin 1) ≃ Fin N)
      (T : ((lf w).G N → ⨂[ℂ] i, (χ i).V) →ₗ[ℂ] σ.V), Monotone (fun a => (E.symm a).1) →
      T '' LocalCorrespondence.Ind E χ 0 = Set.univ → (∀ f ∈ LocalCorrespondence.Ind E χ 0, ∀ h, T (fun g => f (g * h)) = σ.π h (T f)) →
      Set.InjOn T (LocalCorrespondence.Ind E χ 0) := by
  refine ⟨?_, ?_⟩
  · let E0 : (Σ _ : Fin N, Fin 1) ≃ Fin N :=
      (Equiv.sigmaEquivProd (Fin N) (Fin 1)).trans (Equiv.prodUnique (Fin N) (Fin 1))
    have hm : Monotone (fun a => (E0.symm a).1) := fun a b h => h
    let β : SymplecticTransfer.Blocks N := ⟨N, fun a => (E0.symm a).1, hm, fun i => ⟨E0 ⟨i, 0⟩, by simp⟩⟩
    let f : ∀ i, β.B i ≃ Fin 1 := fun i =>
      (E0.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
    have he' : ∀ i a, E0 ⟨i, a⟩ = ((f i).symm a).1 := fun i a => rfl
    obtain ⟨hne, hirr⟩ := irr_core w β χ f s hs0 hs
    exact ⟨ArtinGaloisProofs.LocalInductionIsomorphism.irrOf hne hirr,
      LocalCorrespondence.BlockQuotientDictionary.quo_to β χ f E0 he' 0 _ (AutomorphicComparison.quo_self (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _))⟩
  · intro σ E T hm hsurj hT
    let β : SymplecticTransfer.Blocks N := ⟨N, fun a => (E.symm a).1, hm, fun i => ⟨E ⟨i, 0⟩, by simp⟩⟩
    let f : ∀ i, β.B i ≃ Fin 1 := fun i =>
      (E.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
    have he' : ∀ i a, E ⟨i, a⟩ = ((f i).symm a).1 := fun i a => rfl
    obtain ⟨-, hirr⟩ := irr_core w β χ f s hs0 hs
    have hI := fun φ => LocalCorrespondence.BlockQuotientDictionary.ind_eq β χ f E he' 0 φ
    let P := ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (χ i).rp) 0
    let I : Submodule ℂ (GLv (Fin N) (lf w).v → ⨂[ℂ] i, (AutomorphicRepresentationsGL.reidx (f i) (χ i).rp).Y) :=
      LinearMap.ker T ⊓ P
    have hR : SymplecticTransfer.IsRightInvariantSpace I := by
      intro g φ hφ
      refine ⟨?_, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ g φ hφ.2⟩
      show T (fun g' => φ (g' * g)) = 0
      have h0 : T φ = 0 := hφ.1
      rw [hT φ ((hI φ).2 hφ.2) g, h0, map_zero]
    rcases hirr I inf_le_right hR with h0 | h1
    · intro a ha b hb hab
      have hmem : a - b ∈ I := ⟨by
        show T (a - b) = 0
        rw [map_sub, hab, sub_self], P.sub_mem ((hI a).1 ha) ((hI b).1 hb)⟩
      rw [h0, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    · exfalso
      obtain ⟨y, hy⟩ := @exists_ne _ (LocalCorrespondence.GenericIrreducibleCharacters.good σ).2.1 0
      have hy' : y ∈ T '' LocalCorrespondence.Ind E χ 0 := by rw [hsurj]; trivial
      obtain ⟨φ, hφ, rfl⟩ := hy'
      have hφI : φ ∈ I := h1 ▸ (hI φ).1 hφ
      exact hy hφI.1

end ArtinGaloisProofs.UnramifiedIrreducibility
