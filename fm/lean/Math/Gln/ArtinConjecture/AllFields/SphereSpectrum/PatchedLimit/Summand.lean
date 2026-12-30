import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FittingDecomposition
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)

theorem exists_proj {Λ Λ' R R' : Type} [CommRing Λ] [CommRing Λ'] [CommRing R] [CommRing R'] [CA.IsCNL R] [CA.IsCNL R'] {x : Λ →+* R}
    {x' : Λ' →+* R'} {φ : Λ →+* Λ'} {Y : OperatorCalculus.Cx Λ} {Y' : OperatorCalculus.Cx Λ'} {z : End Y} (m : OperatorCalculus.Summand x z) (h : OperatorCalculus.Riesz ((residue R).comp x) z)
    (L : OperatorCalculus.Lift φ Y Y') (g : R →+* R') [IsLocalHom g] (e : x'.comp φ = g.comp x) (z' : End Y')
    (cg : OperatorCalculus.Null ((residue R').comp x') (L.map z - z' : End Y')) :
    ∃ π : (OperatorCalculus.tens x').cx.obj Y' ⟶ (OperatorCalculus.tens g).cx.obj m.P, ∀ {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
      {ρ : R' →+* Module.End A V}, (∀ r ∈ maximalIdeal R', IsNilpotent (ρ r)) → ∀ {X N : DGModule A} {b b'},
      IsTens ρ ((OperatorCalculus.tens x').cx.obj Y') X b → IsTens ρ ((OperatorCalculus.tens g).cx.obj m.P) N b' → ∀ (w : X →ₗ[A] X) (f : X →ₗ[A] N),
      (∀ n y v, w (b n y v) = b n ((((OperatorCalculus.tens x').cx.map z').f n).hom y) v) → (∀ n y v, f (b n y v) = b' n ((π.f n).hom y) v) →
      Pat.Fitting w ∧ Pat.Localises w f := by
  have rz : OperatorCalculus.Riesz ((residue R').comp x') (L.map z) := L.riesz (by rw [RingHom.comp_assoc, e]; exact h.map (ResidueField.map g))
  obtain ⟨m₁, -⟩ := OperatorCalculus.exists_summand rz
  obtain ⟨m', -⟩ := OperatorCalculus.exists_summand (rz.congr cg)
  obtain ⟨k₁, -⟩ := m.baseChange L e (by rw [maximalIdeal_comap]; exact h) m₁
  obtain ⟨k₂, -⟩ := OperatorCalculus.Model.equiv m₁ m' Ideal.IsPrime.ne_top' (by
    rw [← Functor.map_sub]; exact fun i => (OperatorCalculus.hat x').rankAt (cg i))
  let k := k₁.trans k₂
  let θ : (OperatorCalculus.tens x').cx.obj Y' ⟶ (OperatorCalculus.hat x').cx.obj Y' := ⟨fun _ => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal R') _), fun _ _ _ => rfl⟩
  refine ⟨θ ≫ m'.π ≫ k.inv, fun {A V} _ _ _ ρ nil X N b b' t t' w f hw hf => ?_⟩
  have fg : (maximalIdeal R').FG := IsNoetherian.noetherian _
  have rad : maximalIdeal R' ≤ (RingHom.ker ρ).radical := fun r m => (nil r m).imp fun n e => (map_pow ρ r n).trans e
  obtain ⟨j, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad fg
  have ker (n) := AdicCompletion.pow_smul_top_eq_ker_eval (M := ((OperatorCalculus.tens x').cx.obj Y').X n) (n := j) fg
  obtain ⟨c, s, hc⟩ := FittingDecomposition.exists_isTens t le θ (fun n z => (Submodule.mkQ_surjective _ (z.1 j)).imp fun y e => by have := sub_eq_zero.2 e; exact (ker n).ge this)
    fun n y m => (Submodule.Quotient.mk_eq_zero _).1 ((ker n).le m)
  obtain rfl : w = FittingDecomposition.mp s s ((OperatorCalculus.hat x').cx.map z') := FittingDecomposition.ext t fun n y v => by rw [hw, ← hc, ← hc, FittingDecomposition.mp_b]; rfl
  obtain rfl : f = FittingDecomposition.mp s t' (m'.π ≫ k.inv) := FittingDecomposition.ext t fun n y v => by rw [hf, ← hc, FittingDecomposition.mp_b]; rfl
  exact FittingDecomposition.fitting s t' m' (m'.nil.of_ker (fun a e => (rad (Ideal.Quotient.eq_zero_iff_mem.1 e)).imp fun n => Ideal.Quotient.eq_zero_iff_mem.2)
    fun a u => ((residue_ne_zero_iff_isUnit a).1 (IsUnit.ne_zero (M₀ := ResidueField R') u)).map _) k

end ArtinAllFields.SphereSpectrum.Lim
