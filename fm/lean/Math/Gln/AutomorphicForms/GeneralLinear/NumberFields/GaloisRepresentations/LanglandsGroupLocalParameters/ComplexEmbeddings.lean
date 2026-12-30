import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps

open NumberField RamanujanSelberg IntermediateField
open GaussianFoundations.Motives (Qbar GalQ)

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

theorem exists_conj {K : Type} [Field K] [NumberField K] (ε η : K →+* Qbar) : ∃ s : GalQ, ∀ a, s (ε a) = η a := by
  let := ε.toAlgebra
  exact ⟨AlgEquiv.ofBijective (η.toRatAlgHom.liftNormal Qbar) (Algebra.IsAlgebraic.algHom_bijective _), fun a => η.toRatAlgHom.liftNormal_commutes Qbar a⟩

theorem s_emb : St_emb := fun M P n => by
  have ex (K : Type) [Field K] [NumberField K] (η : K →+* Qbar) : ∃ x : M.Z, ∀ a, M.gal x (M.ε K a) = η a := by
    obtain ⟨s, hs⟩ := exists_conj (M.ε K) η
    obtain ⟨x, rfl⟩ := M.onto s
    exact ⟨x, hs⟩
  choose X hX using ex
  have nf (S : Finset Qbar) : NumberField (adjoin ℚ (S : Set Qbar)) :=
    have := finiteDimensional_adjoin (K := ℚ) (S := (S : Set Qbar)) fun x _ => Algebra.IsIntegral.isIntegral x
    NumberField.of_module_finite ℚ _
  have up (K : Type) [Field K] [NumberField K] (y : M.Z) (F : IntermediateField ℚ Qbar) [NumberField F] (h : ∀ a, M.gal y (M.ε K a) ∈ F) (a : K) :
      P.b F (X F (algebraMap F Qbar)) ⟨_, h a⟩ = P.b K y a :=
    RingHom.congr_fun (n.comp K F (((M.gal y : Qbar →+* Qbar).comp (M.ε K)).codRestrict F h) _ y fun a => hX F _ _) a
  obtain ⟨e, he⟩ : ∃ e : Qbar → ℂ, ∀ (F : IntermediateField ℚ Qbar) [NumberField F] (a : F), e a = P.b F (X F (algebraMap F Qbar)) a := by
    refine ⟨fun a => have := nf {a}; P.b (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)) (X (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)) (algebraMap _ Qbar)) ⟨a, subset_adjoin _ _ (by simp)⟩, fun F _ a => ?_⟩
    have := nf {a.1}
    have le : adjoin ℚ (({a.1} : Finset Qbar) : Set Qbar) ≤ F := adjoin_le_iff.2 (by simp)
    refine (up _ _ F (fun b => by rw [hX]; exact le b.2) _).symm.trans ?_
    exact congrArg _ (Subtype.ext (hX _ _ _))
  have two (a b : Qbar) : ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F), a ∈ F ∧ b ∈ F := by
    classical
    exact ⟨_, nf {a, b}, subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
  have all (K : Type) [Field K] [NumberField K] (x : M.Z) (a : K) : P.b K x a = e (M.gal x (M.ε K a)) := by
    let η : K →ₐ[ℚ] Qbar := ((M.gal x : Qbar →+* Qbar).comp (M.ε K)).toRatAlgHom
    have : NumberField η.fieldRange := NumberField.of_ringEquiv _ _ (AlgEquiv.ofInjectiveField η).toRingEquiv
    exact (up K x η.fieldRange (fun a => ⟨a, rfl⟩) a).symm.trans (he η.fieldRange _).symm
  refine ⟨⟨⟨⟨e, ?_⟩, fun a b => ?_⟩, ?_, fun a b => ?_⟩, all, fun w a => ?_⟩
  · obtain ⟨F, _, -⟩ := two 0 0
    exact (he F 1).trans (map_one _)
  · obtain ⟨F, _, ha, hb⟩ := two a b
    exact (he F (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← he, ← he]))
  · obtain ⟨F, _, -⟩ := two 0 0
    exact (he F 0).trans (map_zero _)
  · obtain ⟨F, _, ha, hb⟩ := two a b
    exact (he F (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← he, ← he]))
  · obtain ⟨F, _, ha, -⟩ := two a a
    have := RingHom.congr_fun (n.act F (X F (algebraMap F Qbar)) w) ⟨a, ha⟩
    rw [RingHom.comp_apply, all, all, map_mul, AlgEquiv.mul_apply, hX] at this
    exact this

end GeneralLinearForms.Langlands
