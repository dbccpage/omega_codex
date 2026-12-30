import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.Galois

noncomputable section
namespace GeneralLinearForms.Link.ST.MinkowskiRankTwo
open NumberField FiniteCoverTheory.Forms.AllPrimesCuspForms FiniteCoverTheory.Statement
open AlgEquiv (restrictNormalHom)

theorem eq_one {L : Type} [Field L] [NumberField L] [a : Algebra ℚ L] [IsGalois ℚ L]
    (h : ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (g : Gal(L/ℚ)), IsFrob Q 1 g → g = 1) (g : Gal(L/ℚ)) : g = 1 := by
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have one : Module.finrank ℚ L = 1 := by
    by_contra H
    obtain ⟨P, _, n⟩ := exists_not_isUnramifiedAt_int (𝒪 := 𝓞 L) H
    apply n
    rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) _ Gal(L/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) (P.under ℤ) P, Subgroup.card_eq_one, eq_bot_iff]
    exact fun g m => h P g fun x => by simpa using m x
  have : Subsingleton Gal(L/ℚ) := (Nat.card_eq_one_iff_unique.1 ((IsGalois.card_aut_eq_finrank ℚ L).trans one)).1
  exact Subsingleton.elim ..

variable {F : Type} [Field F] [NumberField F]

theorem exists_faithful (r : GaloisGroup F →ₜ* GL (Fin 2) ℂ) (h : (Set.range r).Finite) :
    ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (ρ : Gal(K/F) →* GL (Fin 2) ℂ),
      (∀ g, ρ g = 1 → g = 1) ∧ ρ.comp (restrictNormalHom K) = r.toMonoidHom := by
  have o : IsOpen (r.toMonoidHom.ker : Set (GaloisGroup F)) := by
    convert ((h.sdiff (t := {1})).isClosed.preimage r.continuous).isOpen_compl using 1
    ext; simp
  let H : ClosedSubgroup (GaloisGroup F) := ⟨r.toMonoidHom.ker, Subgroup.isClosed_of_isOpen _ o⟩
  have e : (IntermediateField.fixedField H.1).fixingSubgroup = r.toMonoidHom.ker := InfiniteGalois.fixingSubgroup_fixedField H
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField H.1)).1
    (by rw [e]; exact ⟨o, inferInstance⟩)
  let K : FiniteGaloisIntermediateField F (AlgebraicClosure F) := ⟨IntermediateField.fixedField H.1⟩
  have k : (restrictNormalHom K).ker = r.toMonoidHom.ker := K.1.restrictNormalHom_ker.trans e
  have s := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) (AlgebraicClosure F)
  have c : ((restrictNormalHom K).liftOfSurjective s ⟨_, k.le⟩).comp (restrictNormalHom K) = r.toMonoidHom := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨K, _, s.forall.2 fun σ m => k.ge ?_, c⟩
  rw [← c]; exact m

end MinkowskiRankTwo

open NumberField FiniteCoverTheory.Forms.AllPrimesCuspForms in
theorem minkowski_noAlgebraicEigenformLevelOne_holds : MinkowskiNoAlgebraicEigenformLevelOne := by
  intro f top alg
  obtain ⟨r, fin, irr, all⟩ := FiniteCoverTheory.Main.artin_at_every_prime ℚ f alg
  obtain ⟨K, ρ, inj, e⟩ := MinkowskiRankTwo.exists_faithful r fin
  have := NumberField.of_module_finite ℚ K
  have out (v : NumberFieldPrime ℚ) : ¬v.asIdeal ∣ f.level := fun d => v.isPrime.ne_top (top_le_iff.1 (top ▸ Ideal.le_of_dvd d))
  have one (σ) : r σ = 1 := by
    have := MinkowskiRankTwo.eq_one (fun Q _ g k => inj g ?_) (AlgEquiv.restrictNormalHom K σ)
    · exact congr($e.symm σ).trans (by rw [MonoidHom.comp_apply, this, map_one])
    let v : NumberFieldPrime ℚ := ⟨Q.under _, inferInstance, (Ideal.IsMaximal.under (𝓞 ℚ) Q).ne_bot_of_isIntegral_int⟩
    have : Q.LiesOver v.asIdeal := ⟨rfl⟩
    exact ((fits_factor e).2 (all v (out v)) Q g).1 k
  rcases irr (ℂ ∙ ![1, 0]) (fun g x m => by simpa [one] using m) with b | t
  · simp at b
  · obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (t ▸ Submodule.mem_top (x := ![0, 1]))
    simpa using congrFun e 1

end GeneralLinearForms.Link.ST
