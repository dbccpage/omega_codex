import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements

theorem abs_over (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] (v : Pl K) : ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P.LiesOver v.asIdeal :=
  have := v.isMaximal
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal

attribute [local instance] Ideal.Quotient.field in
theorem s_abs : St_abs := by
  intro K _ _ v
  refine ⟨(abs_over K _ v).imp fun P h => ⟨h.1.isPrime, h.2⟩, fun P hP hv => ?_⟩
  have := v.isMaximal
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have co : ∀ (σ : GaloisGroup K) (x : 𝓞 (AlgebraicClosure K)), ((σ • x : 𝓞 (AlgebraicClosure K)) : AlgebraicClosure K) = σ x := fun _ _ => rfl
  have fx : ∀ (σ : GaloisGroup K) (a : 𝓞 K), σ • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) a = algebraMap _ _ a := fun σ a =>
    RingOfIntegers.ext (σ.commutes (a : K))
  have : SMulCommClass (GaloisGroup K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := ⟨fun σ a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', fx]⟩
  have : Algebra.IsInvariant (𝓞 K) (𝓞 (AlgebraicClosure K)) (GaloisGroup K) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (b : AlgebraicClosure K)).2 fun σ => by rw [← co, hb]
    have : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B := AlgebraicClosure K)).1 (ha ▸ b.isIntegral_coe)
    exact ⟨⟨a, this⟩, RingOfIntegers.ext ha⟩⟩
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have : ContinuousSMul (GaloisGroup K) (𝓞 (AlgebraicClosure K)) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := K) (x : AlgebraicClosure K) using 2
    ext σ
    exact RingOfIntegers.ext_iff
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := GaloisGroup K) v.asIdeal P
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v.asIdeal) (𝓞 (AlgebraicClosure K) ⧸ P))
  refine ⟨σ, fun x => ?_⟩
  have cd : Ideal.absNorm v.asIdeal = Fintype.card (𝓞 K ⧸ v.asIdeal) := by rw [← Nat.card_eq_fintype_card]; rfl
  rw [← Ideal.Quotient.eq, cd]
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk P x)

end GeneralLinearForms.LanglandsGroupStatements
