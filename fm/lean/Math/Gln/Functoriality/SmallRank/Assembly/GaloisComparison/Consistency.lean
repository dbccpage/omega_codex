import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData

theorem eps_mul (l : ℕ) [Fact l.Prime] (g h : CharactersWithLocalConditions.G) :
    AutomorphyLiftingStatement.eps l (g * h) = AutomorphyLiftingStatement.eps l g * AutomorphyLiftingStatement.eps l h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem eps_one (l : ℕ) [Fact l.Prime] : AutomorphyLiftingStatement.eps l 1 = 1 := by
  have := eps_mul l 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (AutomorphyLiftingStatement.eps_ne _)).1 this.symm

theorem dictionaryConsistent_holds : DictionaryConsistent := by
  classical
  intro m W9 hm H
  let tw : ∀ (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield), {π : W9.Cusp // W9.SD K.K π} → MatrixGaloisRep ι K := fun ι K π =>
    ⟨m, { toFun := fun g => AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • (AutomorphyLiftingStatement.gen (W9.r π.1 ι.l ι.e) g).val
          map_one' := by
            have := (H _ _ π.2 ι.l ι.e).gen.one
            simp [eps_one, this]
          map_mul' := fun g g' => by
            have := (H _ _ π.2 ι.l ι.e).gen g g.2 g' g'.2
            simp [eps_mul, this, mul_pow, smul_smul, mul_comm] }⟩
  let W : SymmetricPowerDeduction.AutomorphicData :=
    { loc := fun _ _ => Ex.realLoc, re := fun _ => Equiv.refl _, res := fun _ _ _ a => {a},
      ind := fun _ _ _ a => {a}, lam := fun _ _ => 1,
      Cusp := fun K => Option {π : W9.Cusp // W9.SD K.K π},
      rank := fun τ => τ.elim 1 fun _ => m, par := fun _ _ => 0, one := fun _ => none,
      dual := id, tw := fun a _ => a, T := fun _ _ _ _ => ∅,
      gal := fun ι K τ => τ.elim ⟨1, 1⟩ (tw ι K), WD := fun _ _ => 0, IsHT := fun _ => True,
      HT := fun _ _ => 0, WCS := fun _ => True, art := fun _ => none }
  have ra : ∀ (K) (τ : W.Cusp K), IsRegularAlgebraicOddRank τ := fun K τ v =>
    ⟨0, by simp, by simp [realPlaceExponents, reP, toRealWeilRep, DirichletSeriesPositivity.holomorphicExponents, W]⟩
  let f : ∀ K : TotallyRealSubfield, {π : W9.Cusp // W9.SD K.K π} → RegularAlgebraicSelfDual W m K := fun K π =>
    ⟨some π, rfl, ra _ _, rfl⟩
  have hf : ∀ K, Function.Bijective (f K) := fun K =>
    ⟨fun a b e => Option.some.inj (congrArg Subtype.val e), fun ⟨τ, h⟩ => by
      rcases τ with _ | π
      · exact absurd h.1.symm hm
      · exact ⟨π, rfl⟩⟩
  refine ⟨W, ⟨⟨fun K => (Equiv.ofBijective _ (hf K)).symm, fun K τ ι => ?_⟩⟩⟩
  obtain ⟨π, rfl⟩ := (Equiv.ofBijective _ (hf K)).surjective τ
  rw [Equiv.symm_apply_apply]
  exact ⟨(1 : Matrix (Fin m) (Fin m) _), (1 : Matrix (Fin m) (Fin m) _), mul_one _, mul_one _,
    fun g => (mul_one ((tw ι K π).ρ g)).trans (one_mul ((tw ι K π).ρ g)).symm⟩

end GaloisComparison
