import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem tensorParameter_absChar (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (t : ℝ) :
    SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (false, 0), t)} = φ.map fun a => (a.1, a.2 + t) := by
  have h : ∀ a : SymmetricPowerDeduction.RI × ℝ, (WeilDeligneTheory.locR.ten a.1 (.inl (false, 0))).map (fun c => (c, a.2 + t)) = {(a.1, a.2 + t)} := by
    rintro ⟨a | a, x⟩ <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition] <;> rfl
  show (φ.bind fun a => ({(.inl (false, 0), t)} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b => (WeilDeligneTheory.locR.ten a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  simp only [Multiset.singleton_bind]
  exact (Multiset.bind_congr fun a _ => h a).trans (Multiset.bind_singleton _ _)
theorem parR_twAbs (π : Cusp k (Fin n)) (t : ℝ) (w : RP k) :
    (π.twAbs t).parR w = (π.parR w).map fun a => (a.1, a.2 + t) := by
  obtain ⟨χ, hχ⟩ := (LocalCoefficients.habs k).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalCoefficients.locInf k n π).1 w).2.2.2.1 χ false 0 t fun y => ?_, tensorParameter_absChar]
  rw [hχ, show abI (adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
    simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  simp [chR]
theorem complexParameter_twAbs (π : Cusp k (Fin n)) (t : ℝ) (w : CP k) :
    (π.twAbs t).parC w = (π.parC w).map fun a => (a.1, a.2 + (t : ℂ)) := by
  obtain ⟨χ, hχ⟩ := (LocalCoefficients.habs k).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalCoefficients.locInf k n π).2 w).2.2.1 χ 0 t fun y => ?_]
  · simp
  rw [hχ, show abI (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
    simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
  rfl
theorem exU (S : SupercuspidalCorrespondenceExists) (π : CF k) : ∃ (ρ : UC k) (y : ℝ), ρ.1.1 = π.rk ∧ (π.f.Unitary → y = 0) ∧
    (∀ v, SymmetricPowerDeduction.Loc.shift y (ρ.1.2.par (ptV k v)) = π.f.par (ptV k v)) ∧
    (∀ w, (ρ.1.2.parR w).map (fun a => (a.1, a.2 + y)) = π.f.parR w) ∧
    ∀ w, (ρ.1.2.parC w).map (fun a => (a.1, a.2 + (y : ℂ))) = π.f.parC w := by
  by_cases h : π.f.Unitary
  · refine ⟨⟨π.1, π.2, h⟩, 0, rfl, fun _ => rfl, fun v => ?_, fun w => ?_, fun w => ?_⟩ <;> simp [SymmetricPowerDeduction.Loc.shift]
  · refine ⟨⟨⟨π.rk, BaseChangeAndInduction.UnitarityOfLifts.uu π⟩, π.2, BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary π⟩, BaseChangeAndInduction.UnitarityOfLifts.yy π, rfl, fun h' => absurd h' h, fun v => ?_, fun w => ?_, fun w => ?_⟩
    · exact ((LocalCoefficients.Det.parOps S _ (ptV k v) (BaseChangeAndInduction.UnitarityOfLifts.uu π)).2.2.1 _).symm.trans (congrArg (fun f => Cusp.par (ptV k v) f) (BaseChangeAndInduction.UnitarityOfLifts.f_eq π).symm)
    · exact (parR_twAbs _ _ w).symm.trans (congrArg (fun f => Cusp.parR f w) (BaseChangeAndInduction.UnitarityOfLifts.f_eq π).symm)
    · exact (complexParameter_twAbs _ _ w).symm.trans (congrArg (fun f => Cusp.parC f w) (BaseChangeAndInduction.UnitarityOfLifts.f_eq π).symm)
theorem dict : IsobaricUnitaryDecomposition := fun S k _ U => by
  choose ρ y h1 h2 h3 h4 h5 using exU (k := k) S
  refine ⟨U.map fun π => (ρ π, y π), ?_, fun u p hp => ?_, fun v => ?_, fun w => ?_, fun w => ?_⟩
  · simp only [TotallyRealAndCMFunctoriality.rank, AutomorphicTensorProduct.rank, Multiset.map_map, Function.comp, h1]
  · obtain ⟨π, m, rfl⟩ := Multiset.mem_map.1 hp
    exact h2 π (u π m)
  · simp only [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map, LocalLanglandsCorrespondence.parI]
    exact Multiset.bind_congr fun π _ => h3 π v
  · simp only [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map, realParameterOfSum]
    exact Multiset.bind_congr fun π _ => h4 π w
  · simp only [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map, coI]
    exact Multiset.bind_congr fun π _ => h5 π w
end TotallyRealFunctoriality
