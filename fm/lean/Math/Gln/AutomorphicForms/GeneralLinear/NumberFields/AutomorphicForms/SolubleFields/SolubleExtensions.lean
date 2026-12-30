import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.GoodFieldModel (GoodField)
open Module (finrank)
namespace End
open GeneralLinearForms.WeakTransferTowers (HasWeakInductions HasL)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem hasInduction_of_weakInduction (h : WeakInduction k K) : HasWeakInductions k K := fun f e => by
  obtain ⟨S, c, p, -⟩ := (Descent.was K).eig (Descent.fl K) f e
  exact (h f S c p).imp fun Y hY => ⟨c, (ev_notMem S).mono p, hY⟩
theorem hasLift_of_weakBaseChange₂ (h : WeakBaseChange k K) : HasL k K := fun f e =>
  (h f e).imp fun Y hY => ((Cuspidal.Mem.ev_up e).and hY).mono fun w ⟨⟨a, s⟩, h⟩ => ⟨a, s, h a s⟩
theorem step (i : HasWeakInductions k K) (l : HasL k K) (g : GoodField k) : GoodField K :=
  ⟨weakInduction_of_hasInduction (s_WeakTransferTowers_St_gdI ℚ k K (hasInduction_of_weakInduction g.1) i), weakBaseChange_of_hasLift (s_WeakTransferTowers_St_gdL ℚ k K (hasLift_of_weakBaseChange₂ g.2) l)⟩
theorem up_one (h : finrank k K = 1) : GoodField k → GoodField K := step (s_SphericalVectors_St_hI1 k K h) (s_SolubleTowerLemmas_weakLiftsDegreeOne k K h)
theorem down_one (h : finrank k K = 1) : GoodField K → GoodField k := by
  let e := RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)
  let := e.symm.toRingHom.toAlgebra
  exact up_one (Algebra.finrank_eq_one_iff_bijective_algebraMap.2 e.symm.bijective)

variable [IsGalois k K]
theorem up (cy : Cyclic.St_cyclic) (s : Group.IsSolvable Gal(K/k)) (g : GoodField k) : GoodField K :=
  s_SolubleTowerLemmas_St_solT k (fun L _ _ _ => GoodField L) (fun _ _ _ _ h => up_one h g)
    (fun L M _ _ _ _ _ _ _ _ _ p => step (hasInduction_of_weakInduction (cy L M p).1) (hasLift_of_weakBaseChange₂ (cy L M p).2)) K s
theorem down (dn : AtPrime fun L M _ _ _ _ _ => Nonempty (Algebra k L) → GoodField M → GoodField L) (s : Group.IsSolvable Gal(K/k)) : GoodField K → GoodField k :=
  s_SolubleTowerLemmas_St_solT k (fun L _ _ _ => GoodField L → GoodField k) (fun _ _ _ _ => down_one)
    (fun L M _ _ _ _ a _ _ _ _ p h g => h (dn L M p ⟨a⟩ g)) K s
end End

theorem s_end : St_end := by
  intro cy dn eg
  have both : BothWays := fun k K _ _ _ _ _ _ s => ⟨End.up cy s, End.down (fun L M _ _ _ _ _ _ p _ => dn L M p) s⟩
  refine ⟨eg, both, fun K _ _ ⟨N, _, _, _, _, s⟩ => ?_⟩
  have := IsGalois.tower_top_of_isGalois ℚ K N
  refine (both K N ?_).2 ((both ℚ N s).1 GoodFieldModel.goodField_rat)
  exact Group.isSolvable_of_isSolvable_injective (f := MonoidHom.mk' (fun σ : Gal(N/K) => σ.restrictScalars ℚ) fun _ _ => rfl) (AlgEquiv.restrictScalars_injective ℚ)

end GeneralLinearForms.Soluble
