import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterCount

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord gen)
noncomputable section

theorem cuspedSurfaceGroup_rel_eq_one_of_commGroup {P : Type} [CommGroup P] {g : ℕ} (a b : Fin g → P) (ξ : Fin 0 → P) : CuspedSurfaceGroupWeights.rel a b ξ = 1 := by
  simp [CuspedSurfaceGroupWeights.rel]

theorem exists_locallyConstant_zmod_characters_dual (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g : ℕ}
    {α β : Fin g → F} {x : Fin 0 → F} (h : ProfiniteSurfaceGroupLocal.PreAll α β x) :
    ∃ (t : Fin (2 * g) → F →* Multiplicative (ZMod l)) (e : Fin (2 * g) → F), (∀ i, IsLocallyConstant (t i)) ∧
      ∀ i j, Multiplicative.toAdd (t i (e j)) = if j = i then 1 else 0 := by
  classical
  let ε : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  choose t ht using fun i : Fin (2 * g) => (h.2 (Multiplicative (ZMod l))
    (fun a => Multiplicative.ofAdd (if ε (Sum.inl a) = i then 1 else 0))
    (fun a => Multiplicative.ofAdd (if ε (Sum.inr a) = i then 1 else 0)) (fun _ => 1) (cuspedSurfaceGroup_rel_eq_one_of_commGroup _ _ _)).exists
  refine ⟨t, fun j => Sum.elim α β (ε.symm j), fun i => (ht i).1, fun i j => ?_⟩
  beta_reduce
  obtain ⟨a | a, rfl⟩ := ε.surjective j
  · rw [ε.symm_apply_apply, Sum.elim_inl, (ht i).2.1, toAdd_ofAdd]
  · rw [ε.symm_apply_apply, Sum.elim_inr, (ht i).2.2.1, toAdd_ofAdd]

theorem divisibleOrderFunctionsLeContinuum_holds : DivisibleOrderFunctionsLeContinuum := by
  intro l hl k _ _ _ X hk
  classical
  have : CharZero X.F := charZero_of_injective_algebraMap (algebraMap k X.F).injective
  have : IsGalois X.F (AlgebraicClosure X.F) := inferInstance
  obtain ⟨F, _, _, _, _, _, _, ρ, hρ⟩ := CurveFundamentalGroupGenerators.GeneratorsAssembly.as_ex k X.F (AlgebraicClosure X.F) ∅
  have hρ' : CurveGroupType.IsUnramifiedOutsideGroup (∅ : Finset (Place k X.F)) ρ := hρ
  obtain ⟨α, β, x, -, hP, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k X.F F 0 Fin.elim0 ∅ ρ hk
    ⟨fun a => a.elim0, fun V => ⟨fun h => absurd h (Finset.notMem_empty V), fun ⟨c, _⟩ => c.elim0⟩⟩ hρ'
  obtain ⟨t, e, ht, hte⟩ := exists_locallyConstant_zmod_characters_dual l hP
  choose γ hγ using fun j => hρ'.2.1 (e j)
  let χ : Fin (2 * gen k X.F) → GaM X.F →* Multiplicative (ZMod l) := fun i => (t i).comp ρ
  have hli : LinearIndependent (ZMod l) fun (j : Fin (2 * gen k X.F)) (δ : GaM X.F) =>
      Multiplicative.toAdd (χ j δ) := by
    refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
    have h1 := congrFun ha (γ j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, χ, MonoidHom.comp_apply, hγ, hte] at h1
    simpa using h1
  have hp0 : l ≠ 0 := hl.out.ne_zero
  have : NeZero (l : k) := ⟨Nat.cast_ne_zero.2 hp0⟩
  obtain ⟨ζ0, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l k)
    (Polynomial.degree_cyclotomic_pos l _ (Nat.pos_of_ne_zero hp0)).ne'
  have hζ : IsPrimitiveRoot (algebraMap k X.F ζ0) l :=
    (Polynomial.isRoot_cyclotomic_iff.1 hz).map_of_injective (algebraMap k X.F).injective
  set ζ := algebraMap k X.F ζ0
  have hζ2 : IsPrimitiveRoot (algebraMap X.F (AlgebraicClosure X.F) ζ) l :=
    hζ.map_of_injective (algebraMap X.F (AlgebraicClosure X.F)).injective
  choose r hr0 hr using fun j => exists_character_eigenvector (χ j) (((ht j) {1}).preimage hρ'.1) hζ
  have hfix : ∀ j, ∃ f : X.F, algebraMap X.F (AlgebraicClosure X.F) f = r j ^ l := by
    intro j
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun δ => ?_
    rw [map_pow, hr j δ, mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hζ2.pow_eq_one, one_pow, one_mul]
  choose f hf using hfix
  refine ⟨f, pthPower_independent_of_eigenvectors χ hli hζ r hr0 hr f hf, fun j V => dvd_ord_of_character_unramified (χ j) V (fun O hO δ hδ => ?_) hζ2 (hr0 j) (hr j) (hf j)⟩
  have h2 : ρ δ = 1 := (hρ'.2.2 δ).2 fun N _ _ hN => hN V O δ (Finset.notMem_empty V) ⟨hO, hδ⟩
  show t j (ρ δ) = 1
  rw [h2, map_one]

end
end AbsoluteGrothendieck.ReductionOfPlaces
