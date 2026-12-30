import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Homomorphisms.CommonKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E}
theorem exists_irreducible_layer_le_frattini (g : IrreducibleOnCofinalLayers p (ka G)) {U : Subgroup X.Q} (o : IsOpen (U : Set X.Q)) :
    ∃ O ≤ U, IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (ka G) O ∧ ∀ f : X.Q → ZMod p, IsZeroExtendedHom U f → ∀ y ∈ O, f y = 0 := by
  obtain ⟨V, l, c, -⟩ := exists_irreducible_layer_le g U o
  obtain ⟨k, h⟩ := abelianTowerOverLayer_holds p X V c
  obtain ⟨N, m, n, -⟩ := h 1
  rw [pow_one] at m
  obtain ⟨O, l', c', i⟩ := exists_irreducible_layer_le g N n.1
  refine ⟨O, fun y b => l ((m y).1 (l' b)).1, c', i, fun f a y b => ?_⟩
  obtain ⟨f', a', e⟩ := exists_extension_of_additive_on_open c.1 (fun x => f x) (a.1.comp continuous_subtype_val) fun x y => a.2.2 _ (l x.2) _ (l y.2)
  exact (e ⟨y, ((m y).1 (l' b)).1⟩).symm.trans (((m y).1 (l' b)).2 f' a')
theorem eq_zero_of_direction_on_deep_layers (uv : UV) (kl : SurfaceDirectionsInSeriesRing) (tt : TT) (hj : X.j.range ≤ G) (hk : G ≤ X.χ.ker) (g : IrreducibleOnCofinalLayers p (ka G)) {U : Subgroup X.Q} (o : IsOpen (U : Set X.Q)) {l : X.F} (a : IsZeroExtendedHom U l)
    (h : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → IsZeroExtendedHom O (subgroupIndicator O * l) → ∀ y, IsTraceRatioConstantAlong p (ka G) O (IsFiniteOrderCharNontrivialAt p y) (subgroupIndicator O * l)) : l = 0 := by
  obtain ⟨O, u, c, i, f⟩ := exists_irreducible_layer_le_frattini g o
  obtain ⟨n, x, χ, w⟩ := exists_Uv_of_UV_of_isOpen uv O c.1
  have b : IsZeroExtendedHom O (subgroupIndicator O * l) := ⟨(subgroupIndicator_locallyConstant c.1).1.continuous.mul a.1, fun x n => by simp [subgroupIndicator_of_notMem n], fun x s y t => by simp [subgroupIndicator_of_mem, s, t, O.mul_mem s t, a.2.2 x (u s) y (u t)]⟩
  have e : Set.indicator O l = subgroupIndicator O * l := funext fun y => by by_cases m : y ∈ O <;> simp [m, subgroupIndicator_of_notMem, subgroupIndicator_of_mem]
  let k : Fin n ⊕ Fin n := .inl ⟨0, by have := w.2.1.1; omega⟩
  refine as_tt tt hj hk O U l c i u f a ((layer_statement_on_frame kl hj hk c w (x k) l ?_ (e ▸ b)).1.1 fun ψ s t v r => h O u c b (x k) ψ s t v fun y => ?_)
  · rw [w.2.2.2, Ne, add_eq_left]
    exact fun z => by simpa [MvPowerSeries.coeff_X] using congrArg (MvPowerSeries.coeff (.single k 1)) z
  · rw [r, Pi.mul_apply, subgroupIndicator_of_mem y.2, one_mul]
theorem rigidFamilyWeightStatement_of (uv : UV) (kl : SurfaceDirectionsInSeriesRing) (tt : TT) (j2 : J2) : RigidFamilyWeightStatement := by
  intro p _ X G cl hj hk g Θ nt rg ι _ _ ρ φ U t m z hz
  obtain ⟨T, op, pl, -⟩ := inducedOperatorExists_holds p X 1 Θ nt
  obtain ⟨-, -, -, -, -, inj, ho, -⟩ := layerCohomology_holds.2 p X ι ρ φ U t m
  by_contra n
  obtain ⟨v, e⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := toLin' (Θ ι ρ)) (μ := z)
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rwa [charpoly_toLin']))
  have a := (ho _).1 ⟨v, rfl⟩
  have s : T (cb φ v) = z • cb φ v := by
    rw [op ι ρ φ t, show Θ ι ρ *ᵥ v = z • v from e.apply_eq_smul]
    funext q
    simp [cb, Finset.mul_sum]
  refine e.2 (inj ((eq_zero_of_direction_on_deep_layers uv kl tt hj hk g m.1 a fun O u c b y => j2 p X G cl hj hk Θ T O y _ z nt rg op c b ?_ (not_exists.1 n)).trans (funext fun q => by simp [cb])))
  have := pl O 2 _ _ c.1 (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant c.1).2 le_rfl one_le_two) (polynomialOnSubgroup_mono (polynomial_two_of_isOpen_of_isZeroExtendedHom m.1 a) u le_rfl)
  rw [this.2.1, this.2.2 (subgroupIndicator_locallyConstant c.1).1, s, zero_mul, zero_add, mul_smul_comm]
end ProPGrothendieck.IR
