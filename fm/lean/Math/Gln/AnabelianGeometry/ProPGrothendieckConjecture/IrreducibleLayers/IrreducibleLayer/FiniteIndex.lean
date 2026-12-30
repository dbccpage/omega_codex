import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem actsIrreduciblyOnLayer_of_finiteIndex : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ G' ≤ G, MulAut.conj.range ≤ G' → G'.relIndex G ≠ 0 → ∀ O : OpenSubgroup Q, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O.toSubgroup → ActsIrreduciblyOnLayer p (cs G) O.toSubgroup → ActsIrreduciblyOnLayer p (cs G') O.toSubgroup := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf inn con G' le inn' ix O ⟨_, cr⟩ ir
  have uv := universalStatement_holds
  have kb := surfaceFoxMatrixProducts_of foxVectorStatement_holds
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds
  have gi := gi_of foxVectorStatement_holds jm seriesVanishingAtTorsionPoints_holds
  obtain ⟨h, x, χ, u⟩ := uv p Q g a b G p2 pp sf inn con O O.isOpen
  refine (gi p Q g a b G' p2 pp sf inn' (fun k m => con k (le m)) _ h x χ ⟨O.isOpen, cr⟩ u).2 ?_
  obtain ⟨k, t, kT, kJ, t0⟩ := (gi p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u).1 ir
  obtain ⟨h2, -, kb⟩ := kb p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u
  replace jm (k) (m) := (jm p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u k m).1
  set T := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O.toSubgroup
  have mo {k} (m : k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup) : k ∈ T := ⟨m.1.imp fun _ c => ⟨Set.image_mono le c.1, c.2⟩, m.2⟩
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  obtain ⟨⟨β⟩, ka⟩ := koszulMiddleHomologyFree_holds K h (ev ∘ X) ⟨.inl ⟨0, by omega⟩, ((map_ne_zero_iff _ inj).2 (fun e => one_ne_zero ((coeff_index_single_self_X _).symm.trans (congrArg _ e)))).isUnit⟩
  have := Module.Finite.of_basis β
  have ac {k} (m : k ∈ T) {J t δ} (j : IsSurfaceCohomologyMatrix x χ k J t δ) : ∃ A, isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A ∧ LinearMap.trace _ _ A = ev t := by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    have e := ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
    obtain ⟨-, -, μ, -, c, rfl, -⟩ := j
    obtain ⟨A, d, f, -⟩ := ka (J.map ev) (ev μ) (funext fun i => (RingHom.map_mulVec ev J _ i).symm.trans (congrArg ev (congrFun e i))) (mu_map_mulVec ev _ J μ c)
    exact ⟨A, d, by rw [f, map_sub, map_sub, map_one, AddMonoidHom.map_trace]⟩
  let Rp (k) (A) : Prop := k ∈ T ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ ∧ isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A
  have ml {k k' A A'} (r : Rp k A) (r' : Rp k' A') {J t δ} (j : IsSurfaceCohomologyMatrix x χ (k ∘ k') J t δ) : isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (A' * A) ∧ LinearMap.trace _ _ (A * A') = ev t := by
    obtain ⟨m, _, _, _, c, d⟩ := r
    obtain ⟨m', _, _, _, c', d'⟩ := r'
    have f : isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (A' * A) := fun w => by
      rw [((kb k m k' m').2 _ _ _ _ _ _ _ _ _ c c' j).2 K ev w ((mem_symplecticOrthogonal_iff _ _).1 w.2), mulVec_mulVec]
      exact isInducedOnOrthogonalQuotient_mul d' d w
    obtain ⟨B, e, e'⟩ := ac (kb k m k' m').1 j
    exact ⟨f, by rw [LinearMap.trace_mul_comm, isInducedOnOrthogonalQuotient_unique f e, e']⟩
  have pw {k A} (r : Rp k A) (n : ℕ) : Rp k^[n] (A ^ n) := by
    induction n with
    | zero => exact ⟨⟨⟨_, ⟨1, G.one_mem, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl⟩, 1, _, 1, ⟨fun i R _ _ _ _ e _ c _ => by simp [one_apply], Matrix.map_one _ (map_zero _) (map_one _), 1, map_one _, by simp, rfl, by simp⟩, fun w => ⟨w, by simp, rfl⟩⟩
    | succ n ih =>
      obtain ⟨J, t, δ, j⟩ := jm _ (kb _ ih.1 k r.1).1
      exact ⟨(kb _ ih.1 k r.1).1, J, t, δ, j, pow_succ' A n ▸ (ml ih r j).1⟩
  have it {k} (m : k ∈ T) : ∃ N, 0 < N ∧ ∀ n, k^[N * n] ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup := by
    obtain ⟨⟨_, ⟨c, cG, rfl⟩, e⟩, f⟩ := m
    obtain ⟨N, N0, -, cN⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ix cG
    have this (n : ℕ) : (∀ y, (k^[n] y : Q) = (c ^ n) y) ∧ ∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k^[n] y) = l y := by
      induction n with
      | zero => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      | succ n ih => exact ⟨fun y => by rw [Function.iterate_succ_apply, ih.1, e, pow_succ]; rfl, fun l d y => (ih.2 l d _).trans (f l d y)⟩
    exact ⟨N, N0, fun n => ⟨⟨_, ⟨c ^ (N * n), pow_mul c N n ▸ pow_mem cN.1 n, rfl⟩, (this _).1⟩, (this _).2⟩⟩
  have rp (i) : ∃ A, Rp (k i) A := by
    obtain ⟨J, t, δ, j⟩ := jm _ (kT i)
    exact (ac (kT i) j).imp fun A c => ⟨kT i, J, t, δ, j, c.1⟩
  choose A r using rp
  have gr {k : Fin ((2 * h - 2) ^ 2) → _} {A : _ → Module.End K (OrthogonalModSpan (ev ∘ X))} (r : ∀ i, Rp (k i) (A i)) {t : Matrix _ _ (SurfacePowerSeriesRing p h)} (j : ∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) :
      (of fun i j => (LinearMap.mul K (Module.End K (OrthogonalModSpan (ev ∘ X)))).compr₂ (LinearMap.trace K _) (A i) (A j)).det = ev t.det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := j i l
    exact (ml (r i) (r l) c).2
  let i₀ : Fin ((2 * h - 2) ^ 2) := ⟨0, pow_pos (by omega) 2⟩
  obtain ⟨B, c, d⟩ := exists_gram_det_ne_zero_of_mem_span _ {B | ∃ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup, Rp k B} ⟨_, _, (it (kT i₀)).choose_spec.2 0, pw (r i₀) _⟩
    (by rw [Module.finrank_linearMap, Module.finrank_eq_card_basis β, Fintype.card_fin, sq]) A (fun i => by
      obtain ⟨N, N0, c⟩ := it (kT i)
      obtain ⟨-, J, t, δ, j, d⟩ := r i
      obtain ⟨q, e⟩ := exists_aeval_pow_eq_self (R := R) (n := Fintype.card (Fin h ⊕ Fin h)) constantCoeff (N := N) (isUnit_iff_constantCoeff.2 (by simpa using N0.ne')) (J.map ev) _ (J.map φ).charpoly_monic
        (by rw [← Polynomial.aeval_map_algebraMap K, ← charpoly_map]; exact aeval_self_charpoly _) (by
          rw [← charpoly_map, ← charpoly_one, show (J.map φ).map constantCoeff = (J.map constantCoeff).map PadicInt.Coe.ringHom from rfl, j.2.1, Matrix.map_one _ (map_zero _) (map_one _)])
      have f := isInducedOnOrthogonalQuotient_aeval (isInducedOnOrthogonalQuotient_aeval d (.X ^ N)) (q.map (algebraMap R K))
      rw [Polynomial.aeval_X_pow, Polynomial.aeval_X_pow, Polynomial.aeval_map_algebraMap, e] at f
      rw [isInducedOnOrthogonalQuotient_unique d f, Polynomial.aeval_eq_sum_range]
      exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, c n, pow_mul (A i) N n ▸ pw (r i) _⟩)) ((gr r kJ).trans_ne ((map_ne_zero_iff _ inj).2 t0))
  choose k' m r' using c
  choose J t' j using fun i l => jm _ (kb _ (r' i).1 _ (r' l).1).1
  exact ⟨k', t', m, fun i l => ⟨_, j i l⟩, fun z => d ((gr r' fun i l => ⟨_, j i l⟩).trans ((congrArg ev z).trans (map_zero _)))⟩
theorem irreducible_layer_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G G' : Set (Q → Q)} (le : G ⊆ G') (h : G1 p G) : G1 p G' :=
  let ⟨O, a, b, ψ, c, d, f⟩ := h
  ⟨O, a, b, ψ, c, d, fun W u v w => f W u v fun k ⟨⟨x, y, z⟩, t⟩ => w k ⟨⟨x, le y, z⟩, t⟩⟩
theorem irreducible_layer_of_relIndex_ne_zero {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {G G' : Subgroup (MulAut Y.Q)} (c : ∀ k ∈ G, Continuous k) (le : G' ≤ G) (inn : MulAut.conj.range ≤ G') (ix : G'.relIndex G ≠ 0) (h : G1 p (cs G)) : G1 p (cs G') := by
  obtain ⟨O, cr, ph, ψ, cψ, ψ1, ir⟩ := h
  let H : Subgroup (MulAut Y.Q) :=
    { carrier := {k ∈ G | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}
      one_mem' := ⟨one_mem _, fun _ _ _ => rfl⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun l o y => (a.2 l o _).trans (b.2 l o y)⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun l o y => by rw [← a.2 l o, MulAut.apply_inv_self]⟩ }
  have n : MulAut.conj.range ≤ H := by
    rintro _ ⟨q, rfl⟩
    exact ⟨le (inn ⟨q, rfl⟩), fun l _ y => by simp [mul_comm (l q)]⟩
  refine irreducible_layer_mono (G := cs (G' ⊓ H)) (Set.image_mono fun k a => a.1) ⟨O, cr, ph, actsIrreduciblyOnLayer_of_finiteIndex p Y.Q Y.g Y.a Y.b H Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf n
    (fun k a => ⟨c k a.1, fun l m s t => by simp only [om, Function.comp_apply, a.2 l s, a.2 m t]⟩) _ inf_le_right (le_inf inn n) (fun z => ix ?_) ⟨O, cr.1⟩ cr
    ⟨ψ, cψ, ψ1, fun W a b d => ir W a b fun k ⟨⟨_, ⟨s, m, rfl⟩, e⟩, f⟩ => d k ⟨⟨_, ⟨s, ⟨m, fun l o y => ?_⟩, rfl⟩, e⟩, f⟩⟩⟩
  · rw [Subgroup.inf_relIndex_right] at z
    exact Subgroup.relIndex_eq_zero_of_le_right (K := H) (fun k a => a.1) z
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨r, r0, -, t⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
  have := congrArg Multiplicative.toAdd (f (l.comp O.subtype) (o.comp continuous_subtype_val) ⟨_, t⟩)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, e, Subgroup.subtype_apply, map_pow s, map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
  exact Multiplicative.toAdd.injective (nsmul_right_injective r0.ne' this)
end ProPGrothendieck.IR.SingleIrreducibleLayer
