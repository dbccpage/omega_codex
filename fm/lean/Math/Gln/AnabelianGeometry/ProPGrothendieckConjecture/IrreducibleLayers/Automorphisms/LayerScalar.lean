import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Scalars.ScalarModuloLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
theorem exists_orthogonal_minor_eq_sq {R : Type} [CommRing R] {h : ℕ} (h2 : 2 ≤ h) (ξ : Fin h ⊕ Fin h → R) (i) : ∃ w b, mu ξ w = 0 ∧ ξ i * w b - ξ b * w i = ξ i ^ 2 := by
  have := Fin.nontrivial_iff_two_le.2 h2
  rcases i with a | a <;> obtain ⟨b, n⟩ := exists_ne a
  · exact ⟨Pi.single (.inl b) (ξ (.inl a)) + Pi.single (.inr a) (ξ (.inr b)), .inl b, by simp [mu, Pi.single_apply, mul_comm], by simp [n.symm, sq]⟩
  · exact ⟨Pi.single (.inr b) (ξ (.inr a)) + Pi.single (.inl a) (ξ (.inl b)), .inr b, by simp [mu, Pi.single_apply, mul_comm], by simp [n.symm, sq]⟩
theorem scalar_integral_and_specializes {S K : Type} [CommRing S] [IsDomain S] [Field K] {h : ℕ} (h2 : 2 ≤ h) {φ : MvPowerSeries (Fin h ⊕ Fin h) S →+* K} (fi : Function.Injective φ) (s : K) (J : Matrix _ _ _)
    (H : ∀ w, mu X w = 0 → ∃ m, ∀ k, m * φ (X k) = φ ((J *ᵥ w) k) - s * φ (w k)) : ∃ t, s = φ t ∧ ∀ (R : Type) [CommRing R] (ev : _ →+* R) w, mu (ev ∘ X) w = 0 →
      ∀ a b, ev (X a) * ((J.map ev *ᵥ w) b - ev t * w b) = ev (X b) * ((J.map ev *ᵥ w) a - ev t * w a) := by
  classical
  let o : Fin h := ⟨0, by omega⟩
  have e : ∀ i, ∃ P, φ P = s * φ (X i ^ 2) := fun i => by
    obtain ⟨w, b, m, e⟩ := exists_orthogonal_minor_eq_sq h2 (X (R := S)) i
    obtain ⟨n, k⟩ := H w m
    refine ⟨X i * (J *ᵥ w) b - X b * (J *ᵥ w) i, ?_⟩
    simp only [← e, map_sub, map_mul]
    linear_combination φ (X b) * k i - φ (X i) * k b
  obtain ⟨P, e1⟩ := e (.inl o)
  obtain ⟨P', e2⟩ := e (.inr o)
  obtain ⟨t, rfl⟩ : X (.inl o) ^ 2 ∣ P := X_pow_dvd_iff.2 fun d n => by
    have := X_pow_dvd_iff.1 (show X (.inl o) ^ 2 ∣ P * X (.inr o) ^ 2 from ⟨P', fi (by rw [map_mul, map_mul, e1, e2]; ring)⟩) (d + .single (.inr o) 2) (by simpa using n)
    rwa [X_pow_eq, coeff_add_mul_monomial, mul_one] at this
  obtain rfl : s = φ t := by
    rw [map_mul, mul_comm] at e1
    exact (mul_right_cancel₀ ((map_ne_zero_iff _ fi).2 (pow_ne_zero _ fun z => by simpa using congrArg (coeff (.single (.inl o) 1)) z)) e1).symm
  refine ⟨t, rfl, fun R _ ev w m a b => ?_⟩
  obtain ⟨n, k⟩ := exists_eq_smul_symplecticRow o (fun j => X a * (J b j - t * Pi.single (M := fun _ => _) b 1 j) - X b * (J a j - t * Pi.single (M := fun _ => _) a 1 j)) fun v z => fi (by
    obtain ⟨n, k⟩ := H v z
    simp only [dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sub, map_mul, map_zero]
    simp only [mulVec, dotProduct] at k
    rw [← k, ← k]; ring)
  have : ∀ j, ev (X a) * (ev (J b j) - ev t * if j = b then 1 else 0) - ev (X b) * (ev (J a j) - ev t * if j = a then 1 else 0) = ev n * symplecticRow (ev ∘ X) j := fun j => by
    have := congrArg ev (congrFun k j)
    simp only [Pi.single_apply, map_sub, map_mul, apply_ite ev, map_one, map_zero] at this
    rw [this]
    cases j <;> simp [symplecticRow]
  have z : ∑ j, ev n * symplecticRow (ev ∘ X) j * w j = 0 := by simp only [mul_assoc, ← Finset.mul_sum]; rw [mu_eq_symplecticRow_dotProduct, dotProduct] at m; rw [m, mul_zero]
  simpa only [← this, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_eq_zero, mulVec, dotProduct, map_apply] using z
theorem eq_smul_one_of_commute_span_top {K H : Type} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H] {S : Set (End K H)} (sp : Submodule.span K S = ⊤) (D : End K H) (h : ∀ A ∈ S, D * A = A * D) : ∃ s : K, D = s • 1 := by
  have : D ∈ Subalgebra.center K (End K H) := Subalgebra.mem_center_iff.2 fun x => ((Submodule.span_le (p := (Subalgebra.centralizer K {D}).toSubmodule)).2 (by
    rintro A m _ rfl
    exact h A m) (sp.ge (Submodule.mem_top (x := x))) D rfl).symm
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at this
  obtain ⟨s, rfl⟩ := this
  exact ⟨s, Algebra.algebraMap_eq_smul_one s⟩
theorem exists_scalar_on_layer : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (O : Subgroup Q) h (x : _ → O) (χ : O →* SurfacePowerSeriesRing p h) c, IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → ActsIrreduciblyOnLayer p (cs G) O → CentralizesModuloInner G c → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ c = l) →
    ∃ s, constantCoeff s = 1 ∧ ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ y y' : O, y' = c y → ev (χ y) = 1 → z y' = ev s * z y := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ c cr u ir ce hc
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨k, t, g1, g2, g3⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a b G hp pp sf inn hG O h x χ cr u).1 ir
  choose α a1 a2 using f1
  have d : ∀ y z, χ (z * y⁻¹) = 1 ↔ χ z = χ y := fun y z => ⟨fun e => by rw [← inv_mul_cancel_right z y, map_mul, e, one_mul], fun e => by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one]⟩
  have d1 : ∀ y z, χ z = χ y ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l z = l y := fun y z => by rw [← d, (k1 _).2.1]; simp only [map_mul, map_inv, mul_inv_eq_one]
  let S : Subgroup (MulAut Q) :=
    { carrier := {κ | Continuous κ ∧ ∀ y z : O, z = κ y → χ z = χ y}
      one_mem' := ⟨continuous_id, fun y z e => congrArg χ (Subtype.ext e)⟩
      mul_mem' := fun {κ κ'} m n => ⟨m.1.comp n.1, fun y z e => (m.2 ⟨_, cr.2 _ n.1 _ y.2⟩ z e).trans (n.2 _ _ rfl)⟩
      inv_mem' := fun {κ} m => ⟨m.1.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv), fun y z e => (m.2 z y (by simp [e])).symm⟩ }
  obtain ⟨r, er⟩ : ∃ r : S → O → O, ∀ κ y, (r κ y : Q) = κ.1 y := ⟨fun κ y => ⟨_, cr.2 _ κ.2.1 _ y.2⟩, fun _ _ => rfl⟩
  have rχ : ∀ κ y, χ (r κ y) = χ y := fun κ y => κ.2.2 _ _ (er κ y)
  have rz : ∀ κ {R : Type} [CommRing R] [TopologicalSpace R] {ev : SurfacePowerSeriesRing p h →+* R} {z}, z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → z ∘ r κ ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := fun κ _ _ _ ev _ =>
    comp_mem_continuousTwistedCocycles₂ (continuous_induced_rng.2 ((κ.2.1.comp continuous_subtype_val).congr fun y => (er κ y).symm)) (fun y z => Subtype.ext (by simp [er])) fun y => congrArg ev (rχ κ y)
  have cc := WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) ℤ_[p]
  have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => by simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff (a2 y)
  have c0 : ∀ κ, (of fun i => α (r κ (x i))).map constantCoeff = 1 := fun κ => by
    ext i j
    obtain ⟨c, m, e⟩ := (f2 _ _ cc (Pi.single j 1)).1 (by simp [mu])
    have e1 : c (r κ (x i)) = c (x i) := (d1 _ _).1 (rχ κ _) (MonoidHom.mk' (fun y => .ofAdd (c y)) fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, c1]) (continuous_ofAdd.comp (mem_Zc_iff_continuous_cocycle.1 m).1)
    have e2 : ∀ i, c (x i) = (Pi.single j 1 : _ → ℤ_[p]) i := congrFun e
    rw [a1 _ _ _ cc c m] at e1
    simpa [e2, Pi.single_apply, one_apply] using e1
  choose m m1 m2 using fun κ => exists_symplecticForm_mulVec_eq_mul (zero_lt_two.trans_le h2) _ (c0 κ) fun w hw => by
    obtain ⟨c, m, rfl⟩ := (f2 _ (.id _) continuous_id w).1 hw
    exact (f2 _ (.id _) continuous_id _).2 ⟨_, rz κ m, funext fun i => a1 _ _ _ continuous_id c m⟩
  let K := FractionRing (SurfacePowerSeriesRing p h)
  let φ := algebraMap (SurfacePowerSeriesRing p h) K
  have fi : Function.Injective φ := IsFractionRing.injective _ K
  let ev : ContinuousTwistedCocycles χ →ₗ[SurfacePowerSeriesRing p h] _ := LinearMap.funLeft _ _ x ∘ₗ (ContinuousTwistedCocycles χ).subtype
  let β : ContinuousTwistedCocycles χ := ⟨_, character_sub_one_mem_Zc u.2.2.1⟩
  have eb : ev β = X := funext fun i => show χ _ - 1 = _ by rw [u.2.2.2, add_sub_cancel_left]
  have rg : ∀ w, mu X w = 0 ↔ ∃ c, ev c = w := fun w => by rw [Subtype.exists]; exact (f2 _ (.id _) continuous_id w).trans (exists_congr fun c => exists_prop.symm)
  obtain ⟨H, _, _, B, π, πs, πb, ex, kj, kq, fin⟩ := s1_pi φ fi ev β ⟨0, by omega⟩ (fun z => by simpa [eb] using congrArg (coeff (.single (.inl ⟨0, by omega⟩) 1)) z)
    (fun c c' e => Subtype.ext (funext fun y => by
      have : ∀ i, c.1 (x i) = c'.1 (x i) := congrFun e
      simp only [a1 y _ (.id _) continuous_id _ c.2, a1 y _ (.id _) continuous_id _ c'.2, this])) (eb ▸ rg)
  rw [eb] at kj fin
  have := Module.Finite.of_basis B
  have fr : finrank K H = 2 * h - 2 := by rw [finrank_eq_card_basis B, Fintype.card_fin]
  let P : S → End _ (ContinuousTwistedCocycles χ) := fun κ => (LinearMap.funLeft _ _ (r κ)).restrict fun _ => rz κ (ev := .id _)
  have pb : ∀ κ, P κ β = β := fun κ => Subtype.ext (funext fun y => congrArg (· - 1) (rχ κ y))
  choose T hT using fun κ => kq _ (pb κ)
  have tm : ∀ κ κ', T (κ * κ') = T κ' * T κ := fun κ κ' => ex fun c => by
    rw [End.mul_apply, hT, hT, hT]
    exact congrArg π (Subtype.ext (funext fun y => congrArg c.1 (Subtype.ext (by simp [er]))))
  have tr : ∀ κ (J : Matrix _ _ _) n, (∀ i, IsSurfaceFoxVector x χ (r κ (x i)) (J i)) → (∀ w, mu X (J *ᵥ w) = n * mu X w) → LinearMap.trace _ _ (T κ) = φ (J.trace - 1 - n) := fun κ J n j1 j2 => by
    obtain ⟨A, b1, b2⟩ := kj (J.map φ) (φ n) _ (pb κ) (fun c => funext fun i => by rw [← RingHom.map_mulVec]; exact congrArg φ (j1 i _ (.id _) continuous_id _ c.2).symm) (s1_mu φ j2)
    rw [show T κ = A from ex fun c => by rw [hT, b1], b2]
    simp [AddMonoidHom.map_trace]
  have r0 : ((2 * h - 2 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have t0 : ∀ κ, ∃ t, LinearMap.trace _ _ (T κ) = φ t ∧ constantCoeff t = (2 * h - 2 : ℕ) := fun κ => ⟨_, tr κ (of fun i => α (r κ (x i))) _ (fun _ => a1 _) (m2 κ), by
    rw [map_sub, map_sub, AddMonoidHom.map_trace, c0, m1, Nat.cast_sub (by omega)]
    simp; ring⟩
  have : O.Normal := ⟨fun y m q => cr.2 _ (hG _ (inn ⟨q, rfl⟩)).1 y m⟩
  let C : S := ⟨c, ce.1, fun y z e => (d _ _).1 ((k1 _).2.2.2 fun l o => by
    have := o.2.2 _ (z * y⁻¹).2 _ y.2
    rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right, e, show l (c y) = l y from congrFun (hc l o) y, ← e] at this
    exact left_eq_add.1 (this.trans (add_comm _ _)))⟩
  obtain ⟨s, hs⟩ := eq_smul_one_of_commute_span_top ((span_top_iff_trace_gram_det_ne_zero (S := T '' {κ | κ.1 ∈ G}) fr).2 (by
    choose κ o1 o2 using fun i => show ∃ κ : S, κ.1 ∈ G ∧ ∀ y, (k i y : Q) = κ.1 y from
      let ⟨⟨_, ⟨κ, m, e⟩, n⟩, o⟩ := g1 i; ⟨⟨κ, (hG κ m).1, fun y z w => (d1 _ _).2 fun l cl => (Subtype.ext ((n y).trans (e ▸ w.symm)) : k i y = z) ▸ o l cl y⟩, m, fun y => e ▸ n y⟩
    refine ⟨fun i => T (κ i), fun i => ⟨_, o1 i, rfl⟩, fun z => g3 (fi ?_)⟩
    rw [map_zero, ← z, RingHom.map_det]
    congr 1
    ext i j
    obtain ⟨J, -, j1, -, n, -, j2, j3, -⟩ := g2 i j
    rw [of_apply, ← tm, tr _ J n (fun l => by convert j1 l using 1; exact Subtype.ext (by simp [er, o2])) j2, ← j3]
    rfl)) (T C) (by
    rintro _ ⟨κ, m, rfl⟩
    obtain ⟨q, e⟩ := ce.2 _ m
    have eq : ∀ y : O, MulAut.conjNormal q y = r (C * κ * C⁻¹ * κ⁻¹) y := fun y => Subtype.ext (by rw [er]; exact DFunLike.congr_fun e y.1)
    lift q to O using i2_mem { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf } cr.1 q fun l cl y => eq y ▸ (d1 _ _).1 (rχ _ y) l cl
    have e1 : T (C * κ * C⁻¹ * κ⁻¹) = φ (χ q) • 1 := ex fun z => by
      rw [hT, show P _ z = χ q • z + (-z.1 q) • β from Subtype.ext (funext fun y => (congrArg z.1 ((eq y).symm.trans (Subtype.ext (by simp)))).trans (twistedCocycle_conj₂ z.2 q y)), map_add, πs, πs, πb]
      simp
    have e2 : T κ * T C = φ (χ q) • (T C * T κ) := by rw [← tm, show C * κ = C * κ * C⁻¹ * κ⁻¹ * κ * C by group, tm, tm, e1]; simp
    obtain ⟨t, t1, t2⟩ := t0 (κ * C)
    have := congrArg (LinearMap.trace _ _) e2
    rw [map_smul, LinearMap.trace_mul_comm, ← tm, t1, smul_eq_mul, right_eq_mul₀ ((map_ne_zero_iff _ fi).2 fun z => r0 (by rw [← t2, z, map_zero]))] at this
    rw [e2, this, one_smul])
  obtain ⟨s, rfl, w⟩ := scalar_integral_and_specializes h2 fi s (of fun i => α (r C (x i))) fun w o => by
    obtain ⟨z, rfl⟩ := (rg w).1 o
    exact (fin z (P C z) s (by rw [← hT, hs]; rfl)).imp fun n e i => (e i).trans (congrArg (φ · - _) (a1 _ _ (.id _) continuous_id _ z.2))
  have s1 : constantCoeff s = 1 := by
    obtain ⟨t, t1, t2⟩ := t0 C
    rw [hs, map_smul, LinearMap.trace_one, fr, smul_eq_mul, ← map_natCast φ, ← map_mul, fi.eq_iff] at t1
    rwa [← t1, map_mul, map_natCast, mul_eq_right₀ r0] at t2
  refine ⟨s, s1, fun e ce z m y y' e1 e2 => ?_⟩
  obtain rfl : y' = r C y := Subtype.ext (e1.trans (er C y).symm)
  have v : ∀ i, z (r C (x i)) = ((of fun i => α (r C (x i))).map e *ᵥ (z ∘ x)) i := fun i => a1 _ _ e ce z m
  have v1 : z (r C y) - e s * z y = ∑ i, e (α y i) * (z (r C (x i)) - e s * z (x i)) := by
    rw [show z (r C y) = _ from a1 y _ e ce (z ∘ r C) (rz C m), a1 y _ e ce z m]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm, Function.comp]
  rw [← sub_eq_zero, v1]
  by_cases n : ∀ i, e (X i) = 0
  · obtain rfl : e = (zC p).comp constantCoeff := continuous_eval_mvPowerSeries_ext ce (SurfaceActionWeightCriterion.continuous_zC.comp cc) fun i => by simp [n]
    rw [RingHom.coe_comp, ← Matrix.map_map, c0, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at v
    simp [v, s1]
  · obtain ⟨j, n⟩ := not_forall.1 n
    have := w _ e _ ((f2 _ e ce _).2 ⟨z, m, rfl⟩) j
    simp only [← v, Function.comp] at this
    refine (mul_eq_zero.1 ?_).resolve_left n
    simp only [Finset.mul_sum, mul_left_comm (e (X j)), this]
    simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, a2, map_sub, e2, map_one, sub_self, zero_mul]
end ProPGrothendieck.IR
