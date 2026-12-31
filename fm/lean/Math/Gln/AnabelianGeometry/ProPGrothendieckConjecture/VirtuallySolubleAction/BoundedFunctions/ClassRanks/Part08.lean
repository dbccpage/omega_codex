import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
def differentiatesAlong {p h : ℕ} [Fact p.Prime] {V : Type} [Group V] (χ : V →* SurfacePowerSeriesRing p h) (l : V → ℤ_[p]) (D : SurfacePowerSeriesRing p h →+ SurfacePowerSeriesRing p h) : Prop := Continuous D ∧ (∀ x y, D (x * y) = x * D y + D x * y) ∧ ∀ y, D (χ y) = C (l y) * χ y
section
variable {p : ℕ} [Fact p.Prime] {V I J : Type} [Group V] [TopologicalSpace V] [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]}
omit [Fintype I] in
theorem continuous_mvPowerSeries_hom_map_C {e : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p]} (c : Continuous e) (a : ℤ_[p]) : e (C a) = C a :=
  congrFun (PadicInt.denseRange_intCast.equalizer (g := fun a => e (C a)) (h := C) (c.comp WithPiTopology.continuous_C) WithPiTopology.continuous_C (funext fun n => by simp)) a
theorem exists_continuous_derivation_one_add_X (w : I → ℤ_[p]) (j : I → J) (hj : Function.Injective j) : ∃ D : MvPowerSeries J ℤ_[p] →+ MvPowerSeries J ℤ_[p], Continuous D ∧ (∀ x y, D (x * y) = x * D y + D x * y) ∧
    (∀ i, D (1 + X (j i)) = C (w i) * (1 + X (j i))) ∧ ∀ k, (∀ i, k ≠ j i) → D (X k) = 0 := by
  refine ⟨.mk' (fun f => ∑ i, C (w i) * (1 + X (j i)) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) (j i) f) fun a b => by simp only [map_add, mul_add _ (CompatibilityTheory.MvPowerSeries.pderiv _ _ _), Finset.sum_add_distrib],
    continuous_finsetSum _ fun i _ => (continuous_const_mul _).comp (show Continuous (CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) (j i)) from continuous_pi fun d => ?_), fun a b => ?_, fun i => ?_, fun k n => Finset.sum_eq_zero fun i _ => by rw [pderiv_X_of_ne (n i), mul_zero]⟩
  · exact ((WithPiTopology.continuous_coeff _ (d + .single (j i) 1)).mul continuous_const).congr fun f => (coeff_pderiv f d).symm
  · simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [AddMonoidHom.mk'_apply, Finset.sum_eq_single i (fun k _ n => by rw [map_add, pderiv_one, pderiv_X_of_ne (hj.ne n.symm), add_zero, mul_zero]) (by simp), map_add, pderiv_one, pderiv_X_self, zero_add, mul_one]
theorem derivation_map_one_eq_zero {R : Type} [Ring R] {D : R →+ R} (h : ∀ x y, D (x * y) = x * D y + D x * y) : D 1 = 0 := by simpa using h 1 1
variable [IsTopologicalGroup V] (u : IsUniversalCharacterBasis x χ)
include u
omit [Fintype I] [IsTopologicalGroup V] in
theorem derivation_character_eq_C_mul {θ : V →* MvPowerSeries J ℤ_[p]} (cθ : Continuous θ) {D : MvPowerSeries J ℤ_[p] →+ MvPowerSeries J ℤ_[p]} (cD : Continuous D) (h : ∀ x y, D (x * y) = x * D y + D x * y)
    {l : V → ℤ_[p]} (c : Continuous l) (m : ∀ y z, l (y * z) = l y + l z) (k : ∀ i, D (θ (x i)) = C (l (x i)) * θ (x i)) (y) : D (θ y) = C (l y) * θ y := by
  have l1 : l 1 = 0 := by simpa using m 1 1
  refine mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨{y | D (θ y) = C (l y) * θ y}, fun {a b} (s : _ = _) (t : _ = _) => show _ = _ by rw [map_mul, h, s, t, m, map_add]; ring⟩, show _ = _ by simp [l1, derivation_map_one_eq_zero h]⟩, fun {a} (s : _ = _) => show _ = _ from ?_⟩
    (isClosed_eq (cD.comp cθ) ((WithPiTopology.continuous_C.comp c).mul cθ)) k y
  have e : θ a * θ a⁻¹ = 1 := by simp [← map_mul]
  have f := h (θ a) (θ a⁻¹)
  have g : (C (l a) : MvPowerSeries J ℤ_[p]) + C (l a⁻¹) = 0 := by rw [← map_add, ← m, mul_inv_cancel, l1, map_zero]
  rw [e, derivation_map_one_eq_zero h, s] at f
  linear_combination (-θ a⁻¹) * f - θ a⁻¹ * g - (D (θ a⁻¹) + C (l a) * θ a⁻¹) * e
omit [Fintype I] [IsTopologicalGroup V] in
theorem addHom_ext_on_universal_character {f g : MvPowerSeries I ℤ_[p] →+ MvPowerSeries J ℤ_[p]} (cf : Continuous f) (cg : Continuous g) (h : ∀ y, f (χ y) = g (χ y)) (r) : f r = g r :=
  congrFun ((denseRange_linearCombination_character u).equalizer cf cg (funext fun a => by simp [Finsupp.linearCombination_apply, Finsupp.sum, -zsmul_eq_mul, h])) r
omit [Fintype I] [IsTopologicalGroup V] in
theorem constantCoeff_universal_character₂ (v) : constantCoeff (χ v) = 1 := mem_closed_subgroup_of_generators_mem₄ u (((constantCoeff (σ := I) (R := ℤ_[p])).toMonoidHom.comp χ).eqLocus 1)
  (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.2.1) continuous_const) (fun i => show constantCoeff (χ _) = 1 by simp [u.2.2.2.2.1]) v
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hQ : ProP p Q) {O U : Subgroup Q}
  {h h' : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {x' : Fin h' ⊕ Fin h' → U} {χ' : U →* SurfacePowerSeriesRing p h'}
include hQ
theorem exists_finite_spanning_padic_homs (u : IsUniversalSurfaceCharacter x χ) : ∃ (n : ℕ) (l : Fin n → Q → ℤ_[p]), (∀ a, IsZeroExtendedHom O (l a) ∧ IsZeroExtendedHom O (zC p ∘ l a)) ∧ ∀ m : Q → ℂ_[p], IsZeroExtendedHom O m → ∃ c : Fin n → ℂ_[p], ∀ y, m y = ∑ a, c a * zC p (l a y) := by
  have ub := ub_of_uv hQ u
  let l : Fin h ⊕ Fin h → Q → ℤ_[p] := fun i q => if h : q ∈ O then coeff (.single i 1) (χ ⟨q, h⟩) else 0
  have lo : ∀ i (q : O), l i q = coeff (.single i 1) (χ q) := fun i q => dif_pos q.2
  have hl : ∀ i, IsZeroExtendedHom O (l i) := fun i => ⟨continuous_of_cover_nhds (s := fun t : Prop => {q | q ∈ O ↔ t}) (fun q => ⟨q ∈ O, IsOpen.mem_nhds (by
      by_cases o : q ∈ O
      · simp only [o, iff_true]; exact u.1
      · simp only [o, iff_false]; exact (O.isClosed_of_isOpen u.1).isOpen_compl) Iff.rfl⟩) fun t => by
      by_cases o : t
      · exact continuousOn_iff_continuous_domRestrict.2 (((WithPiTopology.continuous_coeff _ _).comp (u.2.2.1.comp (continuous_subtype_val.subtype_mk fun q => q.2.2 o))).congr fun q => (lo i ⟨_, q.2.2 o⟩).symm)
      · exact continuousOn_const.congr fun q h => dif_neg fun a => o (h.1 a),
    fun q h => dif_neg h, fun a s b t => by
      rw [lo i ⟨a, s⟩, lo i ⟨b, t⟩]
      refine (lo i (⟨a, s⟩ * ⟨b, t⟩)).trans ?_
      rw [map_mul]
      simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, constantCoeff_universal_character₂ ub, add_comm]⟩
  have hz : ∀ i, IsZeroExtendedHom O (zC p ∘ l i) := fun i => ⟨continuous_padicInt_to_padicComplex₂.comp (hl i).1, fun y n => by simp [(hl i).2.1 y n], fun a s b t => by simp [(hl i).2.2 a s b t]⟩
  let e := (Fintype.equivFin (Fin h ⊕ Fin h)).symm
  refine ⟨_, l ∘ e, fun a => ⟨hl _, hz _⟩, fun m hm => ⟨fun a => m (x (e a)), fun y => ?_⟩⟩
  refine .trans ?_ (e.sum_comp fun i => m (x i) * zC p (l i y)).symm
  by_cases o : y ∈ O
  · let F : O →* Multiplicative ℂ_[p] := .mk' (fun y => .ofAdd (m y - ∑ i, m (x i) * zC p (l i y))) fun a b => by
      rw [← ofAdd_add, Subgroup.coe_mul, hm.2.2 _ a.2 _ b.2]
      simp only [fun i => (hl i).2.2 _ a.2 _ b.2, map_add, mul_add, Finset.sum_add_distrib]
      exact congrArg _ (by ring)
    exact sub_eq_zero.1 (mem_closed_subgroup_of_generators_mem₄ ub F.ker (isClosed_eq (f := F) (continuous_ofAdd.comp (((hm.1.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (hz i).1))).comp continuous_subtype_val)) continuous_const)
      (fun j => show m _ - _ = 0 by simp [lo, u.2.2.2, coeff_X, coeff_one, Finsupp.single_left_inj, apply_ite]) ⟨y, o⟩)
  · simp [hm.2.1 y o, fun i => (hl i).2.1 y o]
theorem exists_differentiatesAlong (u : IsUniversalSurfaceCharacter x χ) (l : O → ℤ_[p]) (c : Continuous l) (m : ∀ y z, l (y * z) = l y + l z) : ∃ D, differentiatesAlong χ l D := by
  obtain ⟨D, d1, d2, d3, -⟩ := exists_continuous_derivation_one_add_X (l ∘ x) id Function.injective_id
  exact ⟨D, d1, d2, derivation_character_eq_C_mul (ub_of_uv hQ u) u.2.2.1 d1 d2 c m fun i => by rw [u.2.2.2]; exact d3 i⟩
theorem t0_geo (u : IsUniversalSurfaceCharacter x χ) (u' : IsUniversalSurfaceCharacter x' χ') (le : O ≤ U) : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R) (t : R) (φ : SurfacePowerSeriesRing p h →+* R) (ψ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h') (s : SurfacePowerSeriesRing p h' →+* R),
    Prime t ∧ Function.Injective φ ∧ Continuous ψ ∧ (∀ y, ψ (χ y) = χ' (Subgroup.inclusion le y)) ∧ (∀ r, t ∣ φ r - s (ψ r)) ∧ (∀ r, t ∣ s r → r = 0) ∧
    ∀ (l : U → ℤ_[p]) D₁ D₀, differentiatesAlong χ (l ∘ Subgroup.inclusion le) D₁ → differentiatesAlong χ' l D₀ → ∃ D : R →+ R, (∀ x y, D (x * y) = x * D y + D x * y) ∧ (∀ r, φ (D₁ r) = D (φ r)) ∧ (∀ r, s (D₀ r) = D (s r)) ∧ t ∣ D t := by
  have ub := ub_of_uv hQ u
  have ub' := ub_of_uv hQ u'
  let J := (Fin h' ⊕ Fin h') ⊕ (Fin h ⊕ Fin h)
  have cc := WithPiTopology.continuous_constantCoeff (σ := Fin h' ⊕ Fin h') ℤ_[p]
  have X1 : ∀ i, χ (x i) - 1 = X i := fun i => by simp [u.2.2.2]
  obtain ⟨s, cs, hs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (J := Option J) (fun i : Fin h' ⊕ Fin h' => X (some (.inl i))) (by simp)
  obtain ⟨ψ, cψ, hψ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i => χ' (Subgroup.inclusion le (x i)) - 1) (by simp [constantCoeff_universal_character₂ ub'])
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i => s (χ' (Subgroup.inclusion le (x i))) * (1 + X none * X (some (.inr i))) - 1) fun i => by
    have := RingHom.congr_fun (continuous_eval_mvPowerSeries_ext (e := constantCoeff.comp s) ((WithPiTopology.continuous_constantCoeff _).comp cs) cc fun i => by simp [hs]) (χ' (Subgroup.inclusion le (x i)))
    simpa [constantCoeff_universal_character₂ ub', sub_eq_zero] using this
  obtain ⟨ρ, cρ, hρ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (J := Fin h' ⊕ Fin h') (fun j : Option J => j.elim 0 (Sum.elim X 0)) (by rintro (_ | _ | _) <;> simp)
  let E := optionEquivLeft J ℤ_[p]
  let K := PowerSeries.constantCoeff.comp E.toRingEquiv.toRingHom
  have cK : Continuous K := continuous_pi fun d => (WithPiTopology.continuous_coeff _ _).congr fun f => (coeff_coeff_optionEquivLeft f 0 d).symm.trans (by rw [PowerSeries.coeff_zero_eq_constantCoeff]; rfl)
  have ci : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  refine ⟨_, _, inferInstance, inferInstance, X none, φ, ψ, s, (MulEquiv.prime_iff E).1 (by rw [optionEquivLeft_X_none]; exact PowerSeries.X_prime), (injective_iff_map_eq_zero φ).2 fun f z => ?_, cψ,
    mem_closed_subgroup_of_generators_mem₄ ub ((ψ.toMonoidHom.comp χ).eqLocus (χ'.comp (Subgroup.inclusion le))) (isClosed_eq (cψ.comp u.2.2.1) (u'.2.2.1.comp ci)) fun i => show ψ (χ _) = χ' _ by simp [u.2.2.2, hψ], fun r => ?_, ?_, fun l D₁ D₀ d₁ d₀ => ?_⟩
  · refine MvPowerSeries.ext fun d => (show Function.Injective (zC p) from (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective) ?_
    refine (fun H => by simpa using seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) 1 H d : (∀ v, _ → _ → _) → _) fun v cv _ => ?_
    obtain ⟨b, b0, b1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨i, hi⟩ := Finite.exists_max fun j : Option (Fin h ⊕ Fin h) => ‖j.elim b fun i => v (X i)‖
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_eq_mul_self (i.elim b fun i => v (X i))
    have t1 : ‖τ‖ * ‖τ‖ < 1 := by rw [← norm_mul, ← hτ]; cases i; exacts [b1, norm_map_X_lt_one cv _]
    rw [hτ, norm_mul] at hi
    have t0 : 0 < ‖τ‖ := (norm_nonneg _).lt_of_ne fun e => by simpa [← e, b0.not_ge] using hi none
    replace t1 : ‖τ‖ < 1 := by nlinarith
    obtain ⟨w, cw, hw, -⟩ := exists_continuous_eval_hasSum (p := p) (fun j : Option J => j.elim τ (Sum.elim 0 fun i => v (X i) / τ)) (by
      rintro (_ | _ | i)
      exacts [t1, by simp, (norm_div _ _).trans_lt (((div_le_iff₀ t0).2 (hi (some i))).trans_lt t1)])
    have e := RingHom.congr_fun (continuous_eval_mvPowerSeries_ext (e := w.comp s) (e' := (zC p).comp constantCoeff) (cw.comp cs) (continuous_padicInt_to_padicComplex₂.comp cc) fun i => by simp [hs, hw])
    rw [← continuous_eval_mvPowerSeries_ext (e := w.comp φ) (cw.comp cφ) cv fun i => by simpa [hφ, hw, mul_div_cancel₀ _ (norm_pos_iff.1 t0), constantCoeff_universal_character₂ ub'] using congrArg (· * (1 + v (X i)) - 1) (e (χ' (Subgroup.inclusion le (x i))))]
    simp [z]
  · rw [← map_dvd_iff E, optionEquivLeft_X_none, PowerSeries.X_dvd_iff]
    exact (map_sub K _ _).trans (sub_eq_zero.2 (RingHom.congr_fun (continuous_eval_mvPowerSeries_ext (e := K.comp φ) (e' := K.comp (s.comp ψ)) (cK.comp cφ) (cK.comp (cs.comp cψ)) fun i => by simp [hφ, hψ, K, E]) r))
  · rintro r ⟨a, e⟩
    have := RingHom.congr_fun (continuous_eval_mvPowerSeries_ext (e := ρ.comp s) (e' := .id _) (cρ.comp cs) continuous_id fun i => by simp [hs, hρ]) r
    simpa [e, hρ] using this.symm
  have iv : ∀ y, IsUnit (χ' y) := fun y => (Group.isUnit y).map χ'
  have cl : Continuous l := by
    refine ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp (d₀.1.comp u'.2.2.1)).congr fun y => ?_
    simp [d₀.2.2, constantCoeff_universal_character₂ ub']
  have ml : ∀ y z, l (y * z) = l y + l z := fun y z => by
    have := congrArg constantCoeff (d₀.2.2 (y * z))
    rw [map_mul χ', d₀.2.1, d₀.2.2, d₀.2.2] at this
    simpa [constantCoeff_universal_character₂ ub', add_comm] using this.symm
  obtain ⟨D, d1, d2, d3, d4⟩ := exists_continuous_derivation_one_add_X (J := Option J) (l ∘ x') (fun i => some (.inl i)) fun _ _ e => Sum.inl_injective (Option.some_injective _ e)
  have e0 := derivation_character_eq_C_mul ub' (θ := s.toMonoidHom.comp χ') (cs.comp u'.2.2.1) d1 d2 cl ml fun i => show D (s (χ' _)) = _ * s (χ' _) by rw [u'.2.2.2, map_add s, map_one, hs]; exact d3 i
  have e1 := derivation_character_eq_C_mul ub (θ := φ.toMonoidHom.comp χ) (cφ.comp u.2.2.1) d1 d2 (cl.comp ci) (fun y z => by simp [ml]) fun i => show D (φ (χ _)) = _ * φ (χ _) by
    rw [u.2.2.2, map_add φ, map_one, hφ, add_sub_cancel, d2, map_add D, d2, derivation_map_one_eq_zero d2, d4 _ (by simp), d4 _ (by simp), Function.comp_apply]
    linear_combination (1 + X none * X (some (.inr i))) * e0 (Subgroup.inclusion le (x i))
  exact ⟨D, d2, addHom_ext_on_universal_character ub (f := φ.toAddMonoidHom.comp D₁) (g := D.comp φ.toAddMonoidHom) (cφ.comp d₁.1) (d1.comp cφ) fun y => (congrArg φ (d₁.2.2 y)).trans ((map_mul φ _ _).trans (by rw [continuous_mvPowerSeries_hom_map_C cφ]; exact (e1 y).symm)),
    addHom_ext_on_universal_character ub' (f := s.toAddMonoidHom.comp D₀) (g := D.comp s.toAddMonoidHom) (cs.comp d₀.1) (d1.comp cs) fun y => (congrArg s (d₀.2.2 y)).trans ((map_mul s _ _).trans (by rw [continuous_mvPowerSeries_hom_map_C cs]; exact (e0 y).symm)),
    d4 none (by simp) ▸ dvd_zero _⟩
theorem t0_sh (a : IsOpenAbelianQuotient O U) {ω : Pt p U} (c : Continuous ω) (n : ω.comp (Subgroup.inclusion a.2.1) ≠ 1) (s : Finset (charactersTrivialOnSubgroup p a.2.1)) {ζ} (z : ζ ∉ s) {v} (m : v ∈ ContinuousTwistedCocycles (ω * ζ.1)) :
    v ∘ Subgroup.inclusion a.2.1 ∈ TwistedCoboundaries (ω.comp (Subgroup.inclusion a.2.1)) ⊔ ⨆ η ∈ s, (ContinuousTwistedCocycles (ω * η.1)).map (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1)) ↔ v ∈ TwistedCoboundaries (ω * ζ.1) := by
  refine ⟨fun H => ?_, fun H => ?_⟩
  swap
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 H
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨r, funext fun y => by simp [trivialCharacter_apply_eq_one_of_mem a ζ (y := Subgroup.inclusion a.2.1 y) y.2]⟩)
  let k : U → O → O := fun u y => ⟨u.1⁻¹ * y * u, by
    simpa [commutatorElement_def] using O.mul_mem (a.2.2 (Subgroup.commutator_mem_commutator (U.inv_mem u.2) (a.2.1 y.2))) y.2⟩
  have ki : ∀ u y, Subgroup.inclusion a.2.1 (k u y) = u⁻¹ * Subgroup.inclusion a.2.1 y * u := fun _ _ => rfl
  have key : ∀ (η : charactersTrivialOnSubgroup p a.2.1), ∀ c ∈ ContinuousTwistedCocycles (ω * η.1), ∀ u y, (ω * η.1) u * c (Subgroup.inclusion a.2.1 (k u y)) = c (Subgroup.inclusion a.2.1 y) + c u * (ω (Subgroup.inclusion a.2.1 y) - 1) := fun η c m u y => by
    have f := (mem_Zc_iff_continuous_cocycle.1 m).2
    have := f u (u⁻¹ * Subgroup.inclusion a.2.1 y * u)
    rw [← mul_assoc, mul_inv_cancel_left, f, MonoidHom.mul_apply, trivialCharacter_apply_eq_one_of_mem a η (y := Subgroup.inclusion a.2.1 y) y.2] at this
    rw [ki]
    linear_combination -this
  have un : ∀ (ψ : Pt p U) u, ψ u ≠ 0 := fun ψ u => ((Group.isUnit u).map ψ).ne_zero
  have B : v ∘ Subgroup.inclusion a.2.1 ∈ TwistedCoboundaries (ω.comp (Subgroup.inclusion a.2.1)) := by
    induction s using Finset.induction_on generalizing v with
    | empty => simpa using H
    | insert η s _ ih =>
      obtain ⟨u, hu⟩ : ∃ u, η.1 u ≠ ζ.1 u := not_forall.1 fun e => z (Finset.mem_insert.2 (.inl (Subtype.ext (MonoidHom.ext e)).symm))
      let T : (O → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := (ω * η.1) u • LinearMap.funLeft _ _ (k u) - LinearMap.id
      have tk : ∀ (θ : charactersTrivialOnSubgroup p a.2.1), ∀ c ∈ ContinuousTwistedCocycles (ω * θ.1), T (c ∘ Subgroup.inclusion a.2.1) = (η.1 u / θ.1 u - 1) • c ∘ Subgroup.inclusion a.2.1 + (η.1 u / θ.1 u * c u) • fun y => ω.comp (Subgroup.inclusion a.2.1) y - 1 :=
        fun θ c m => funext fun y => by
          have := key θ c m u y
          have := un θ.1 u
          simp only [T, MonoidHom.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, LinearMap.funLeft_apply, Function.comp_apply, LinearMap.id_apply, smul_eq_mul, MonoidHom.comp_apply] at *
          field_simp
          linear_combination η.1 u * ‹_ = _›
      have bm := fun r : ℂ_[p] => Submodule.smul_mem _ r (sub_one_mem_bc (ω.comp (Subgroup.inclusion a.2.1)))
      have : T (v ∘ Subgroup.inclusion a.2.1) ∈ TwistedCoboundaries (ω.comp (Subgroup.inclusion a.2.1)) ⊔ ⨆ η ∈ s, (ContinuousTwistedCocycles (ω * η.1)).map (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion a.2.1)) := Submodule.mem_comap.1 <| (show (_ : Submodule ℂ_[p] (O → ℂ_[p])) ≤ Submodule.comap T _ from
        sup_le (Submodule.span_le.2 (by
          rintro _ rfl
          refine Submodule.mem_comap.2 (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨(ω * η.1) u - 1, funext fun y => ?_⟩))
          simp [T, ki, sub_mul, mul_right_comm (ω u)⁻¹, un]))
        (iSup₂_le fun θ o => by
          rintro _ ⟨c, m, rfl⟩
          refine Submodule.mem_comap.2 ((tk θ c m).symm ▸ add_mem ?_ (Submodule.mem_sup_left (bm _)))
          rcases Finset.mem_insert.1 o with rfl | o
          · simp [un]
          · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem θ (Submodule.mem_iSup_of_mem o ⟨c, m, rfl⟩))))) H
      rw [tk ζ v m, Submodule.add_mem_iff_left _ (Submodule.mem_sup_left (bm _)), Submodule.smul_mem_iff _ (sub_ne_zero.2 fun e => hu ((div_eq_one_iff_eq (un _ _)).1 e))] at this
      exact ih (fun o => z (Finset.mem_insert_of_mem o)) m this
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 B
  obtain ⟨y, hy⟩ := not_forall.1 fun e => n (MonoidHom.ext e)
  refine Submodule.mem_span_singleton.2 ⟨r, funext fun u => mul_right_cancel₀ (sub_ne_zero.2 hy) ?_⟩
  have := key ζ v m u y
  have e := fun y => (congrFun hr y).symm
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, MonoidHom.one_apply] at e ⊢
  rw [e, e, ki, map_mul ω, map_mul ω, mul_right_comm, ← map_mul ω, inv_mul_cancel, map_one, one_mul] at this
  linear_combination this
end ProPGrothendieck.VirtuallySolubleAction
