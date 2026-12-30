import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
open scoped Classical
theorem exists_valuationSubring_extension_mem_iff {F E : Type} [Field F] [Field E] (e : F →+* E) (U : ValuationSubring F) :
    ∃ V : ValuationSubring E, ∀ z, e z ∈ V ↔ z ∈ U := by
  obtain ⟨V, h1, h2⟩ := (U.toLocalSubring.map e).exists_le_valuationSubring
  have h3 : ∀ z ∈ U, e z ∈ V := fun z hz => h1 ⟨z, hz, rfl⟩
  refine ⟨V, fun z => ⟨fun h => by_contra fun hz => ?_, h3 z⟩⟩
  have h4 : z⁻¹ ∈ U := (U.mem_or_inv_mem z).resolve_left hz
  have h0 : z ≠ 0 := by rintro rfl; exact hz U.zero_mem
  have h5 : IsUnit (Subring.inclusion h1 ⟨e z⁻¹, z⁻¹, h4, rfl⟩) :=
    IsUnit.of_mul_eq_one ⟨e z, h⟩ (Subtype.ext (by simp [h0]))
  obtain ⟨⟨_, w, hw, rfl⟩, h6⟩ := (isUnit_of_map_unit _ _ h5).exists_right_inv
  have h7 : z⁻¹ * w = 1 := e.injective (by simpa using congrArg Subtype.val h6)
  exact hz ((inv_mul_eq_one₀ h0).1 h7 ▸ hw)
theorem exists_place_restriction_along_embedding {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M N : CoordinatisedFunctionField k} (j : M.F →+* N.F) (hc : ∀ a, j (M.κ a) = N.κ a) (hx : j M.x = N.x) :
    ∃ (d : N.FunctionFieldPlace → M.FunctionFieldPlace) (m : N.FunctionFieldPlace → ℤ), d.Surjective ∧ ∀ Q, CoordinatisedFunctionField.xp (d Q) = CoordinatisedFunctionField.xp Q ∧ CoordinatisedFunctionField.e Q = m Q * CoordinatisedFunctionField.e (d Q) ∧
      ∀ f, (j f ∈ Q.1 ↔ f ∈ (d Q).1) ∧ CoordinatisedFunctionField.ev Q (j f) = CoordinatisedFunctionField.ev (d Q) f ∧ ord Q (j f) = m Q * ord (d Q) f := by
  let _ := j.toAlgebra
  have h1 : IsScalarTower (RatFunc k) M.F N.F := IsScalarTower.of_algebraMap_eq' (by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_C, NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂]; exact (hc a).symm
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]; exact hx.symm)
  have h2 : IsScalarTower k M.F N.F := IsScalarTower.of_algebraMap_eq fun a => (hc a).symm
  have h3 : FiniteDimensional M.F N.F := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  choose d hd using (FunctionFieldAdelesRiemannRoch.fund (k := k) (F := M.F) N.F).1
  choose t ht using fun P : M.FunctionFieldPlace => exists_isUnif_thm P
  refine ⟨d, fun Q => ord Q (j (t (d Q))), fun P => ?_, fun Q => ?_⟩
  · obtain ⟨Q, hQ⟩ := FunctionFieldAdelesRiemannRoch.exists_place_comap_eq₃ N.F P
    exact ⟨Q, Subtype.ext ((hd Q).symm.trans hQ)⟩
  have hm : ∀ f, j f ∈ Q.1 ↔ f ∈ (d Q).1 := fun f => by rw [← hd Q]; rfl
  have ho : ∀ f, ord Q (j f) = ord Q (j (t (d Q))) * ord (d Q) f := FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul (hd Q) (ht _)
  have hv : ∀ f, CoordinatisedFunctionField.ev Q (j f) = CoordinatisedFunctionField.ev (d Q) f := fun f => by
    by_cases hf : f ∈ (d Q).1
    · apply NodalCurveReduction.ev_eq_of_valuation_sub_lt_one
      rw [← hc, ← map_sub, valuation_map_lt_one_iff_of_mem_iff₂ hm]
      exact NodalCurveReduction.valuation_sub_ev_lt_one _ hf
    · rw [NodalCurveReduction.place_ev_of_not_mem _ hf, NodalCurveReduction.place_ev_of_not_mem _ (mt (hm f).1 hf)]
  refine ⟨?_, ?_, fun f => ⟨hm f, hv f, ho f⟩⟩
  · simp only [CoordinatisedFunctionField.xp, ← hx, hm, hv]
  · simp only [CoordinatisedFunctionField.e, ← hx, hm, hv, ← hc, ← map_sub]
    split_ifs
    · exact ho _
    · rw [ho M.x, mul_neg]
theorem directionRestriction_of : G0 → DirectionRestriction := by
  intro _ K _ _ _ k _ _ _ O π hπ T B N Ψ _ _ M Φ i
  have ic : ∀ a, (i : M.F →+* N.F) (M.κ a) = N.κ a := fun a => by
    rw [← NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂, ← NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂]; exact i.commutes _
  have ix : (i : M.F →+* N.F) M.x = N.x := i.commutes _
  have hG : ∀ (U : ValuationSubring M.F) (V : ValuationSubring N.F), (∀ z, (i : M.F →+* N.F) z ∈ V ↔ z ∈ U) → ∀ c ρ,
      (NodalCurveReduction.IsGaussValuation₂ O N c ρ V ↔ NodalCurveReduction.IsGaussValuation₂ O M c ρ U) := fun U V h c ρ => by
    simp only [NodalCurveReduction.IsGaussValuation₂, ← ic, ← ix, ← map_sub, ← map_div₀ (i : M.F →+* N.F), h, valuation_map_eq_one_iff h]
  have h1 : ∀ w : Ψ.V, ∃ v : Φ.V, Φ.i v = Ψ.i w ∧ ∀ z, (i : M.F →+* N.F) z ∈ Ψ.R w ↔ z ∈ Φ.R v := fun w => by
    obtain ⟨v, ⟨a, b⟩, -⟩ := Φ.all (Ψ.i w) ((Ψ.R w).comap i) ((hG _ _ (fun _ => Iff.rfl) _ _).1 (Ψ.ga w))
    exact ⟨v, a, fun z => by rw [b]; rfl⟩
  choose q hq hR using h1
  have h2 : q.Surjective := fun v => by
    obtain ⟨V, hV⟩ := exists_valuationSubring_extension_mem_iff (i : M.F →+* N.F) (Φ.R v)
    obtain ⟨w, ⟨a, rfl⟩, -⟩ := Ψ.all (Φ.i v) V ((hG _ _ hV _ _).2 (Φ.ga v))
    exact ⟨w, (Φ.all (Φ.i v) _ (Φ.ga v)).unique ⟨(hq w).trans a, SetLike.ext fun z => (hR w z).symm.trans (hV z)⟩ ⟨rfl, rfl⟩⟩
  choose ψ hψ using fun w => exists_residueField_hom_of_mem_iff (Φ.rs (q w)) (Ψ.rs w) (hR w)
  have hc : ∀ w a, ψ w ((Φ.F (q w)).κ a) = (Ψ.F w).κ a := fun w a => by
    obtain ⟨b, hb, rfl⟩ := hπ.sur a
    rw [← Φ.cs _ b hb, hψ _ _ (((Φ.ga _).1 b).2 hb), ic, Ψ.cs _ b hb]
  have hx : ∀ w, ψ w (Φ.F (q w)).x = (Ψ.F w).x := fun w => by
    have h := (Φ.ga (q w)).2 0 O.zero_mem
    rw [map_zero, sub_zero] at h
    rw [← Φ.tx, hψ _ _ (((Φ.R _).valuation_le_one_iff _).1 h.le), ← Ψ.tx, map_div₀, map_sub, ic, ic, ix, hq]
  choose d m hs hd using fun w => exists_place_restriction_along_embedding (ψ w) (hc w) (hx w)
  obtain ⟨D, _, -, hD⟩ := exists_place_restriction_along_embedding (i : M.F →+* N.F) ic ix
  have hw : ∀ ε : Ψ.GaussFamilyDirection, Φ.dw ⟨q ε.1, d ε.1 ε.2⟩ = Ψ.dw ε := fun ε => by
    simp only [Fa.dw, hq, (hd ε.1 ε.2).1]
  have hch : ∀ (ε : Ψ.GaussFamilyDirection) f, f ∈ Φ.R (q ε.1) → Φ.ch ⟨q ε.1, d ε.1 ε.2⟩ f = Ψ.ch ε (i f) := fun ε f hf => by
    simp only [Fa.ch]
    rw [← ((hd ε.1 ε.2).2.2 _).2.1, hψ _ _ hf]; rfl
  refine ⟨fun ε => ⟨q ε.1, d ε.1 ε.2⟩, fun ε => m ε.1 ε.2, ?_, fun ε => ⟨?_, hR ε.1, (hd ε.1 ε.2).2.1, fun f hf => ?_, fun ε' h => ⟨?_, fun f hf => ?_⟩⟩⟩
  · rintro ⟨v, P⟩
    obtain ⟨w, rfl⟩ := h2 v
    obtain ⟨Q, rfl⟩ := hs w P
    exact ⟨⟨w, Q⟩, rfl⟩
  · simp only [Fa.en, hq, (hd ε.1 ε.2).1]
  · rw [← ((hd ε.1 ε.2).2.2 _).2.2, hψ _ _ hf]; rfl
  · rw [hw, hw, h.1]
  · rw [hw] at hf
    rw [hch ε f (hf.2 _ (hw ε)), hch ε' f (hf.2 _ ((hw ε').trans h.1.symm))]
    refine h.2 _ ⟨fun P hP => ((hD P).2.2 f).1.2 (hf.1 _ ((hD P).1 ▸ hP)), fun η hη => (hR η.1 f).2 (hf.2 ⟨q η.1, d η.1 η.2⟩ ((hw η).trans hη))⟩
end ProPGrothendieck.CurveFamilyReduction
