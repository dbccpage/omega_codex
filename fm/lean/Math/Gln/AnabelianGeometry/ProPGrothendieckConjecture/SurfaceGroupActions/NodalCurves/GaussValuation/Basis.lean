import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem algebraMap_polynomial_eq_aeval_x {k : Type} [Field k] (L : CoordinatisedFunctionField k) (p : Polynomial k) :
    algebraMap (RatFunc k) L.F (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval L.x p := by
  unfold CoordinatisedFunctionField.x
  rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem derivation_eq_mul_dx {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (L : CoordinatisedFunctionField k) (δ : Derivation k L.F L.F) (y : L.F) :
    δ y = δ L.x * dx k L.F y := by
  set ε : Derivation k L.F L.F := δ - δ L.x • dx k L.F with hε
  have hx : ε L.x = 0 := by simp [hε, dx_coordinate_eq_one]
  have hp : ∀ p : Polynomial k, ε (Polynomial.aeval L.x p) = 0 := fun p => by
    rw [Derivation.map_aeval, hx, smul_zero]
  have hg : ∀ g : RatFunc k, ε (algebraMap (RatFunc k) L.F g) = 0 := fun g => by
    rw [← g.num_div_denom, map_div₀, algebraMap_polynomial_eq_aeval_x, algebraMap_polynomial_eq_aeval_x, Derivation.leibniz_div, hp, hp]; simp
  have h1 : ExtendsRatFuncDeriv (dx k L.F + ε) := fun g => by
    rw [Derivation.add_apply, hg, add_zero]; exact extendsRatFuncDeriv_dx g
  have h2 := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := L.F)).unique h1 extendsRatFuncDeriv_dx
  have h3 : (dx k L.F + ε) y = dx k L.F y := by rw [h2]
  rw [Derivation.add_apply, add_eq_left] at h3
  simpa [hε, sub_eq_zero] using h3

theorem residue_derivation_eq_mul_dx {K k : Type} [Field K] [Field k] [CharZero k] [IsAlgClosed k] {O : ValuationSubring K} {π : K → k}
    (h : IsResidueMap₂ O π) {M : CoordinatisedFunctionField K} {L : CoordinatisedFunctionField k} {R : ValuationSubring M.F} {r : M.F → L.F} (hr : IsResidueMap₂ R r)
    (hc : ∀ a ∈ O, M.κ a ∈ R ∧ r (M.κ a) = L.κ (π a)) {t : M.F} (ht : t ∈ R) (hx : r t = L.x)
    (hv : ∀ f, f ≠ 0 → ∃ a, R.valuation (M.κ a * f) = 1)
    (E : Derivation K M.F M.F) (hE : ∀ f ∈ R, E f ∈ R) : ∀ f ∈ R, r (E f) = r (E t) * dx k L.F (r f) := by
  have hs : ∀ f ∈ R, r f = 0 → r (E f) = 0 := by
    intro f hf h0
    by_cases f0 : f = 0
    · rw [f0, map_zero, hr.zero]
    obtain ⟨a, ha⟩ := hv f f0
    have hm : M.κ a * f ∈ R := (R.valuation_le_one_iff _).1 ha.le
    obtain ⟨i1, -⟩ := hr.inv hm ((hr.ne_zero_iff hm).2 ha)
    have a0 : M.κ a ≠ 0 := fun e => by simp [e] at ha
    have e1 : E f = f * ((M.κ a * f)⁻¹ * E (M.κ a * f)) := by
      rw [Derivation.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      field_simp
    rw [e1, hr.mul _ hf _ (mul_mem i1 (hE _ hm)), h0, zero_mul]
  have hw : ∀ f ∈ R, ∀ g ∈ R, r f = r g → r (E f) = r (E g) := by
    intro f hf g hg e
    have := hs (f - g) (sub_mem hf hg) (by rw [hr.sub hf hg, e, sub_self])
    rwa [map_sub, hr.sub (hE _ hf) (hE _ hg), sub_eq_zero] at this
  choose s s1 s2 using hr.sur
  have key : ∀ f ∈ R, r (E (s (r f))) = r (E f) := fun f hf => hw _ (s1 _) _ hf (s2 _)
  have hmul : ∀ y z, r (E (s (y * z))) = y * r (E (s z)) + z * r (E (s y)) := fun y z => by
    have := key _ (mul_mem (s1 y) (s1 z))
    rw [hr.mul _ (s1 y) _ (s1 z), s2, s2] at this
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hr.add _ (mul_mem (s1 _) (hE _ (s1 _))) _ (mul_mem (s1 _) (hE _ (s1 _))),
      hr.mul _ (s1 _) _ (hE _ (s1 _)), hr.mul _ (s1 _) _ (hE _ (s1 _)), s2, s2]
  let δ : Derivation k L.F L.F := Derivation.mk'
    { toFun := fun y => r (E (s y))
      map_add' := fun y z => by
        have := key _ (add_mem (s1 y) (s1 z))
        rw [hr.add _ (s1 y) _ (s1 z), s2, s2] at this
        rw [this, map_add, hr.add _ (hE _ (s1 _)) _ (hE _ (s1 _))]
      map_smul' := fun c y => by
        obtain ⟨a, ha, rfl⟩ := h.sur c
        have := key _ (hc a ha).1
        rw [(hc a ha).2, E.map_algebraMap, hr.zero] at this
        rw [Algebra.smul_def, hmul, this, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
    (fun y z => by simpa using hmul y z)
  intro f hf
  have := derivation_eq_mul_dx L δ (r f)
  rw [← hx] at this
  rw [← key f hf, ← key t ht]
  exact this

section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {M : CoordinatisedFunctionField K} {I : Type} {c ρ : I → K}
  (Φ : Fa O π M c ρ)

theorem scaledCoord_mem_valuationSubring (v : Φ.V) : (M.x - M.κ (c (Φ.i v))) / M.κ (ρ (Φ.i v)) ∈ Φ.R v := by
  have := (Φ.ga v).2 0 O.zero_mem
  rw [map_zero, sub_zero] at this
  exact ((Φ.R v).valuation_le_one_iff _).1 this.le

theorem aeval_mem_and_residue_aeval (v : Φ.V) {t : M.F} (ht : t ∈ Φ.R v) (B : Polynomial K) (hB : ∀ i, B.coeff i ∈ O) :
    Polynomial.aeval t B ∈ Φ.R v ∧ ∀ B' : Polynomial k, (∀ i, B'.coeff i = π (B.coeff i)) →
      Φ.r v (Polynomial.aeval t B) = Polynomial.aeval (Φ.r v t) B' := by
  have hm : ∀ i, M.κ (B.coeff i) ∈ Φ.R v := fun i => ((Φ.ga v).1 _).2 (hB i)
  constructor
  · rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hm i) (pow_mem ht i)
  · intro B' h'
    rw [Polynomial.aeval_eq_sum_range' (n := B.natDegree + B'.natDegree + 1) (by omega),
      Polynomial.aeval_eq_sum_range' (p := B') (n := B.natDegree + B'.natDegree + 1) (by omega),
      (Φ.rs v).sum _ _ fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hm i) (pow_mem ht i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, (Φ.rs v).mul _ (hm i) _ (pow_mem ht i), (Φ.rs v).pow ht, Φ.cs v _ (hB i), h']

theorem derivation_algebraMap_mem_of_gaussReduction (v : Φ.V) (E : Derivation K M.F M.F) (hE : E ((M.x - M.κ (c (Φ.i v))) / M.κ (ρ (Φ.i v))) ∈ Φ.R v)
    {u : RatFunc K} {u' : RatFunc k} (hu : G0 O π (c (Φ.i v)) (ρ (Φ.i v)) u u') :
    algebraMap (RatFunc K) M.F u ∈ Φ.R v ∧ E (algebraMap (RatFunc K) M.F u) ∈ Φ.R v := by
  obtain ⟨A, B, A', B', h1, h2, h3, -⟩ := hu
  have ht := scaledCoord_mem_valuationSubring Φ v
  have hx := Φ.tx v
  have h4 := congrArg (algebraMap (RatFunc K) M.F) h3
  rw [map_mul, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, map_div₀, map_sub, algebraMap_ratFunc_C_eq_const₂, algebraMap_ratFunc_C_eq_const₂] at h4
  change _ * Polynomial.aeval ((M.x - _) / _) B = Polynomial.aeval ((M.x - _) / _) A at h4
  generalize (M.x - M.κ (c (Φ.i v))) / M.κ (ρ (Φ.i v)) = t at *
  have hd : ∀ P : Polynomial K, (∀ i, P.coeff i ∈ O) → E (Polynomial.aeval t P) ∈ Φ.R v := fun P hP => by
    rw [Derivation.map_aeval, smul_eq_mul]
    refine mul_mem (aeval_mem_and_residue_aeval Φ v ht _ fun i => ?_).1 hE
    rw [Polynomial.coeff_derivative]
    exact mul_mem (hP _) (add_mem (natCast_mem O i) (one_mem O))
  have a1 := (aeval_mem_and_residue_aeval Φ v ht A fun i => (h1 i).1).1
  obtain ⟨b1, b2⟩ := aeval_mem_and_residue_aeval Φ v ht B fun i => (h1 i).2.1
  have b3 : Φ.r v (Polynomial.aeval t B) ≠ 0 := by
    rw [b2 B' fun i => (h1 i).2.2.2, hx, ← algebraMap_polynomial_eq_aeval_x, map_ne_zero]
    exact RatFunc.algebraMap_ne_zero h2
  have b4 := ((Φ.rs v).inv b1 b3).1
  have b0 : Polynomial.aeval t B ≠ 0 := fun e => b3 (by rw [e, (Φ.rs v).zero])
  rw [← eq_div_iff b0] at h4
  rw [h4, Derivation.leibniz_div, div_eq_mul_inv]
  simp only [smul_eq_mul]
  exact ⟨mul_mem a1 b4, mul_mem (pow_mem b4 2)
    (sub_mem (mul_mem b1 (hd A fun i => (h1 i).1)) (mul_mem a1 (hd B fun i => (h1 i).2.1)))⟩

theorem derivation_mem_of_preserves_semilocal [Infinite k] (h : IsResidueMap₂ O π) (j : I) (E : Derivation K M.F M.F)
    (hE : ∀ f, (∀ w, Φ.i w = j → f ∈ Φ.R w) → ∀ w, Φ.i w = j → E f ∈ Φ.R w) (v : Φ.V) (hv : Φ.i v = j) :
    ∀ f ∈ Φ.R v, E f ∈ Φ.R v := by
  intro f hf
  have hfin : (⋃ w, (Φ.F w).κ ⁻¹' {Φ.r w f}).Finite :=
    Set.finite_iUnion fun w => (Set.finite_singleton _).preimage (Φ.F w).κ.injective.injOn
  obtain ⟨y, hy⟩ := hfin.exists_notMem
  obtain ⟨e, he, rfl⟩ := h.sur y
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, not_exists] at hy
  have hm : ∀ w, M.κ e ∈ Φ.R w := fun w => ((Φ.ga w).1 _).2 he
  have hs : ∀ w, (f - M.κ e)⁻¹ ∈ Φ.R w := fun w => by
    by_cases hw : f ∈ Φ.R w
    · refine ((Φ.rs w).inv (sub_mem hw (hm w)) ?_).1
      rw [(Φ.rs w).sub hw (hm w), Φ.cs w e he, sub_ne_zero]
      exact fun q => hy w q.symm
    · exact ((Φ.R w).mem_or_inv_mem _).resolve_left fun q => hw (by simpa using add_mem q (hm w))
  have e1 : E f = E ((f - M.κ e)⁻¹)⁻¹ := by rw [inv_inv, map_sub, E.map_algebraMap, sub_zero]
  rw [e1, Derivation.leibniz_inv, inv_inv, smul_eq_mul]
  exact mul_mem (neg_mem (pow_mem (sub_mem hf (hm v)) 2)) (hE _ (fun w _ => hs w) v hv)
end

theorem basis_mem_gaussExtension {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) {M : CoordinatisedFunctionField K} {I : Type} {c ρ : I → K}
    (Φ : Fa O π M c ρ) (j : I) (b : Module.Basis (Fin M.deg) (RatFunc K) M.F)
    (hb : ∀ f, (∀ l, ∃ u', G0 O π (c j) (ρ j) (b.repr f l) u') → ∀ v, Φ.i v = j → f ∈ Φ.R v) (l : Fin M.deg) :
    ∀ v, Φ.i v = j → b l ∈ Φ.R v := by
  have h1 : ∀ i, (1 : Polynomial K).coeff i ∈ O ∧ (1 : Polynomial k).coeff i = π ((1 : Polynomial K).coeff i) := fun i => by
    rw [Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs
    · exact ⟨O.one_mem, h.one.symm⟩
    · exact ⟨O.zero_mem, h.zero.symm⟩
  refine hb _ fun m => ?_
  rw [b.repr_self_apply]
  split_ifs
  · exact ⟨1, 1, 1, 1, 1, fun i => ⟨(h1 i).1, (h1 i).1, (h1 i).2, (h1 i).2⟩, one_ne_zero, by simp, by simp⟩
  · exact ⟨0, 0, 1, 0, 1, fun i => ⟨O.zero_mem, (h1 i).1, h.zero.symm, (h1 i).2⟩, one_ne_zero, by simp, by simp⟩

theorem ga3_of_ga1_ga2 : GaussValueGroupApproximation → GaussValuationsDefectless → GaussFamilySecondStatement := by
  intro g1 g2 K _ _ _ k _ _ _ O π h M I c ρ Φ hρ v
  obtain ⟨-, hv, -⟩ := g1 K k O π h M I c ρ Φ hρ
  obtain ⟨-, -, ⟨b, hb⟩, -⟩ := g2 K k O π h M I c ρ Φ hρ (Φ.i v)
  set j := Φ.i v with hj
  have hκ : M.κ (ρ j) ≠ 0 := (map_ne_zero _).2 (hρ j)
  have hcs : ∀ w, ∀ a ∈ O, M.κ a ∈ Φ.R w := fun w a ha => ((Φ.ga w).1 _).2 ha
  have main : ∀ a ∈ O, (∀ l w, Φ.i w = j → M.κ a * (M.κ (ρ j) * dx K M.F (b l)) ∈ Φ.R w) → ∀ w, Φ.i w = j → ∀ f ∈ Φ.R w,
      M.κ a * (M.κ (ρ j) * dx K M.F f) ∈ Φ.R w ∧
        Φ.r w (M.κ a * (M.κ (ρ j) * dx K M.F f)) = Φ.r w (M.κ a) * dx k _ (Φ.r w f) := by
    intro a ha hl w hw
    set E : Derivation K M.F M.F := M.κ a • M.κ (ρ j) • dx K M.F with hEd
    have hE : ∀ f, E f = M.κ a * (M.κ (ρ j) * dx K M.F f) := fun f => rfl
    have hEt : E ((M.x - M.κ (c j)) / M.κ (ρ j)) = M.κ a := by
      rw [hE, Derivation.leibniz_div, map_sub, dx_coordinate_eq_one, dx_const_eq_zero, dx_const_eq_zero]
      simp only [smul_eq_mul]
      field_simp
      ring
    have hN : ∀ f, (∀ w, Φ.i w = j → f ∈ Φ.R w) → ∀ w, Φ.i w = j → E f ∈ Φ.R w := by
      intro f hf w hw
      have h1 := (hb f).1.1 hf
      rw [← b.sum_repr f, map_sum]
      refine sum_mem fun l _ => ?_
      obtain ⟨u', hu⟩ := h1 l
      rw [← hw] at hu
      obtain ⟨q1, q2⟩ := derivation_algebraMap_mem_of_gaussReduction Φ w E (by rw [hw, hEt]; exact hcs w a ha) hu
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem q1 (hl l w hw)) (mul_mem (basis_mem_gaussExtension h Φ j b (fun f => (hb f).1.2) l w hw) q2)
    have hR := derivation_mem_of_preserves_semilocal Φ h j E hN w hw
    intro f hf
    refine ⟨hR f hf, ?_⟩
    have := residue_derivation_eq_mul_dx h (Φ.rs w) (fun a ha => ⟨hcs w a ha, Φ.cs w a ha⟩) (scaledCoord_mem_valuationSubring Φ w) (Φ.tx w) (hv w) E hR f hf
    rwa [hw, hEt] at this
  have good : ∀ l w, Φ.i w = j → M.κ (ρ j) * dx K M.F (b l) ∈ Φ.R w := by
    by_contra bad
    have hne : ∀ p : {p : Fin M.deg × Φ.V // Φ.i p.2 = j ∧ M.κ (ρ j) * dx K M.F (b p.1) ∉ Φ.R p.2},
        M.κ (ρ j) * dx K M.F (b p.1.1) ≠ 0 := fun p e => p.2.2 (e ▸ zero_mem _)
    choose a ha using fun p => hv _ _ (hne p)
    have : Nonempty {p : Fin M.deg × Φ.V // Φ.i p.2 = j ∧ M.κ (ρ j) * dx K M.F (b p.1) ∉ Φ.R p.2} := by
      push Not at bad
      obtain ⟨l, w, h1, h2⟩ := bad
      exact ⟨⟨(l, w), h1, h2⟩⟩
    obtain ⟨p, hp⟩ := Finite.exists_min fun p => O.valuation (a p)
    have hm : ∀ p, M.κ (a p) * (M.κ (ρ j) * dx K M.F (b p.1.1)) ∈ Φ.R p.1.2 := fun p =>
      (ValuationSubring.valuation_le_one_iff _ _).1 (ha p).le
    have a0 : ∀ p, a p ≠ 0 := fun p e => by simpa [e] using ha p
    have hni : (M.κ (a p))⁻¹ ∉ Φ.R p.1.2 := fun q => p.2.2 (by
      have := mul_mem q (hm p)
      rwa [inv_mul_cancel_left₀ ((map_ne_zero _).2 (a0 p))] at this)
    have haR : M.κ (a p) ∈ Φ.R p.1.2 := ((Φ.R _).mem_or_inv_mem _).resolve_right hni
    have haO : a p ∈ O := ((Φ.ga _).1 _).1 haR
    have hr0 : Φ.r p.1.2 (M.κ (a p)) = 0 := by
      by_contra q; exact hni ((Φ.rs _).inv haR q).1
    have hall : ∀ l w, Φ.i w = j → M.κ (a p) * (M.κ (ρ j) * dx K M.F (b l)) ∈ Φ.R w := by
      intro l w hw
      by_cases q : M.κ (ρ j) * dx K M.F (b l) ∈ Φ.R w
      · exact mul_mem (hcs w _ haO) q
      · obtain ⟨z, hz⟩ := (O.valuation_le_iff _ _).1 (hp ⟨(l, w), hw, q⟩)
        rw [← hz, map_mul, mul_assoc]
        exact mul_mem (hcs w _ z.2) (hm ⟨(l, w), hw, q⟩)
    have := (main _ haO hall _ p.2.1 _ (basis_mem_gaussExtension h Φ j b (fun f => (hb f).1.2) p.1.1 _ p.2.1)).2
    rw [hr0, zero_mul] at this
    exact ((Φ.rs _).ne_zero_iff (hm p)).2 (ha p) this
  intro f hf
  have := main 1 O.one_mem (by simpa using good) v rfl f hf
  rwa [map_one, one_mul, (Φ.rs v).one, one_mul] at this
end ProPGrothendieck.NodalCurveReduction
