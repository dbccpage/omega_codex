import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.ParameterInductionRestriction
open ArtinGalois.Par
open ArchimedeanLanglandsParameter (W)
open ArchimedeanWeilGroup (InC InJ Cls trR trC cjC)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis

theorem w5 : ArchimedeanWeilGroup.W5 := ArchimedeanWeilGroup.w5

theorem cjC_involutive (P : Multiset (ℤ × ℂ)) : cjC (cjC P) = P := by simp [cjC, Multiset.map_map]

variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (W τ) (Fin n → ℂ)}
  {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ}

theorem lowerDiagonalUnits_wt (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (i : Fin n) : IsWeilWeightVector a (l i, u i) (b i) := fun z => h.1 _ _ i rfl

theorem sum_single {ι α : Type} (S : Finset ι) (f : ι → α) : ∑ i ∈ S, ({f i} : Multiset α) = S.val.map f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, ih, Finset.insert_val, Multiset.ndinsert_of_notMem hi, Multiset.map_cons, Multiset.singleton_add]

theorem exists_eq_toW_of_inC {x : W τ} (h : InC x.1) : ∃ z : ℂˣ, x = toW τ z ∧ (z : ℂ) = ⟨x.1.val.re, x.1.val.imI⟩ := by
  obtain ⟨z, e, e'⟩ := exists_eq_complexUnitToQuat_of_inC h
  exact ⟨z, Subtype.ext e, e'⟩

theorem trace_eq_traceComplex_of_weights (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (x : W τ) (hx : InC x.1) :
    LinearMap.trace ℂ _ (a x) = trC (Finset.univ.val.map fun i => (l i, u i)) x.1 := by
  obtain ⟨z, rfl, e⟩ := exists_eq_toW_of_inC hx
  rw [trace_C (lowerDiagonalUnits_wt h), ArchimedeanWeilGroup.trC, ← e, Multiset.map_map, Finset.sum_eq_multiset_sum]
  simp

theorem diag_wt (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) : ArchimedeanWeilGroup.Diag a :=
  ⟨Fin n, inferInstance, b, l, u, fun x z i e => h.1 x z i e⟩

theorem class_traceComplex_of_isC {P : Multiset (ℤ × ℂ)} (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) (hP : HasComplexParameter₂ a P) : Cls a (trC P) := by
  obtain ⟨b, l, u, h, rfl⟩ := hP
  refine ⟨diag_wt h, fun x => ?_⟩
  rw [trace_eq_traceComplex_of_weights h x (inC_of_not_isRealEmbedding hτ x)]
  congr 1
  exact (sum_single _ _).symm

theorem weights_conj_stable_real_place (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (j : W τ) (hj : j.1 = quatJUnit) :
    cjC (Finset.univ.val.map fun i => (l i, u i)) = Finset.univ.val.map fun i => (l i, u i) := by
  refine w5.2.2.1 _ _ fun x hx => ?_
  obtain ⟨w, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
  rw [← ArchimedeanWeilGroup.CoinducedWeilCharacter.complexTrace_star_eq_conj]
  have e : j * toW τ w * j⁻¹ = toW τ (star w) := by rw [j_mul_toWeilGroup hj, mul_inv_cancel_right]
  have t : LinearMap.trace ℂ _ (a (toW τ (star w))) = LinearMap.trace ℂ _ (a (toW τ w)) := by
    rw [← e, map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  rw [trace_eq_traceComplex_of_weights h _ (inC_complexUnitToQuat _), trace_eq_traceComplex_of_weights h _ (inC_complexUnitToQuat _)] at t
  exact t

def wt1 (c : ℤ × ℂ) (e : ℕ) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  if h : 0 < c.1.toNat then {(.inr (⟨c.1.toNat, h⟩, c.2.im), c.2.re)}
    else if c.1 = 0 then {(.inl (decide (Odd e), c.2.im), c.2.re)} else 0

theorem resRC_add (P Q : Multiset (SymmetricPowerDeduction.RI × ℝ)) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (P + Q) = AutomorphicRepresentationsGL.restrictRealParameterToComplex P + AutomorphicRepresentationsGL.restrictRealParameterToComplex Q := by
  simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.add_bind]

theorem resRC_sum {ι : Type} (S : Finset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (∑ i ∈ S, f i) = ∑ i ∈ S, AutomorphicRepresentationsGL.restrictRealParameterToComplex (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, resRC_add, ih]

theorem resRC_weight_one_block (c : ℤ × ℂ) (e : ℕ) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (wt1 c e) = (if 0 < c.1 then {c} else 0) + (if 0 < c.1 then {(-c.1, c.2)} else 0) + (if c.1 = 0 then {c} else 0) := by
  rcases lt_trichotomy c.1 0 with q | q | q
  · have : ¬ 0 < c.1.toNat := by omega
    simp [wt1, this, q.ne, q.not_gt, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  · have : ¬ 0 < c.1.toNat := by omega
    simp [wt1, this, q, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Complex.re_add_im]
    exact Prod.ext q.symm rfl
  · have h0 : 0 < c.1.toNat := by omega
    have hk : ((c.1.toNat : ℕ) : ℤ) = c.1 := by omega
    simp [wt1, h0, q, q.ne', AutomorphicRepresentationsGL.restrictRealParameterToComplex, Complex.re_add_im, hk]

theorem resRC_sum_wt1_eq_weights (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (j : W τ) (hj : j.1 = quatJUnit) (e : Fin n → ℕ) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (∑ i, wt1 (l i, u i) (e i)) = Finset.univ.val.map fun i => (l i, u i) := by
  rw [resRC_sum]
  simp only [resRC_weight_one_block, Finset.sum_add_distrib]
  set M := Finset.univ.val.map fun i => (l i, u i) with hM
  have s (p : ℤ × ℂ → Prop) [DecidablePred p] (g : ℤ × ℂ → ℤ × ℂ) :
      ∑ i, (if p (l i, u i) then ({g (l i, u i)} : Multiset (ℤ × ℂ)) else 0) = (M.filter p).map g := by
    rw [hM, Multiset.filter_map, Multiset.map_map, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      sum_single, Finset.filter_val]
    rfl
  refine (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (s (fun c => 0 < c.1) id) (s (fun c => 0 < c.1) fun c => (-c.1, c.2)))
    (s (fun c => c.1 = 0) id)).trans ?_
  rw [Multiset.map_id, Multiset.map_id]
  have neg : (M.filter fun c => 0 < c.1).map (fun c => (-c.1, c.2)) = M.filter fun c => c.1 < 0 := by
    conv_rhs => rw [show M = cjC M from (weights_conj_stable_real_place h j hj).symm, cjC, Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun c _ => by simp
  rw [neg]
  refine Multiset.ext.2 fun c => ?_
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy c.1 0 with q | q | q <;> first | simp [q, q.ne, q.ne', q.not_gt] | simp [q]

theorem class_traceReal_of_isR {P : Multiset (SymmetricPowerDeduction.RI × ℝ)} (hP : HasRealParameter₂ a P) : Cls a (trR P) := by
  obtain ⟨b, l, u, e, j, hj0, h, he, rfl⟩ := hP
  have hj : j.1 = quatJUnit := Units.ext hj0
  refine ⟨diag_wt h, fun x => ?_⟩
  change _ = trR (∑ i, wt1 (l i, u i) (e i)) _
  by_cases hx : InC x.1
  · rw [trace_eq_traceComplex_of_weights h x hx, ArchimedeanWeilGroup.trR, if_pos hx, resRC_sum_wt1_eq_weights h j hj e]
  · obtain ⟨z, hz⟩ := exists_eq_mul_quatJUnit_of_inJ ((cases τ x).resolve_left hx)
    have hxj : x = toW τ z * j := Subtype.ext (by rw [hz, ← hj]; rfl)
    have hw := lowerDiagonalUnits_wt h
    have lin : ∀ (S : Finset (Fin n)), trR (∑ i ∈ S, wt1 (l i, u i) (e i)) x.1 = ∑ i ∈ S, trR (wt1 (l i, u i) (e i)) x.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [w5.2.2.2.2.2.2.1]
      | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, w5.2.2.2.2.1, Pi.add_apply, ih]
    rw [lin, trace_eq b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxj, map_mul, Module.End.mul_apply, repr_w hw, ← hxj, ArchimedeanWeilGroup.trR, if_neg hx]
    rcases lt_trichotomy (l i) 0 with q | q | q
    · have : ¬ 0 < (l i).toNat := by omega
      rw [coord_zero hw ((hw i).flip hj) (by intro p; have := congr_arg Prod.fst p; simp at this; omega)]
      simp [wt1, this, q.ne]
    · have : ¬ 0 < (l i).toNat := by omega
      have hn : ‖x.1.val‖ = ‖(z : ℂ)‖ := by rw [hz, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
      rw [he i q, map_smul]
      simp only [wt1, this, q, dite_false, if_true]
      rcases Nat.even_or_odd (e i) with p | p
      · simp [p.neg_one_pow, Nat.not_odd_iff_even.2 p, ArchimedeanLanglandsParameter.complexQuasiCharacter, hn, Complex.re_add_im]
      · simp [p.neg_one_pow, p, ArchimedeanLanglandsParameter.complexQuasiCharacter, hn, Complex.re_add_im]
    · have h0 : 0 < (l i).toNat := by omega
      rw [coord_zero hw ((hw i).flip hj) (by intro p; have := congr_arg Prod.fst p; simp at this; omega)]
      simp [wt1, h0]

theorem eq_of_class_traceReal {hτ : ArchimedeanWeilGroup.IsRealEmbedding τ} {V : Type} [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ (W τ) V}
    {P Q : Multiset (SymmetricPowerDeduction.RI × ℝ)} (hP : Cls ρ (trR P)) (hQ : Cls ρ (trR Q)) : P = Q :=
  w5.2.2.2.1 _ _ fun x hx => by
    have m : x ∈ W τ := hx.elim (mem_weilGroup_of_inC τ) (mem_weilGroup_of_inJ τ hτ)
    exact (hP.2 ⟨x, m⟩).symm.trans (hQ.2 ⟨x, m⟩)

theorem eq_of_class_traceComplex {V : Type} [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ (W τ) V}
    {P Q : Multiset (ℤ × ℂ)} (hP : Cls ρ (trC P)) (hQ : Cls ρ (trC Q)) : P = Q :=
  w5.2.2.1 _ _ fun x hx => (hP.2 ⟨x, mem_weilGroup_of_inC τ hx⟩).symm.trans (hQ.2 ⟨x, mem_weilGroup_of_inC τ hx⟩)

end ArtinGaloisProofs.ParameterInductionRestriction
