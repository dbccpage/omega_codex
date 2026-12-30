import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
set_option autoImplicit false
open NumberField Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.ParameterFamilyRepresentations
open ArtinGalois.Par (HasRealParameter₂ HasComplexParameter₂ RealParameter₄ ComplexParameter₅)
open ArchimedeanWeilGroup (Cls trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis complexQuasiCharacter)

theorem sum_single {ι α : Type} (s : Finset ι) (f : ι → α) : ∑ i ∈ s, ({f i} : Multiset α) = s.val.map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, ih, Finset.insert_val_of_notMem h]; simp

theorem bind_sum {ι α β : Type} (s : Finset ι) (f : ι → Multiset α) (g : α → Multiset β) :
    (∑ i ∈ s, f i).bind g = ∑ i ∈ s, (f i).bind g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.add_bind, ih]

theorem map_sum' {ι α : Type} (s : Finset ι) (f : ι → Multiset α) (g : α → ℂ) :
    ((∑ i ∈ s, f i).map g).sum = ∑ i ∈ s, ((f i).map g).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.map_add, Multiset.sum_add, ih]

def itm (l : ℤ) (u : ℂ) (e : ℕ) : RealParameter₄ :=
  if h : 0 < l.toNat then {(.inr (⟨l.toNat, h⟩, u.im), u.re)}
  else if l = 0 then {(.inl (decide (Odd e), u.im), u.re)} else 0

theorem resRC_itm (l : ℤ) (u : ℂ) (e : ℕ) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (itm l u e) =
    (if 0 ≤ l then {(l, u)} else 0) + (if 0 < l then {(-l, u)} else 0) := by
  unfold itm
  split_ifs <;> first | omega | skip
  · simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Int.toNat_of_nonneg (by omega : 0 ≤ l), Complex.re_add_im]
  · subst l; simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Complex.re_add_im]
  · simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]

theorem neg_pow_odd (e : ℕ) : ((-1 : ℂ)) ^ (decide (Odd e)).toNat = (-1) ^ e := by
  by_cases h : Odd e
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_odd_iff_even.1 h).neg_one_pow]

theorem sum_map_gJ_itm (l : ℤ) (u : ℂ) (e : ℕ) (z : ℂˣ) : ((itm l u e).map (ArchimedeanWeilGroup.ParameterTraces₂.traceOnJCoset ‖(z : ℂ)‖)).sum =
    if l = 0 then (-1 : ℂ) ^ e * complexQuasiCharacter l u z else 0 := by
  unfold itm
  split_ifs <;> first | omega | skip
  · simp [ArchimedeanWeilGroup.ParameterTraces₂.traceOnJCoset]
  · subst l; simp [ArchimedeanWeilGroup.ParameterTraces₂.gJ_inl_eq, neg_pow_odd, Complex.re_add_im, ArchimedeanLanglandsParameter.complexQuasiCharacter]
  · simp

variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (W τ) (Fin n → ℂ)}

theorem real_parameter_unique_of_class (hτ : ComplexEmbedding.IsReal τ) {P Q : RealParameter₄} (h : Cls a (trR P)) (h' : Cls a (trR Q)) : P = Q :=
  ArchimedeanWeilGroup.w5.2.2.2.1 P Q fun x hx => by
    have m : x ∈ W τ := hx.elim (mem_weilGroup_of_inC τ) (mem_weilGroup_of_inJ τ hτ)
    exact (h.2 ⟨x, m⟩).symm.trans (h'.2 ⟨x, m⟩)

theorem complex_parameter_unique_of_class {P Q : ComplexParameter₅} (h : Cls a (trC P)) (h' : Cls a (trC Q)) : P = Q :=
  ArchimedeanWeilGroup.w5.2.2.1 P Q fun x hx => (h.2 ⟨x, mem_weilGroup_of_inC τ hx⟩).symm.trans (h'.2 ⟨x, mem_weilGroup_of_inC τ hx⟩)

theorem class_of_isComplexParameter (hτ : ¬ ComplexEmbedding.IsReal τ) {P : ComplexParameter₅} (h : HasComplexParameter₂ a P) : Cls a (trC P) := by
  obtain ⟨b, l, u, hw, rfl⟩ := h
  rw [sum_single]
  exact ArchimedeanWeilGroup.StandardParameterSorting.cls_diag hτ a b (fun i => (l i, u i)) hw.1

theorem isComplexParameter_of_class {P : ComplexParameter₅} (h : Cls a (trC P)) : HasComplexParameter₂ a P := by
  obtain ⟨b, l, u, hw⟩ := ArchimedeanWeilGroup.ArchParameterExistence.wt_ex h.1
  refine ⟨b, l, u, hw, ?_⟩
  rw [sum_single]
  exact (ArchimedeanWeilGroup.wAll.w3e.2.2.2 F τ (Fin n → ℂ) a n b l u hw).2 P h

theorem class_of_isRealParameter {P : RealParameter₄} (h : HasRealParameter₂ a P) : Cls a (trR P) := by
  obtain ⟨b, l, u, e, j, hjv, hw, he, hP⟩ := h
  replace hP : P = ∑ i, itm (l i) (u i) (e i) := hP
  have hj : j.1 = quatJUnit := Units.ext hjv
  let w : Fin n → ℤ × ℂ := fun i => (l i, u i)
  have hb : ∀ i, IsWeilWeightVector a (w i) (b i) := fun i z => hw.1 _ _ i rfl
  have tC : ∀ (x : W τ), InC x.1 → LinearMap.trace ℂ _ (a x) = trC (Finset.univ.val.map w) x.1 :=
    ArchimedeanWeilGroup.StandardParameterSorting.trace_wt a b w hw.1
  let M : ArchimedeanWeilGroup.ComplexParameter₄ := Finset.univ.val.map w
  have hM : M = ArchimedeanWeilGroup.cjC M := ArchimedeanWeilGroup.w5.2.2.1 _ _ fun x hx => by
    obtain ⟨z, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
    have q : trC (ArchimedeanWeilGroup.cjC M) (complexUnitToQuat z) = trC M (complexUnitToQuat (star z)) := by
      simp only [M, ArchimedeanWeilGroup.cjC, Multiset.map_map, ArchimedeanWeilGroup.StandardParameterSorting.complexTrace_map_univ, ArchimedeanWeilGroup.StandardParameterSorting.cz_unitC_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (complexChar_units_star _ _ _).symm
    have c1 := tC (toW τ z) (inC_complexUnitToQuat z)
    have c2 := tC (toW τ (star z)) (inC_complexUnitToQuat _)
    rw [q]
    refine (c1.symm.trans ?_).trans c2
    have : toW τ z = j * (toW τ (star z) * j⁻¹) := by
      rw [← mul_assoc, j_mul_toWeilGroup hj, star_star, mul_inv_cancel_right]
    rw [this, map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_right]
  have res : AutomorphicRepresentationsGL.restrictRealParameterToComplex P = M := by
    have r : AutomorphicRepresentationsGL.restrictRealParameterToComplex P = ∑ i, AutomorphicRepresentationsGL.restrictRealParameterToComplex (itm (l i) (u i) (e i)) := by rw [hP]; exact bind_sum _ _ _
    simp only [resRC_itm, Finset.sum_add_distrib, ← Finset.sum_filter, sum_single] at r
    rw [r, Finset.filter_val, Finset.filter_val]
    have h1 : (Finset.univ.val.filter fun i => 0 ≤ l i).map w = M.filter fun p => 0 ≤ p.1 := by
      rw [Multiset.filter_map]; rfl
    have h2 : (Finset.univ.val.filter fun i => 0 < l i).map (fun i => (-l i, u i)) = M.filter fun p => ¬ 0 ≤ p.1 := by
      conv_rhs => rw [hM, ArchimedeanWeilGroup.cjC, Multiset.filter_map, Multiset.filter_map, Multiset.map_map]
      refine congrArg₂ _ rfl (Multiset.filter_congr fun i _ => ?_)
      simp [w]
    rw [h2, show (fun i => (l i, u i)) = w from rfl, h1, Multiset.filter_add_not]
  refine ⟨⟨Fin n, inferInstance, b, l, u, hw.1⟩, fun x => ?_⟩
  rcases W_cases τ x with hx | hx
  · rw [trR, if_pos (show InC x.1 from hx), res]
    exact tC x hx
  · obtain ⟨z, ex⟩ := exists_eq_mul_quatJUnit_of_inJ (show InJ x.1 from hx)
    obtain rfl : x = toW τ z * j := Subtype.ext (by rw [ex, ← hj]; rfl)
    have nn : ¬ InC (toW τ z * j).1 := fun t => not_both t hx
    have nrm : ‖(toW τ z * j).1.val‖ = ‖(z : ℂ)‖ := by
      rw [ex, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
    rw [ArchimedeanWeilGroup.ParameterTraces₂.realTrace_of_not_inC nn, nrm, hP, map_sum', trace_eq b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_map_gJ_itm, map_mul, Module.End.mul_apply, repr_w hb]
    split_ifs with q
    · rw [he i q]; simp [w, mul_comm]
    · rw [coord_zero hb ((hb i).flip hj) fun t => q ?_, mul_zero]
      have := congrArg Prod.fst t
      simp only [w] at this
      omega

theorem isRealParameter_of_class (hτ : ComplexEmbedding.IsReal τ) {P : RealParameter₄} (h : Cls a (trR P)) : HasRealParameter₂ a P := by
  let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
  obtain ⟨ι, _, b, w, s, hb⟩ := normal (j := j) rfl h.1
  have c : Fintype.card ι = n := by simpa using (Module.finrank_eq_card_basis b).symm
  let g : Fin n ≃ ι := (Fintype.equivFinOfCardEq c).symm
  let f : Fin n → ℝ := fun i => -(w (g i)).2.re
  let p : Fin n ≃ ι := (Tuple.sort f).trans g
  let b' : Module.Basis (Fin n) ℂ (Fin n → ℂ) := b.reindex p.symm
  have bb : ∀ i, b' i = b (p i) := fun i => by simp [b']
  let e : Fin n → ℕ := fun i => if s (p i) = 1 then 0 else 1
  have R : HasRealParameter₂ a (∑ i, itm (w (p i)).1 (w (p i)).2 (e i)) := by
    refine ⟨b', fun i => (w (p i)).1, fun i => (w (p i)).2, e, j, rfl, ⟨fun x z i hx => ?_, ?_⟩, fun i hi => ?_, rfl⟩
    · have hC : InC x.1 := (inC_iff_exists_eq_coe _).2 ⟨z, hx⟩
      obtain ⟨y, q, -⟩ := exists_eq_complexUnitToQuat_of_inC hC
      obtain rfl : x = toW τ y := Subtype.ext q
      have : (y : ℂ) = z := (ArchimedeanWeilGroup.StandardParameterSorting.cz_unitC_eq y).symm.trans (ArchimedeanWeilGroup.StandardParameterSorting.cz_eq_of_val_eq_coe hx)
      rw [bb, (hb (p i)).1 y, this]
    · intro i k hik
      have := Tuple.monotone_sort f hik
      simp only [Function.comp, f] at this
      simp only [p, Equiv.trans_apply]
      linarith
    · rw [bb, (hb (p i)).2.2 hi]
      rcases (hb (p i)).2.1 with ⟨-, r | r⟩ | ⟨q, -⟩
      · simp [e, r]
      · have : (-1 : ℂ) ≠ 1 := by norm_num
        simp [e, r, this]
      · exact absurd hi q
  rwa [real_parameter_unique_of_class hτ h (class_of_isRealParameter R)]

end ArtinGaloisProofs.ParameterFamilyRepresentations
end
