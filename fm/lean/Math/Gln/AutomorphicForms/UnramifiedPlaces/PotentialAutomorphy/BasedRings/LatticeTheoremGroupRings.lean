import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open MeasureTheory
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.BasedRingLatticeTheorem
variable {T : Type} [AddCommGroup T] {n : ℕ}

def cst (T : Type) [AddCommGroup T] : AddMonoidAlgebra ℤ T →+* AddMonoidAlgebra ℂ T := AddMonoidAlgebra.mapRingHom T (Int.castRingHom ℂ)
theorem cst_co (f : AddMonoidAlgebra ℤ T) (t) : (cst T f).coeff t = f.coeff t := AddMonoidAlgebra.coeff_mapRingHom _ _ _
theorem cst_s (t : T) (r : ℤ) : cst T (.single t r) = .single t r := AddMonoidAlgebra.mapRingHom_single _ _ _
theorem cst_inj : Function.Injective (cst T) := fun f g h => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun t => by
  have := congrArg (·.coeff t) h
  simp only [cst_co] at this
  exact_mod_cast this)
def sm (s : Multiset T) : AddMonoidAlgebra ℤ T := (s.map fun t => AddMonoidAlgebra.single t (1 : ℤ)).sum
theorem multisetSum_zero₂ : sm (0 : Multiset T) = 0 := rfl
theorem multisetSum_cons (t : T) (s) : sm (t ::ₘ s) = .single t 1 + sm s := by simp [sm]
theorem coeff_multisetSum_eq_count (s : Multiset T) (t) : (sm s).coeff t = s.count t := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSum_zero₂]
  | cons a s h => simp [multisetSum_cons, h, Multiset.count_cons, Finsupp.single_apply, add_comm, eq_comm]
theorem multisetSum_injective : Function.Injective (sm (T := T)) := fun s s' h => Multiset.ext.2 fun t => by
  have := congrArg (·.coeff t) h
  simp only [coeff_multisetSum_eq_count] at this
  exact_mod_cast this
theorem exists_multisetSum_eq_of_coeff_nonneg {f : AddMonoidAlgebra ℤ T} (h : ∀ t, 0 ≤ f.coeff t) : ∃ s, sm s = f :=
  ⟨(f.coeff.mapRange Int.toNat rfl).toMultiset, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun t => by
    rw [coeff_multisetSum_eq_count, Finsupp.count_toMultiset, Finsupp.mapRange_apply, Int.toNat_of_nonneg (h t)])⟩
theorem intCast_multisetSum_eq_sum_single (s : Multiset T) : cst T (sm s) = (s.map fun t => AddMonoidAlgebra.single t (1 : ℂ)).sum := by
  simp only [sm, map_multiset_sum, Multiset.map_map, Function.comp_def, cst_s, Int.cast_one]
theorem multisetSum_univ_map (α : Fin n → T) : sm (Finset.univ.val.map α) = ∑ i, .single (α i) 1 := by
  rw [sm, Multiset.map_map]; rfl
theorem list_ex {X : Type} {s : Multiset X} (h : s.card = n) : ∃ α : Fin n → X, s = Finset.univ.val.map α := by
  obtain ⟨l⟩ := s
  subst h
  exact ⟨l.get, (congrArg Multiset.ofList (List.ofFn_get l).symm).trans (Fin.univ_val_map l.get).symm⟩

theorem addMonoidHom_ext_basis (D : Based n) {M : Type} [AddCommGroup M] (f g : D.A →+ M) (h : ∀ o, f (D.b o) = g (D.b o)) (r) : f r = g r :=
  LinearMap.congr_fun (D.b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) h) r
theorem int_ex {D : Based n} (Q : D.Map T) : ∃ φ : D.A →+* AddMonoidAlgebra ℤ T, (∀ r, cst T (φ r) = Q.φ r) ∧ ∀ o, φ (D.b o) = sm (Q.wt o) := by
  let l := (D.b.constr ℤ fun o => sm (Q.wt o)).toAddMonoidHom
  have b : ∀ o, l (D.b o) = sm (Q.wt o) := fun o => D.b.constr_basis ℤ _ o
  have h : ∀ r, cst T (l r) = Q.φ r := addMonoidHom_ext_basis D ((cst T).toAddMonoidHom.comp l) Q.φ.toAddMonoidHom fun o => by
    show cst T (l _) = Q.φ _
    rw [b, intCast_multisetSum_eq_sum_single, Q.φ_b]
  exact ⟨{ toFun := l, map_zero' := l.map_zero, map_add' := l.map_add, map_one' := cst_inj (by rw [h, map_one, map_one]),
           map_mul' := fun x y => cst_inj (by rw [map_mul (cst T), h, h, h, map_mul]) }, h, b⟩
def iφ {D : Based n} (Q : D.Map T) : D.A →+* AddMonoidAlgebra ℤ T := (int_ex Q).choose
theorem cst_iφ {D : Based n} (Q : D.Map T) (r) : cst T (iφ Q r) = Q.φ r := (int_ex Q).choose_spec.1 r
theorem iφ_b {D : Based n} (Q : D.Map T) (o) : iφ Q (D.b o) = sm (Q.wt o) := (int_ex Q).choose_spec.2 o

theorem ev_zero (χ : T → ℂ) : ev χ 0 = 0 := by simp [ev]
theorem ev_add (χ : T → ℂ) (f g) : ev χ (f + g) = ev χ f + ev χ g := by
  simp only [ev, AddMonoidAlgebra.coeff_add]; exact Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _
theorem ev_s (χ : T → ℂ) (t c) : ev χ (.single t c) = c * χ t := by simp [ev]

theorem continuous_circlePoint : Continuous circlePoint₂ := continuous_subtype_val.comp AddCircle.continuous_toCircle
theorem int_circle (k : ℤ) : ∫ x, circlePoint₂ x ^ k = if k = 0 then 1 else 0 := by
  have := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff, AddCircle.integral_haarAddCircle] at this
  simp only [neg_zero, fourier_zero, one_smul, inv_one, fourier_apply, AddCircle.toCircle_zsmul, Pi.single_apply] at this
  simpa [circlePoint₂, eq_comm] using this
theorem ev_c (f : LaurentPolynomialRing n) : Continuous fun t : Fin n → UnitAddCircle => ev (mon fun i => circlePoint₂ (t i)) f :=
  continuous_finsetSum _ fun κ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_circlePoint.comp (continuous_apply i)).zpow₀ _ fun _ => .inl (Circle.coe_ne_zero _))
theorem ev_i (f : LaurentPolynomialRing n) : Integrable fun t : Fin n → UnitAddCircle => ev (mon fun i => circlePoint₂ (t i)) f :=
  (ev_c f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem int_ev (f : LaurentPolynomialRing n) : ∫ t : Fin n → UnitAddCircle, ev (mon fun i => circlePoint₂ (t i)) f = f.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [ev_zero]
  | add f g p q => simp only [ev_add]; rw [integral_add (ev_i f) (ev_i g), p, q]; simp
  | single κ c =>
    simp only [ev_s, mon]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun i x => circlePoint₂ x ^ κ i)]
    simp only [int_circle, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · simp [e]
    · obtain ⟨i, h⟩ := Function.ne_iff.1 e
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg h), mul_zero]

theorem symm_of {A : Type} [CommRing A] (φ : A →+* LaurentPolynomialRing n) (h : ∀ k, ∃ r r', φ r ≠ 0 ∧ φ r' = (Finset.univ.val.map tX).esymm k * φ r)
    (p : MvPolynomial (Fin n) ℤ) (s : p.IsSymmetric) : ∃ r r', φ r ≠ 0 ∧ φ r' = MvPolynomial.aeval tX p * φ r := by
  obtain ⟨q, e⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℤ (le_refl n) ⟨p, s⟩
  obtain rfl : _ = p := (MvPolynomial.esymmAlgHom_apply q).symm.trans (congrArg Subtype.val e)
  clear s e
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨1, a, by simp, by simp⟩
  | add a b x y =>
    obtain ⟨r, r', u, v⟩ := x
    obtain ⟨t, t', u', v'⟩ := y
    exact ⟨r * t, r' * t + r * t', by rw [map_mul]; exact mul_ne_zero u u', by simp only [map_add, map_mul, v, v']; ring⟩
  | mul_X a i x =>
    obtain ⟨r, r', u, v⟩ := x
    obtain ⟨t, t', u', v'⟩ := h (i + 1)
    exact ⟨r * t, r' * t', by rw [map_mul]; exact mul_ne_zero u u', by
      simp only [map_mul, v, v', MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm]; ring⟩
end UnramifiedPlaces.PotentialAutomorphy.BasedRingLatticeTheorem
