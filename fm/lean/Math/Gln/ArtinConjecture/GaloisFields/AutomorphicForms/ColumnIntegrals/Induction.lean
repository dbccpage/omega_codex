import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ColumnIntegrals.Equivariance
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.ColumnIntegralInduction
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

theorem continuous_colM (j : Fin n) : Continuous (columnUnipotent (R := RamanujanSelberg.Ad K) j) := by
  have h : Continuous fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => strictUpperColumn j x := by
    refine continuous_matrix fun a b => ?_
    by_cases hb : a < j ∧ b = j
    · simp only [colX_apply, dif_pos hb]; fun_prop
    · simp only [colX_apply, dif_neg hb]; fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add h, continuous_const.sub h⟩

theorem chC_eq_character_neg_last (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (j : Fin n) (h : 0 < j.val) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) :
    chC Ψ j x = (Ψ (-x ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩) : ℂ) := by
  rw [chC, dif_pos h]

def P (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) (m : ℕ) : Prop :=
  Continuous (PartialWhittakerIntegral Ψ φ m) ∧
  (∀ i : Fin n, i.val + m < n → ∀ (q : {a : Fin n // a < i} → K) g,
    PartialWhittakerIntegral Ψ φ m (columnUnipotent i (fun a => algebraMap K (RamanujanSelberg.Ad K) (q a)) * g) = PartialWhittakerIntegral Ψ φ m g) ∧
  ∀ u : RamanujanSelberg.G K n, IsUpperUnitriangular₂ u → (∀ a b : Fin n, b.val + m < n → u.val a b = if a = b then 1 else 0) →
    ∀ g, PartialWhittakerIntegral Ψ φ m (u * g) = (Ψ (superdiagonalSum₄ u) : ℂ) * PartialWhittakerIntegral Ψ φ m g

theorem P_zero (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) (hφ : Continuous φ)
    (hK : ∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g) :
    P Ψ φ 0 := by
  refine ⟨hφ, fun i _ q g => ?_, fun u _ hid g => ?_⟩
  · have := hK (columnUnipotent i q) g
    rwa [colM_map] at this
  · have h1 : u = 1 := by
      apply Units.ext
      ext a b
      rw [hid a b (by omega), Units.val_one, Matrix.one_apply]
    have h2 : superdiagonalSum₄ u = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right_iff, hid a b (by omega)]
      intro hab
      rw [if_neg]
      rintro rfl
      omega
    rw [h2, h1, one_mul, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

theorem P_succ (hs : ShearI) (hb : AdelicQuotientIntegralBasics) (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hΨ : IsAdeleClassAddChar Ψ) (φ : RamanujanSelberg.G K n → ℂ)
    (m : ℕ) (hm : m + 1 < n) (ih : P Ψ φ m) : P Ψ φ (m + 1) := by
  obtain ⟨hc, hr, he⟩ := ih
  have hj0 : 0 < (cj n m hm).val := by simp only [cj]; omega
  have hjm : (cj n m hm).val + m + 1 = n := by simp only [cj]; omega
  generalize hjd : cj n m hm = j at hj0 hjm
  have hW : ∀ g, PartialWhittakerIntegral Ψ φ (m + 1) g =
      AdelicQuotientIntegral₂ K (fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ m (columnUnipotent j x * g) * chC Ψ j x) := by
    subst hjd
    intro g
    simp only [PartialWhittakerIntegral, dif_pos hm]
  have hch : Continuous (chC Ψ j) := by
    rw [funext (chC_eq_character_neg_last Ψ j hj0)]
    exact continuous_subtype_val.comp (hΨ.1.comp (continuous_apply _).neg)
  have hF : ∀ g, Continuous fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ m (columnUnipotent j x * g) * chC Ψ j x :=
    fun g => (hc.comp ((continuous_colM j).mul continuous_const)).mul hch
  have hP : ∀ g, Per fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ m (columnUnipotent j x * g) * chC Ψ j x := by
    intro g q x
    simp only [colM_add, mul_assoc, hr j (by omega) q, chC_eq_character_neg_last Ψ j hj0]
    simp only [Pi.add_apply, neg_add, AddChar.map_add_eq_mul, ← map_neg, hΨ.2, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [funext hW]
    refine (hb K).1 _ _ _ ?_
    exact (hc.comp (((continuous_colM j).comp continuous_fst).mul continuous_snd)).mul (hch.comp continuous_fst)
  · intro i hi q g
    have hij : i < j := Fin.lt_def.2 (by omega)
    let qA : {a : Fin n // a < i} → RamanujanSelberg.Ad K := fun a => algebraMap K (RamanujanSelberg.Ad K) (q a)
    let s := sh hij qA
    have hsc : ∀ a, Continuous (s a) := by
      intro a
      by_cases h : a.1 < i
      · simp only [s, funext (fun x => show sh hij qA a x = _ from dif_pos h)]
        fun_prop
      · simp only [s, funext (fun x => show sh hij qA a x = _ from dif_neg h)]
        fun_prop
    have hsd : ∀ a x y, (∀ b : {a : Fin n // a < j}, a < b → x b = y b) → s a x = s a y := by
      intro a x y h
      simp only [s, sh]
      split_ifs with ha
      · rw [h ⟨i, hij⟩ ha]
      · rfl
    have key := @hs K _ _ {a : Fin n // a < j} _ (OrderDual.instLinearOrder {a : Fin n // a < j}) _ s
      (hF g) (hP g) hsc hsd
    rw [hW, hW, ← key]
    refine congrArg (AdelicQuotientIntegral₂ K) (funext fun x => ?_)
    rw [← mul_assoc, colM_mul_colM_of_lt hij, mul_assoc, hr i (by omega)]
    congr 1
    rw [chC_eq_character_neg_last Ψ j hj0, chC_eq_character_neg_last Ψ j hj0, Pi.add_apply]
    congr 2
    simp only [s, sh]
    rw [dif_neg, add_zero]
    intro h
    have := Fin.lt_def.1 h
    have := Fin.lt_def.1 hij
    simp at *
    omega
  · intro u hu hid g
    obtain ⟨u', c, huc, hu', hid', hval⟩ := split_col hjm hu hid
    have hS : superdiagonalSum₄ u = superdiagonalSum₄ u' + c ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩ := by
      rw [supS_eq_sd, supS_eq_sd, hval, sd_add, sd_colX j hj0]
    have key := hs K {a : Fin n // a < j} _ (fun i _ => c i) (hF g) (hP g) (fun _ => continuous_const)
      (fun _ _ _ _ => rfl)
    rw [hW, hW, ← key, AdelicQuotientIntegral₂, AdelicQuotientIntegral₂, ← integral_const_mul]
    refine congrArg _ (funext fun x => ?_)
    obtain ⟨u'', hcomm, hu'', hid'', hS''⟩ := conj_col hjm hu' hid' x
    rw [huc, ← mul_assoc, ← mul_assoc, hcomm, mul_assoc u'', ← colM_add, mul_assoc, he u'' hu'' hid'', hS'', ← huc, hS]
    simp only [chC_eq_character_neg_last Ψ j hj0, Pi.add_apply, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, AddChar.map_neg_eq_inv,
      Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]

end ArtinGaloisProofs.ColumnIntegralInduction

theorem ArtinGalois.GlobalWhittakerIntegral.eqOf_holds : ArtinGalois.GlobalWhittakerIntegral.EqOf := by
  unfold ArtinGalois.GlobalWhittakerIntegral.EqOf
  rintro ⟨hs, -, hb, -⟩ K _ _ Ψ hΨ n φ hφ hK
  have hP : ∀ m, m ≤ n - 1 → ArtinGaloisProofs.ColumnIntegralInduction.P Ψ φ m := by
    intro m
    induction m with
    | zero => exact fun _ => ArtinGaloisProofs.ColumnIntegralInduction.P_zero Ψ φ hφ hK
    | succ m ih => exact fun h => ArtinGaloisProofs.ColumnIntegralInduction.P_succ hs hb Ψ hΨ φ m (by omega) (ih (by omega))
  obtain ⟨hc, -, he⟩ := hP (n - 1) le_rfl
  refine ⟨hc, fun u hu => he u hu fun a b hab => ?_⟩
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h (by rw [Fin.lt_def]; omega)
  · rw [if_pos h, h, hu.2]
  · rw [if_neg h.ne', hu.1 h]
