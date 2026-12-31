import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.AlgebraicIndependence

open MvPolynomial

noncomputable section

def derivationConstantsSubfield {L : Type*} [Field L] (δ : Derivation ℤ L L) : Subfield L where
  carrier := {c | δ c = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_aeval_of_kills_subfield {L : Type*} [Field L] (k : Subfield L) (δ : Derivation ℤ L L)
    (hk : ∀ c ∈ k, δ c = 0) (t : L) (p : Polynomial k) :
    δ (Polynomial.aeval t p) = Polynomial.aeval t (Polynomial.derivative p) * δ t := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul]
    exact hk _ a.2
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Derivation.leibniz,
      Derivation.leibniz_pow, Polynomial.derivative_C_mul_X_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, show (algebraMap k L a) = (a : L) from rfl, hk _ a.2]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul,
      map_natCast]
    push_cast
    rw [show (algebraMap k L a) = (a : L) from rfl]
    ring

theorem aeval_ne_zero_of_derivation_eq_one {L : Type*} [Field L] [CharZero L] (k : Subfield L) (t : L)
    (δ : Derivation ℤ L L) (hk : ∀ c ∈ k, δ c = 0) (ht1 : δ t = 1) :
    ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0 := by
  have : CharZero k := (RingHom.charZero_iff (algebraMap k L).injective).mpr inferInstance
  suffices H : ∀ n, ∀ p : Polynomial k, p.natDegree = n → p ≠ 0 → Polynomial.aeval t p ≠ 0 from
    fun p => H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hp h0
    by_cases hn : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C] at h0
      have hc : p.coeff 0 = 0 := (algebraMap k L).injective (by rw [h0, map_zero])
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hc, map_zero])
    · have hd : Polynomial.aeval t (Polynomial.derivative p) = 0 := by
        have e := congrArg δ h0
        rwa [derivation_aeval_of_kills_subfield k δ hk t p, ht1, mul_one, map_zero] at e
      exact ih _ (hpn ▸ Polynomial.natDegree_derivative_lt hn) _ rfl
        (Polynomial.derivative_ne_zero.mpr hn) hd

theorem mem_of_mem_closure_of_derivation_eq_zero_aux {L : Type*} [Field L] [CharZero L] (k : Subfield L) (t : L)
    (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0)
    (δ : Derivation ℤ L L) (hk : ∀ c ∈ k, δ c = 0) (ht1 : δ t = 1)
    (f : L) (hf : f ∈ Subfield.closure ((k : Set L) ∪ {t})) (hδ : δ f = 0) : f ∈ k := by
  have : CharZero k := (RingHom.charZero_iff (algebraMap k L).injective).mpr inferInstance
  let g : Polynomial k →+* L := (Polynomial.aeval t : Polynomial k →ₐ[k] L).toRingHom
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    exact ht p hne hp
  let φ : RatFunc k →+* L := IsFractionRing.lift hginj
  have hφ : ∀ p, φ (algebraMap _ _ p) = Polynomial.aeval t p := fun p =>
    IsFractionRing.lift_algebraMap hginj p
  have hle : Subfield.closure ((k : Set L) ∪ {t}) ≤ φ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro w (hc | hc)
    · refine ⟨algebraMap (Polynomial k) (RatFunc k) (Polynomial.C (⟨w, hc⟩ : k)), ?_⟩
      rw [hφ, Polynomial.aeval_C]
      rfl
    · rw [Set.mem_singleton_iff] at hc
      exact ⟨algebraMap (Polynomial k) (RatFunc k) Polynomial.X, by rw [hφ, Polynomial.aeval_X, hc]⟩
  obtain ⟨r, rfl⟩ := hle hf
  have hr : φ r = Polynomial.aeval t r.num / Polynomial.aeval t r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, hφ, hφ]
  have hB : Polynomial.aeval t r.denom ≠ 0 := ht _ (RatFunc.denom_ne_zero r)
  have hd : ∀ p : Polynomial k,
      δ (Polynomial.aeval t p) = Polynomial.aeval t (Polynomial.derivative p) := fun p => by
    rw [derivation_aeval_of_kills_subfield k δ hk t p, ht1, mul_one]
  have hrel : Polynomial.aeval t (r.denom * Polynomial.derivative r.num -
      r.num * Polynomial.derivative r.denom) = 0 := by
    rw [hr, Derivation.leibniz_div, hd, hd, smul_eq_mul] at hδ
    have e := (mul_eq_zero.mp hδ).resolve_left (pow_ne_zero _ (inv_ne_zero hB))
    rw [map_sub, map_mul, map_mul]
    simpa only [smul_eq_mul] using e
  have hrel' : r.denom * Polynomial.derivative r.num = r.num * Polynomial.derivative r.denom := by
    by_contra hne
    exact ht _ (sub_ne_zero.mpr hne) hrel
  have hdvd : r.denom ∣ Polynomial.derivative r.denom := by
    have e : r.denom ∣ Polynomial.derivative r.denom * r.num :=
      ⟨Polynomial.derivative r.num, by rw [mul_comm _ r.num, ← hrel']⟩
    exact (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right e
  have hB' : Polynomial.derivative r.denom = 0 := by
    by_contra hne
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
    have h2 : r.denom.natDegree ≠ 0 := fun h0 => hne (Polynomial.derivative_eq_zero.mpr h0)
    exact absurd (Polynomial.natDegree_derivative_lt h2) (not_lt.mpr h1)
  have hA' : Polynomial.derivative r.num = 0 := by
    rw [hB', mul_zero] at hrel'
    exact (mul_eq_zero.mp hrel').resolve_left (RatFunc.denom_ne_zero r)
  rw [hr, Polynomial.eq_C_of_derivative_eq_zero hA', Polynomial.eq_C_of_derivative_eq_zero hB',
    Polynomial.aeval_C, Polynomial.aeval_C]
  exact k.div_mem (SetLike.coe_mem _) (SetLike.coe_mem _)

theorem const_iter {L : Type*} [Field L] [CharZero L] (k : Subfield L) {n : ℕ}
    (t : Fin n → L) (δ : Fin n → Derivation ℤ L L) (hk : ∀ l, ∀ c ∈ k, δ l c = 0)
    (ht : ∀ l m, δ l (t m) = if m = l then 1 else 0) (z : L)
    (hz : z ∈ Subfield.closure ((k : Set L) ∪ Set.range t)) (hδ : ∀ l, δ l z = 0) : z ∈ k := by
  let kk : ℕ → Subfield L := fun m =>
    Subfield.closure ((k : Set L) ∪ {w | ∃ l : Fin n, l.val < m ∧ t l = w})
  have hk0 : kk 0 ≤ k := Subfield.closure_le.mpr (by
    rintro w (hw | ⟨l, hl, rfl⟩)
    · exact hw
    · exact absurd hl (Nat.not_lt_zero _))
  have key : ∀ m, z ∈ kk m → z ∈ k := by
    intro m
    induction m with
    | zero => exact fun h0 => hk0 h0
    | succ m ih =>
      intro hzm
      apply ih
      by_cases hm : m < n
      · let l0 : Fin n := ⟨m, hm⟩
        have hker : kk m ≤ derivationConstantsSubfield (δ l0) := Subfield.closure_le.mpr (by
          rintro w (hw | ⟨l, hl, rfl⟩)
          · exact hk l0 w hw
          · show δ l0 (t l) = 0
            rw [ht l0 l, if_neg]
            intro e
            rw [e] at hl
            exact lt_irrefl m hl)
        have h1 : δ l0 (t l0) = 1 := by rw [ht, if_pos rfl]
        refine mem_of_mem_closure_of_derivation_eq_zero_aux (kk m) (t l0)
          (aeval_ne_zero_of_derivation_eq_one (kk m) (t l0) (δ l0) (fun c hc => hker hc) h1) (δ l0)
          (fun c hc => hker hc) h1 z ?_ (hδ l0)
        refine (Subfield.closure_le.mpr ?_) hzm
        rintro w (hw | ⟨l, hl, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hw)))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | hl'
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨l, hl', rfl⟩)))
          · have e : l = l0 := Fin.ext hl'
            rw [e]
            exact Subfield.subset_closure (Or.inr rfl)
      · refine (Subfield.closure_le.mpr ?_) hzm
        rintro w (hw | ⟨l, hl, rfl⟩)
        · exact Subfield.subset_closure (Or.inl hw)
        · exact Subfield.subset_closure (Or.inr ⟨l, by have := l.2; omega, rfl⟩)
  apply key n
  refine (Subfield.closure_le.mpr ?_) hz
  rintro w (hw | ⟨l, rfl⟩)
  · exact Subfield.subset_closure (Or.inl hw)
  · exact Subfield.subset_closure (Or.inr ⟨l, l.2, rfl⟩)

theorem aeval_mem_subfield_of_le {L : Type*} [Field L] (S E : Subfield L) (hES : E ≤ S) (v : L)
    (hv : v ∈ S) (p : Polynomial E) : Polynomial.aeval v p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C]; exact hES a.2
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact S.mul_mem (hES a.2) (S.pow_mem hv _)

theorem der_aeval_mem {L : Type*} [Field L] (S E : Subfield L) (D : Derivation ℤ L L)
    (hD : ∀ c ∈ E, D c ∈ S) (v : L) (hv : v ∈ S) (p : Polynomial E) :
    ∃ s ∈ S, D (Polynomial.aeval v p) =
      s + Polynomial.aeval v (Polynomial.derivative p) * D v := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨D a, hD a a.2, ?_⟩
    rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
    rfl
  | add p q hp hq =>
    obtain ⟨s1, hs1, e1⟩ := hp
    obtain ⟨s2, hs2, e2⟩ := hq
    refine ⟨s1 + s2, S.add_mem hs1 hs2, ?_⟩
    rw [map_add, map_add, e1, e2, Polynomial.derivative_add, map_add]
    ring
  | monomial n a _ =>
    refine ⟨v ^ (n + 1) * D a, S.mul_mem (S.pow_mem hv _) (hD a a.2), ?_⟩
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Derivation.leibniz,
      Derivation.leibniz_pow, Polynomial.derivative_C_mul_X_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, show (algebraMap E L a) = (a : L) from rfl]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_natCast]
    push_cast
    rw [show (algebraMap E L a) = (a : L) from rfl]
    ring

theorem der_closure {L : Type*} [Field L] (D : Derivation ℤ L L) (s : Set L)
    (hs : ∀ w ∈ s, D w ∈ Subfield.closure s) (z : L) (hz : z ∈ Subfield.closure s) :
    D z ∈ Subfield.closure s := by
  let T : Subfield L :=
    { carrier := {w | w ∈ Subfield.closure s ∧ D w ∈ Subfield.closure s}
      mul_mem' := fun {a b} ha hb => ⟨Subfield.mul_mem _ ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Subfield.add_mem _ (Subfield.mul_mem _ ha.1 hb.2) (Subfield.mul_mem _ hb.1 ha.2)⟩
      one_mem' := ⟨Subfield.one_mem _, by rw [Derivation.map_one_eq_zero]; exact Subfield.zero_mem _⟩
      add_mem' := fun {a b} ha hb => ⟨Subfield.add_mem _ ha.1 hb.1, by
        rw [map_add]; exact Subfield.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Subfield.zero_mem _, by rw [map_zero]; exact Subfield.zero_mem _⟩
      neg_mem' := fun {a} ha => ⟨Subfield.neg_mem _ ha.1, by
        rw [map_neg]; exact Subfield.neg_mem _ ha.2⟩
      inv_mem' := fun a ha => ⟨Subfield.inv_mem _ ha.1, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact Subfield.mul_mem _
          (Subfield.neg_mem _ (Subfield.pow_mem _ (Subfield.inv_mem _ ha.1) _)) ha.2⟩ }
  have hle : Subfield.closure s ≤ T :=
    Subfield.closure_le.mpr fun w hw => ⟨Subfield.subset_closure hw, hs w hw⟩
  exact (hle hz).2

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem mem_of_mem_closure_of_derivation_eq_zero {L : Type*} [Field L] [CharZero L] (k : Subfield L) (t : L)
    (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0)
    (δ : Derivation ℤ L L) (hk : ∀ c ∈ k, δ c = 0) (ht1 : δ t = 1)
    (f : L) (hf : f ∈ Subfield.closure ((k : Set L) ∪ {t})) (hδ : δ f = 0) : f ∈ k :=
  mem_of_mem_closure_of_derivation_eq_zero_aux k t ht δ hk ht1 f hf hδ

theorem D'_mem (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (i : Fin (d + 1)) (z : HH)
    (hz : z ∈ thetaPointCoordSubfield K d HH u y) : D' i z ∈ thetaPointCoordSubfield K d HH u y := by
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH :=
    charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective
  let E : Subfield HH := (ratFuncToExtension K d HH).fieldRange
  have hEΩ : E ≤ thetaPointCoordSubfield K d HH u y := by
    rintro _ ⟨r, rfl⟩
    exact ι_mem_Ω y r
  have hDE : ∀ i', ∀ c ∈ E, D' i' c ∈ E := by
    rintro i' _ ⟨r, rfl⟩
    obtain ⟨g, hg⟩ := gaussCompletionPderiv_ι (K := K) (d := d) i' r
    refine ⟨g, ?_⟩
    show algebraMap _ HH (toGaussCompletion K d g) = D' i' (algebraMap _ HH (toGaussCompletion K d r))
    rw [h.1, hg]
  have hu0 : ∀ j, D' 0 (u y j) ∈ thetaPointCoordSubfield K d HH u y := by
    intro j
    obtain ⟨p, hp0, hp⟩ := gaussCompletionMoments_lemma3 hK D' u M x (isMomentData_of_isHyperplaneMomentData h) y j
    have : CharZero E := (RingHom.charZero_iff (algebraMap E HH).injective).mpr inferInstance
    let ρ : MvRationalFunctionField K d →+* E := (ratFuncToExtension K d HH).rangeRestrictField
    have halg : IsAlgebraic E (u y j) := by
      refine ⟨p.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hp
      exact hp
    have hint := halg.isIntegral
    have hsep : (minpoly E (u y j)).Separable := (minpoly.irreducible hint).separable
    have hm := minpoly.aeval E (u y j)
    have hm' := hsep.aeval_derivative_ne_zero hm
    obtain ⟨s, hs, hD⟩ := der_aeval_mem (thetaPointCoordSubfield K d HH u y) E (D' 0)
      (fun c hc => hEΩ (hDE 0 c hc)) (u y j) (u_mem_Ω y j) (minpoly E (u y j))
    rw [hm, map_zero] at hD
    have hv : D' 0 (u y j) =
        -s / Polynomial.aeval (u y j) (Polynomial.derivative (minpoly E (u y j))) := by
      rw [eq_div_iff hm']
      linear_combination -hD
    rw [hv]
    exact Subfield.div_mem _ (Subfield.neg_mem _ hs)
      (aeval_mem_subfield_of_le _ E hEΩ _ (u_mem_Ω y j) _)
  refine der_closure (D' i) (Set.range (ratFuncToExtension K d HH) ∪ Set.range (u y)) ?_ z hz
  rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
  · exact hEΩ (hDE i _ ⟨r, rfl⟩)
  · have e := h.2.2.2.2.2.2.2.1 y i j 0
    rw [h.2.2.1 y, mul_one] at e
    rw [e]
    exact Subfield.mul_mem _ (hu0 j) (u_mem_Ω y i)

theorem mem_pointCoordSubfield_of_hyperplaneDerivation_eq_zero (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (z : HH)
    (hz : z ∈ thetaPointCoordSubfield K d HH u y) (hE : ∀ l, hyperplaneDerivation D' (u y) l z = 0) :
    z ∈ pointCoordSubfield K d HH u y := by
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH :=
    charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective
  rw [varPointField_eq_closure_pointCoordSubfield_union h y] at hz
  exact const_iter _ (fun l : Fin d => extensionVar K d HH l.succ) (fun l => hyperplaneDerivation D' (u y) l)
    (fun l c hc => hyperplaneDerivation_F h y l c hc) (fun l m => hyperplaneDerivation_θ h (u y) l m) z hz hE

end
