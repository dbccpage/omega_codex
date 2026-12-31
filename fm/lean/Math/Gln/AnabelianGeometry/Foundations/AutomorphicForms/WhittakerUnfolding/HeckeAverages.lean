import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.WhittakerExistence
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
theorem int_and_reduction_eq_one_iff_dv {π : Kˣ} (hu : IsUniformizerOfValuationSubring x.1 π) (p : Fin k → Fin k → Prop) (u : GL (Fin k) K) :
    (Lo.Int x.1 u ∧ ∀ a b, p a b → rm x u a b = (1 : Matrix (Fin k) (Fin k) _) a b) ↔ ∀ a b, Lo.IsDivisibleByUniformizerPow x.1 π ((u.val - 1) a b) (if p a b then 1 else 0) := by
  have h1 : Lo.Int x.1 (1 : GL (Fin k) K) := (mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1
  rw [← residueMatrix_one₂]
  constructor
  · rintro ⟨a, b⟩ i j
    unfold Lo.IsDivisibleByUniformizerPow; split_ifs with e
    · rw [zpow_one]; exact (red_eq hu (a i j) (h1 i j)).1 (b i j e)
    · rw [zpow_zero, div_one]; exact sub_mem (a i j) (h1 i j)
  · intro h
    have a : Lo.Int x.1 u := fun i j => by
      have h2 : (u.val - 1) i j ∈ x.1 := by
        have := h i j
        unfold Lo.IsDivisibleByUniformizerPow at this; split_ifs at this
        · rw [zpow_one, hu] at this; exact (x.1.valuation_le_one_iff _).1 this.le
        · simpa using this
      simpa using add_mem h2 (h1 i j)
    exact ⟨a, fun i j e => (red_eq hu (a i j) (h1 i j)).2 (by simpa [Lo.IsDivisibleByUniformizerPow, e] using h i j)⟩
theorem stab_conj {π : Kˣ} (hu : IsUniformizerOfValuationSubring x.1 π) (l : Fin k) {c : Lo.κ x.1} (hc : c ≠ 0) (u : GL (Fin k) K) {u' : GL (Fin k) K}
    (e : u' = (Lo.pw π (Pi.single l 1 + 1))⁻¹ * u * Lo.pw π (Pi.single l 1 + 1)) :
    (u ∈ Kx k x ∧ Pi.single l 1 ᵥ* rm x u = Pi.single l 1) ↔ u' ∈ Kx k x ∧ rm x u' *ᵥ Pi.single l c = Pi.single l c := by
  have d : u'.val.det = u.val.det := by rw [e]; exact det_units_conj' _ _
  have kk : ∀ u : GL (Fin k) K, u ∈ Kx k x ↔ x.1.valuation u.val.det = 1 ∧ Lo.Int x.1 u := fun u => ⟨fun h => ⟨valuation_det_eq_one_of_mem_Kg h, (mem_Kg_iff_integral_and_inv_integral.1 h).1⟩, fun h => mem_maximalCompact_of_valuation_det_eq_one h.2 h.1⟩
  have r1 : Pi.single l 1 ᵥ* rm x u = Pi.single l 1 ↔ ∀ a b, a = l → rm x u a b = (1 : Matrix (Fin k) (Fin k) _) a b := by
    simp [funext_iff, one_apply, Pi.single_apply, eq_comm]
    exact ⟨fun h a b e => e ▸ h b, fun h b => h l b rfl⟩
  have r2 : rm x u' *ᵥ Pi.single l c = Pi.single l c ↔ ∀ a b, b = l → rm x u' a b = (1 : Matrix (Fin k) (Fin k) _) a b := by
    simp only [funext_iff, forall_eq]
    refine forall_congr' fun a => ?_
    by_cases h : a = l <;> simp [h, hc, one_apply]
  rw [kk, kk, r1, r2, and_assoc, and_assoc, int_and_reduction_eq_one_iff_dv hu, int_and_reduction_eq_one_iff_dv hu, d]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => ?_
  have : (u'.val - 1) a b = (π : K) ^ ((if b = l then 1 else 0) - if a = l then 1 else 0 : ℤ) * (u.val - 1) a b := by
    rw [e, pw_inv_eq_pw_neg, Matrix.sub_apply, pw_mul_mul_pw_apply, Matrix.sub_apply, mul_sub]
    congr 1
    · congr 2; simp [Pi.single_apply]; ring
    · by_cases h : a = b
      · subst h; simp
      · simp [h]
  rw [this, Lo.IsDivisibleByUniformizerPow, Lo.IsDivisibleByUniformizerPow, zpow_sub₀ π.ne_zero]
  refine Iff.of_eq (congrArg (· ∈ x.1) ?_)
  split_ifs <;> field_simp
theorem diagonalPow_const_pow (π : Kˣ) (c : ℤ) (n : ℕ) : Lo.pw π (fun _ : Fin k => c) ^ n = Lo.pw π fun _ => n * c := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact uniformizerDiagonal_zero₂.symm
  | succ n ih => rw [pow_succ, ih, ← uniformizerDiagonal_add]; congr 1; funext i; simp; ring
theorem centralDivisorElement_apply_eq_one {V} (h : F.D V = 0) : zD F k V = 1 := by simp only [zD, tp, Finsupp.smul_apply, h, smul_zero]; exact uniformizerDiagonal_zero₂
theorem exists_tau (hF : F.IsAdmissibleAdditiveCharacterFrame) (s : ℤˣ) : ∃ τ b : Fam ka K (k + 1), IsFrameShiftElement F b ∧ IsAdelicFamily τ ∧ IsDeg τ ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) ∧ (∀ V, V ≠ F.v → τ V = zD F k V) ∧
    NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v) ∧ ∀ x (W : ResidueVectorForm Om x k) η, (∀ b, IsFrameShiftElement F b → IsAdelicFamily b → ∀ g ξ, W (g * b) ξ = η * W g ξ) → (∀ g ξ, W (g * Pi.mulSingle F.v (-1)) ξ = W g (-ξ)) →
      ∀ g ξ, W (g * τ) ξ = η ^ (k + 2) * W g ((-((s : ℤ) : Lo.κ x.1)) • ξ) := by
  obtain ⟨β, b1, b2, b3⟩ := exists_matrix_valuation_det_eq_zpow_add_two (k := k) (O := F.v.1) (π := F.pi F.v)
  let b : Fam ka K (k + 1) := tp F.pi (fun _ => F.D) * Pi.mulSingle F.v β
  have bv : b F.v = β := by simp only [b, tp, Pi.mul_apply, D_T hF vT, Pi.mulSingle_eq_same]; exact (congrArg (· * β) uniformizerDiagonal_zero₂).trans (one_mul _)
  have hb : IsFrameShiftElement F b := ⟨fun V hV => by simp [b, tp, hV], by rw [bv, b1]⟩
  have ab : IsAdelicFamily b := ad_mul (isAdelicFamily_tp_of_units _ _) (ad_single _ _)
  have db : IsDeg b ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg) := by
    have := isDeg_tp_hd hF.2.1 fun _ : Fin (k + 1) => F.D
    rw [hd_eq_sum_deg] at this
    refine deg_mul (by simpa using this) ⟨_, deg_single _ _, fun V t ht => ?_⟩
    by_cases e : V = F.v
    · subst e; rw [Pi.mulSingle_eq_same, b2, Finsupp.single_eq_same, unif_eq ht (hF.2.1 _)]
    · simp [e]
  have pb : ∀ n : ℕ, IsAdelicFamily (b ^ n) ∧ IsDeg (b ^ n) (n * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) := fun n => by
    induction n with
    | zero => simpa using ⟨ad_K fun _ => one_mem _, deg_K fun _ => one_mem _⟩
    | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul (n : ℤ)]; exact ⟨ad_mul ih.1 ab, deg_mul ih.2 db⟩
  have eK : (if s = 1 then -1 else 1 : GL (Fin (k + 1)) K) ∈ Kx _ F.v := by split_ifs; exacts [neg_K.1, one_mem _]
  refine ⟨b ^ (k + 2) * Pi.mulSingle F.v (if s = 1 then -1 else 1), b, hb, ad_mul (pb _).1 (ad_single _ _), by simpa using deg_mul (pb (k + 2)).2 (deg_K (single_K eK)),
    fun V hV => ?_, ?_, fun x W η h1 h2 g ξ => ?_⟩
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hV, mul_one, Pi.pow_apply, hb.1 V hV, diagonalPow_const_pow]; simp [zD, tp]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.pow_apply, bv]
    exact (b3.pow _).mul (by split_ifs; exacts [nm_neg, normalizesIwahoriCharacter_one])
  · have : ∀ (n : ℕ) ξ, W (g * b ^ n) ξ = η ^ n * W g ξ := fun n ξ => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, h1 b hb ab, ih]; ring
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [← mul_assoc, if_pos rfl, h2, this]; simp
    · rw [if_neg (by decide), Pi.mulSingle_one, mul_one, this]; simp
theorem tau_conj {τ : Fam ka K (k + 1)} (h1 : ∀ V, V ≠ F.v → τ V = zD F k V) (u : Fam ka K (k + 1)) {V} (hV : V ≠ F.v) : (τ⁻¹ * u * τ) V = u V := by
  simp only [Pi.mul_apply, Pi.inv_apply, h1 V hV]
  rw [mul_assoc, ← Pi.mul_apply u, ← centralDivisorElement_mul_comm]; simp
theorem mem_J0 {hF : F.IsAdmissibleAdditiveCharacterFrame} {u : Fam ka K k} : u ∈ J0 hF k ↔ (∀ V, V ≠ F.v → u V ∈ Kx k V) ∧ Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u F.v) :=
  ⟨fun h => ⟨fun V _ => h.1 V, h.2⟩, fun h => ⟨fun V => by
    by_cases e : V = F.v
    · subst e; exact mem_Kg_of_iwahori (unV hF _) h.2
    · exact h.1 V e, h.2⟩⟩
theorem tau_J0 {hF : F.IsAdmissibleAdditiveCharacterFrame} {τ : Fam ka K (k + 1)} (h1 : ∀ V, V ≠ F.v → τ V = zD F k V) (h2 : NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v)) (u) : u ∈ J0 hF _ ↔ τ⁻¹ * u * τ ∈ J0 hF _ := by
  rw [mem_J0, mem_J0]
  exact and_congr (forall_congr' fun V => forall_congr' fun hV => by rw [tau_conj h1 u hV]) (h2.inv _).symm
def MulVecStabilizerSubgroup (hF : F.IsAdmissibleAdditiveCharacterFrame) (ξ : Fin k → Lo.κ x.1) : Subgroup (Fam ka K k) where
  carrier := {u | u ∈ J0 hF k ∧ rm x (u x) *ᵥ ξ = ξ}
  one_mem' := ⟨one_mem _, by rw [Pi.one_apply, residueMatrix_one₂, one_mulVec]⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Pi.mul_apply, rm_mul_of_mem_Kx (a.1.1 x) (b.1.1 x), ← mulVec_mulVec, b.2, a.2]⟩
  inv_mem' a := ⟨inv_mem a.1, ((mvE (a.1.1 x)).symm_apply_eq.2 a.2.symm :)⟩
def VecMulStabilizerSubgroup (hF : F.IsAdmissibleAdditiveCharacterFrame) (ξ : Fin k → Lo.κ x.1) : Subgroup (Fam ka K k) where
  carrier := {u | u ∈ J0 hF k ∧ ξ ᵥ* rm x (u x) = ξ}
  one_mem' := ⟨one_mem _, by rw [Pi.one_apply, residueMatrix_one₂, vecMul_one]⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Pi.mul_apply, rm_mul_of_mem_Kx (a.1.1 x) (b.1.1 x), ← vecMul_vecMul, a.2, b.2]⟩
  inv_mem' a := ⟨inv_mem a.1, ((vmE (a.1.1 x)).symm_apply_eq.2 a.2.symm :)⟩
theorem jab {hF : F.IsAdmissibleAdditiveCharacterFrame} (hx : x ≠ F.v) {τ : Fam ka K (k + 1)} (h1 : ∀ V, V ≠ F.v → τ V = zD F k V) (h2 : NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v)) (l) {c : Lo.κ x.1} (hc : c ≠ 0) (u) :
    u ∈ VecMulStabilizerSubgroup (x := x) hF (Pi.single l 1) ↔ (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1)))⁻¹ * u * (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1))) ∈ MulVecStabilizerSubgroup hF (Pi.single l c) := by
  generalize e : (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1)))⁻¹ * u * (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1))) = u'
  have e0 : ∀ V, u' V = ((Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1)) : Fam ka K _) V)⁻¹ * (τ⁻¹ * u * τ) V * (Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single l 1 + 1)) : Fam ka K _) V := fun V => by
    rw [← e]; simp [mul_assoc]
  have e1 := stab_conj (unV hF x) l hc (u x) (u' := u' x) (by rw [e0, tau_conj h1 u hx, Pi.mulSingle_eq_same])
  have e2 : ∀ V, V ≠ F.v → V ≠ x → u' V = u V := fun V a b => by rw [e0, tau_conj h1 u a, Pi.mulSingle_eq_of_ne b]; simp
  have e3 : Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u' F.v) ↔ Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u F.v) := by
    rw [e0, Pi.mulSingle_eq_of_ne hx.symm, inv_one, one_mul, mul_one]; exact h2.inv _
  constructor
  · intro h
    have := e1.1 ⟨h.1.1 x, h.2⟩
    refine ⟨mem_J0.2 ⟨fun V a => ?_, e3.2 h.1.2⟩, this.2⟩
    by_cases b : V = x
    exacts [b ▸ this.1, e2 V a b ▸ h.1.1 V]
  · intro h
    have := e1.2 ⟨h.1.1 x, h.2⟩
    refine ⟨mem_J0.2 ⟨fun V a => ?_, e3.1 h.1.2⟩, this.2⟩
    by_cases b : V = x
    exacts [b ▸ this.1, e2 V a b ▸ h.1.1 V]
theorem hk_Ja_eq_finsum {hF : F.IsAdmissibleAdditiveCharacterFrame} (hx : x ≠ F.v) (l : Fin k) {c : Lo.κ x.1} (hc : c ≠ 0) (f : Fam ka K k → Om) (g) (Φ : (Fin k → Lo.κ x.1) → Om) (h0 : Φ 0 = 0)
    (h : ∀ u ∈ J0 hF k, f (g * u) = Φ (rm x (u x) *ᵥ Pi.single l c)) : DoubleCosetMass.hk (MulVecStabilizerSubgroup hF (Pi.single l c)) (J0 hF k) f g = ∑ᶠ y, Φ y := by
  rw [hk_eq (MulVecStabilizerSubgroup hF (Pi.single l c)) (J0 hF k) (fun _ h => h.1) (fun u => rm x (u x) *ᵥ Pi.single l c) (fun u hu u' hu' => ?_) f g Φ h]
  · refine finsum_congr fun y => ?_
    by_cases hy : y = 0
    · simp [hy, h0]
    · obtain ⟨u, hu, e⟩ := trans_col hy l hc
      rw [finsum_eq_if, if_pos ⟨_, single_J0 hF hx hu, by simpa only [Pi.mulSingle_eq_same] using e⟩]
  · refine Iff.trans ?_ (and_iff_right (mul_mem (inv_mem hu) hu')).symm
    rw [Pi.mul_apply, Pi.inv_apply, rm_mul_of_mem_Kx (inv_mem (hu.1 x)) (hu'.1 x), ← mulVec_mulVec, eq_comm]
    exact (mvE (hu.1 x)).symm_apply_eq.symm
theorem hk_Jb_of_row_vector_function {hF : F.IsAdmissibleAdditiveCharacterFrame} (hx : x ≠ F.v) (l : Fin k) (f : Fam ka K k → Om) (g) (Φ : (Fin k → Lo.κ x.1) → Om) (h0 : Φ 0 = 0)
    (h : ∀ u ∈ J0 hF k, f (g * u) = Φ (Pi.single l 1 ᵥ* rm x (u x)⁻¹)) : DoubleCosetMass.hk (VecMulStabilizerSubgroup (x := x) hF (Pi.single l 1)) (J0 hF k) f g = ∑ᶠ y, Φ y := by
  rw [hk_eq (VecMulStabilizerSubgroup (x := x) hF (Pi.single l 1)) (J0 hF k) (fun _ h => h.1) (fun u : Fam ka K k => Pi.single l 1 ᵥ* rm x (u x)⁻¹) (fun u hu u' hu' => ?_) f g Φ h]
  · refine finsum_congr fun y => ?_
    by_cases hy : y = 0
    · simp [hy, h0]
    · obtain ⟨u, hu, e⟩ := trans_row hy l
      rw [finsum_eq_if, if_pos ⟨_, single_J0 hF hx hu, by simpa only [Pi.mulSingle_eq_same] using e⟩]
  · refine Iff.trans ?_ (and_iff_right (mul_mem (inv_mem hu) hu')).symm
    rw [Pi.mul_apply, Pi.inv_apply, rm_mul_of_mem_Kx (inv_mem (hu.1 x)) (hu'.1 x), ← vecMul_vecMul]
    exact (vmE (hu'.1 x)).eq_symm_apply
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
