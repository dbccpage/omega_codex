import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable (x : P ka K)
abbrev iK (h : GL (Fin k) x.1) : GL (Fin k) K := GeneralLinearGroup.map x.1.subtype h
abbrev rK (h : GL (Fin k) x.1) : Matrix (Fin k) (Fin k) (Lo.κ x.1) := h.val.map (IsLocalRing.residue x.1)
def HeckeSumOnFamilies (Q : GL (Fin (k + 1)) K → Prop) (f : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g y => ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ Kx _ x) (_ : Q (Quotient.out c)),
  f (g * Pi.mulSingle x (Quotient.out c)) (vecMul y ((Quotient.out c).val.map (red x)))
def HeckeSumOnLocalFunctions (Q : GL (Fin k) K → Prop) (W : GL (Fin k) K → Om) (g : GL (Fin k) K) : Om := ∑ᶠ (c : GL (Fin k) K ⧸ Kx _ x) (_ : Q (Quotient.out c)), W (g * Quotient.out c)
def GG (f : ResidueVectorForm Om x k) (g : Fam ka K (k + 1)) (y : Fin (k + 1) → K) (c : GL (Fin (k + 1)) K) : Om :=
  if ∀ i, vecMul y c.val i ∈ x.1 then f (g * Pi.mulSingle x c) (red x ∘ vecMul y c.val) else 0
def LYp (f : ResidueVectorForm Om x k) : Prop := (∀ g, f g 0 = 0) ∧ ∀ g (h : GL (Fin (k + 1)) x.1) y, f (g * Pi.mulSingle x (iK x h)) (vecMul y (rK x h)) = f g y
def LYm (f : ResidueVectorForm Om x k) : Prop := (∀ g, f g 0 = 0) ∧ ∀ g (h : GL (Fin (k + 1)) x.1) y, f (g * Pi.mulSingle x (iK x h)) y = f g (mulVec (rK x h) y)
def BiK (Q : GL (Fin k) K → Prop) : Prop := ∀ c, Q c → Lo.Int x.1 c ∧ ∀ h ∈ Kx k x, Q (h * c) ∧ Q (c * h)
variable {x}

theorem forall_yp_lc_iff_lYp (f : ResidueVectorForm Om x k) : (∀ g, Lo.IsUpperResidueFunction x.1 (lc x f g)) ↔ LYp x f := by
  constructor
  · intro h
    exact ⟨fun g => by simpa [lc] using (h g).1 1, fun g u y => by simpa [lc] using (h g).2 1 u y⟩
  · intro h g
    refine ⟨fun c => h.1 _, fun c u y => ?_⟩
    simp only [lc, Pi.mulSingle_mul, ← mul_assoc]
    exact h.2 _ u y
theorem forall_ym_lc_iff_lYm (f : ResidueVectorForm Om x k) : (∀ g, Lo.IsLowerResidueFunction x.1 (lc x f g)) ↔ LYm x f := by
  constructor
  · intro h
    exact ⟨fun g => by simpa [lc] using (h g).1 1, fun g u y => by simpa [lc] using (h g).2 1 u y⟩
  · intro h g
    refine ⟨fun c => h.1 _, fun c u y => ?_⟩
    simp only [lc, Pi.mulSingle_mul, ← mul_assoc]
    exact h.2 _ u y

theorem red_coe (a : x.1) : red x (a : K) = IsLocalRing.residue x.1 a := by simp [red]
theorem map_red_iK_eq_rK (h : GL (Fin k) x.1) : (iK x h).val.map (red x) = rK x h := by
  ext i j; exact red_coe _
theorem int_K {h : GL (Fin k) K} (hh : h ∈ Kx k x) : Lo.Int x.1 h := by
  obtain ⟨u, rfl⟩ := hh
  exact fun a b => (u.val a b).2
theorem red_vecMul (y : Fin k → K) (c : Matrix (Fin k) (Fin k) K) (hy : ∀ i, y i ∈ x.1) (hc : ∀ a b, c a b ∈ x.1) :
    (∀ i, vecMul y c i ∈ x.1) ∧ red x ∘ vecMul y c = vecMul (red x ∘ y) (c.map (red x)) := by
  have e : ∀ i, vecMul y c i = ((∑ j, (⟨y j, hy j⟩ : x.1) * ⟨c j i, hc j i⟩ : x.1) : K) := by
    intro i
    change _ = x.1.subtype _
    rw [map_sum]; rfl
  refine ⟨fun i => e i ▸ Subtype.property _, ?_⟩
  ext i
  rw [Function.comp, e, red_coe, map_sum]
  simp only [vecMul, dotProduct, map_mul, ← red_coe]
  rfl
theorem red_lift (y : Fin k → Lo.κ x.1) : ∃ z : Fin k → K, (∀ i, z i ∈ x.1) ∧ red x ∘ z = y := by
  choose z hz using fun i => IsLocalRing.residue_surjective (y i)
  exact ⟨fun i => z i, fun i => (z i).2, funext fun i => (red_coe _).trans (hz i)⟩

theorem GG_apply_mul (f : ResidueVectorForm Om x k) (g y) (c c' : GL (Fin (k + 1)) K) (h : ∀ i, vecMul y c.val i ∈ x.1) (h' : Lo.Int x.1 c') :
    GG x f g y (c * c') = f (g * Pi.mulSingle x c * Pi.mulSingle x c') (vecMul (red x ∘ vecMul y c.val) (c'.val.map (red x))) := by
  have := red_vecMul _ _ h h'
  rw [GG, Units.val_mul, ← vecMul_vecMul, if_pos this.1, this.2, Pi.mulSingle_mul, mul_assoc]
theorem residue_vector_extension_one (f : ResidueVectorForm Om x k) (g y) (h : ∀ i, y i ∈ x.1) : GG x f g y 1 = f g (red x ∘ y) := by
  simp [GG, h]
theorem GG_right_invariant_of_lYp {f : ResidueVectorForm Om x k} (hf : LYp x f) (g y) : Lo.IsRightIntegralInvariant₄ x.1 (GG x f g y) := by
  intro c h hh
  by_cases e : ∀ i, vecMul y c.val i ∈ x.1
  · rw [GG_apply_mul f g y c h e (int_K hh)]
    obtain ⟨u, rfl⟩ := hh
    rw [map_red_iK_eq_rK, hf.2, GG, if_pos e]
  · rw [GG, GG, if_neg e, if_neg]
    intro e'
    have := (red_vecMul _ _ e' (int_K (inv_mem hh))).1
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_right] at this
    exact e this
theorem GG_HQ_eq_ZQ_GG {Q} (hQ : BiK x Q) (f : ResidueVectorForm Om x k) (g y) (c : GL (Fin (k + 1)) K) (h : ∀ i, vecMul y c.val i ∈ x.1) :
    GG x (HeckeSumOnFamilies x Q f) g y c = HeckeSumOnLocalFunctions x Q (GG x f g y) c := by
  rw [GG, if_pos h, HeckeSumOnFamilies, HeckeSumOnLocalFunctions]
  exact finsum_congr fun c' => finsum_congr fun hc => (GG_apply_mul f g y c _ h (hQ _ hc).1).symm
theorem ZQ_right_invariant {Q : GL (Fin k) K → Prop} (hQ : BiK x Q) {W : GL (Fin k) K → Om} (hW : Lo.IsRightIntegralInvariant₄ x.1 W) : Lo.IsRightIntegralInvariant₄ x.1 (HeckeSumOnLocalFunctions x Q W) := by
  intro g h hh
  unfold HeckeSumOnLocalFunctions
  refine finsum_eq_of_bijective (fun c => h • c) (MulAction.bijective h) fun c => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Kx k x) (h * Quotient.out c)
  have e : h • c = QuotientGroup.mk (h * Quotient.out c) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e, hu, ← mul_assoc, hW _ _ u.2, mul_assoc]
  refine finsum_congr_Prop (propext ⟨fun q => ((hQ _ ((hQ _ q).2 h hh).1).2 _ u.2).2, fun q => ?_⟩) fun _ => rfl
  simpa [mul_assoc] using ((hQ _ ((hQ _ q).2 _ (inv_mem u.2)).2).2 _ (inv_mem hh)).1
theorem HQ_reduction_eq_ZQ_GG_one {Q} (hQ : BiK x Q) (f : ResidueVectorForm Om x k) (g y) (h : ∀ i, y i ∈ x.1) : HeckeSumOnFamilies x Q f g (red x ∘ y) = HeckeSumOnLocalFunctions x Q (GG x f g y) 1 := by
  rw [← GG_HQ_eq_ZQ_GG hQ f g y 1 (by simpa using h), residue_vector_extension_one _ _ _ h]
theorem lYp_HQ_of_lYp {Q} (hQ : BiK x Q) {f : ResidueVectorForm Om x k} (hf : LYp x f) : LYp x (HeckeSumOnFamilies x Q f) := by
  refine ⟨fun g => by simp [HeckeSumOnFamilies, hf.1], fun g u y => ?_⟩
  obtain ⟨z, hz, rfl⟩ := red_lift y
  have hu : iK x u ∈ Kx _ x := ⟨u, rfl⟩
  have := red_vecMul _ _ hz (int_K hu)
  rw [HQ_reduction_eq_ZQ_GG_one hQ f g z hz, ← ZQ_right_invariant hQ (GG_right_invariant_of_lYp hf g z) 1 _ hu, one_mul, ← GG_HQ_eq_ZQ_GG hQ f g z _ this.1, GG, if_pos this.1, this.2, map_red_iK_eq_rK]
theorem HQ_HQ_eq_ZQ_ZQ_GG_one {Q Q'} (hQ : BiK x Q) (hQ' : BiK x Q') (f : ResidueVectorForm Om x k) (g y) (h : ∀ i, y i ∈ x.1) :
    HeckeSumOnFamilies x Q (HeckeSumOnFamilies x Q' f) g (red x ∘ y) = HeckeSumOnLocalFunctions x Q (HeckeSumOnLocalFunctions x Q' (GG x f g y)) 1 := by
  rw [HQ_reduction_eq_ZQ_GG_one hQ _ g y h, HeckeSumOnLocalFunctions, HeckeSumOnLocalFunctions]
  refine finsum_congr fun c => finsum_congr fun hc => GG_HQ_eq_ZQ_GG hQ' f g y _ ?_
  rw [one_mul]
  exact (red_vecMul _ _ h (hQ _ hc).1).1

theorem int_mul {a b : GL (Fin k) K} (ha : Lo.Int x.1 a) (hb : Lo.Int x.1 b) : Lo.Int x.1 (a * b) := fun i j => by
  rw [Units.val_mul, mul_apply]
  exact sum_mem fun l _ => mul_mem (ha _ _) (hb _ _)
theorem int_det {a : GL (Fin k) K} (ha : Lo.Int x.1 a) : x.1.valuation a.val.det ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, det_apply']
  exact sum_mem fun l _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => ha _ _)
theorem K_det {a : GL (Fin k) K} (ha : a ∈ Kx k x) : x.1.valuation a.val.det = 1 := by
  have h1 := int_det (int_K ha)
  have h2 := int_det (int_K (inv_mem ha))
  have h3 : x.1.valuation a.val.det * x.1.valuation (a⁻¹).val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul]; simp
  refine le_antisymm h1 ?_
  calc 1 = _ := h3.symm
    _ ≤ x.1.valuation a.val.det * 1 := by gcongr
    _ = _ := mul_one _
theorem pw_const_mul_comm (π : Kˣ) (n : ℤ) (h : GL (Fin k) K) : Lo.pw π (fun _ => n) * h = h * Lo.pw π (fun _ => n) := by
  ext i j
  simp [Lo.pw, mul_comm]
theorem diagonalPow_add (π : Kˣ) (a b : Fin k → ℤ) : Lo.pw π (a + b) = Lo.pw π a * Lo.pw π b := by
  ext i j
  by_cases h : i = j <;> simp [Lo.pw, zpow_add₀, h]
theorem diagonalPow_zero₂ (π : Kˣ) : Lo.pw π (0 : Fin k → ℤ) = 1 := by
  ext i j
  simp [Lo.pw]
def HasLengthAndIntegralScaledInverse (x : P ka K) (π : Kˣ) (j : ℕ) (c : GL (Fin k) K) : Prop := Lo.Len x.1 π c j ∧ Lo.Int x.1 (Lo.pw π 1 * c⁻¹)
theorem biinvariant_length (π : Kˣ) (n : ℕ) : BiK x fun c : GL (Fin k) K => Lo.Len x.1 π c n := fun c hc =>
  ⟨hc.1, fun h hh => ⟨⟨int_mul (int_K hh) hc.1, by rw [Units.val_mul, det_mul, map_mul, K_det hh, one_mul, hc.2]⟩,
    ⟨int_mul hc.1 (int_K hh), by rw [Units.val_mul, det_mul, map_mul, K_det hh, mul_one, hc.2]⟩⟩⟩
theorem QT_biinvariant (π : Kˣ) (n : ℕ) : BiK x (HasLengthAndIntegralScaledInverse (k := k) x π n) := fun c hc =>
  ⟨hc.1.1, fun h hh => ⟨⟨((biinvariant_length π n c hc.1).2 h hh).1, by rw [_root_.mul_inv_rev, ← mul_assoc]; exact int_mul hc.2 (int_K (inv_mem hh))⟩,
    ⟨((biinvariant_length π n c hc.1).2 h hh).2, by
      rw [_root_.mul_inv_rev, ← mul_assoc, show Lo.pw π 1 * h⁻¹ = h⁻¹ * Lo.pw π 1 from pw_const_mul_comm π 1 _, mul_assoc]; exact int_mul (int_K (inv_mem hh)) hc.2⟩⟩⟩
theorem le_rank_of_QT (π : Kˣ) (hπ : x.1.valuation π < 1) {n : ℕ} {c : GL (Fin k) K} (hc : HasLengthAndIntegralScaledInverse x π n c) : n ≤ k := by
  have h1 := int_det hc.2
  have h0 : 0 < x.1.valuation π := by simp [zero_lt_iff]
  have h3 : x.1.valuation (Lo.pw π 1 * c⁻¹).val.det * x.1.valuation π ^ n = x.1.valuation π ^ k := by
    rw [← hc.1.2, ← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel_right]; simp [Lo.pw]
  rw [← pow_le_pow_iff_right_of_lt_one₀ h0 hπ, ← h3]
  exact mul_le_of_le_one_left' h1
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
