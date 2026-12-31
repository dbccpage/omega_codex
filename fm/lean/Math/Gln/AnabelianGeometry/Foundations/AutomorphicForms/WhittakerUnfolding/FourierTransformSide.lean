import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Unfolding
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.HeckeAverages
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2 DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
def FourierSideEigenvalueCondition (hF : F.IsAdmissibleAdditiveCharacterFrame) (κ : Fam ka K (k + 1) → Om) (cV : Om) : Prop := ∀ (d : ℤ) (f : Fam ka K (k + 1) → Om), HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) f → (∀ n g, Up n → f (n * g) = f g) →
  (∀ g, f g ≠ 0 → IsAdelicFamily g ∧ IsDeg g d ∧ κ g ≠ 0) →
    {a | hd a (k + 1) = d ∧ f (tp F.pi a) ≠ 0}.Finite ∧ ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) f = cV * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * f (tp F.pi a)
theorem ex_ne {I : Sort _} {f : I → Om} (h : ∑ᶠ i, f i ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra e; push Not at e; exact h (by simp [e])
theorem cut_ne {d} {f : Fam ka K k → Om} {g} (h : cut d f g ≠ 0) : IsAdelicFamily g ∧ IsDeg g d ∧ f g ≠ 0 := by
  unfold cut at h; split_ifs at h with e; exacts [⟨e.1, e.2, h⟩, (h rfl).elim]
theorem degreeCutoff_apply_torusPoint (hF : F.IsAdmissibleAdditiveCharacterFrame) {d} {a : Fin k → B.HDiv ka K} (ha : hd a k = d) (f : Fam ka K k → Om) : cut d f (tp F.pi a) = f (tp F.pi a) :=
  if_pos ⟨isAdelicFamily_tp_of_units _ _, ha ▸ isDeg_tp_hd hF.2.1 a⟩
theorem kap_smul {t : Fam ka K (k + 1)} {κ} (h : Kap F t κ) {C : Om} (hC : C ≠ 0) : Kap F t fun g => C * κ g := by
  simpa using kap_tr h (τ := 1) (fun _ _ => rfl) normalizesIwahoriCharacter_one hC
theorem sgn_facts (s : ℤˣ) : ((-((s : ℤ) : K) = 1 ∨ -((s : ℤ) : K) = -1) ∧ -((s : ℤ) : K) ∈ x.1 ∧ red x (-((s : ℤ) : K)) = -((s : ℤ) : Lo.κ x.1)) ∧
    -((s : ℤ) : Lo.κ x.1) * -((s : ℤ) : Lo.κ x.1) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [red_neg, red_one]
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (mx : Mx) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh) (hx : x ∉ F.T)
include mx h hx
theorem whittakerColumn_one {g} (hg : IsAdelicFamily g) (v) : WhittakerColumnTranslate x 1 Wh g v = F.ps x (((g x).val *ᵥ v) (Fin.last k)) * oU Wh g := by
  rw [← (col_up mx ((g x).val *ᵥ v)).2, oU, ← spherical_mulSingle_unipotent_mul h hx _ _ (col_up mx _).1 (ad_map (fun _ _ => up_K mx) hg)]
  refine congrArg Wh (funext fun V => ?_)
  by_cases e : V = x
  · subst e; simp only [Pi.mul_apply, Pi.mulSingle_eq_same, one_mul, ((mx K k).2.1 v).2.2]
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne e, one_mul, mul_one]
omit h hx in
theorem ad_dn_zD_mul {g : Fam ka K (k + 1)} (hg : IsAdelicFamily g) : IsAdelicFamily fun V => dn ((zD F k * g) V) := ad_map (fun _ _ => dn_K mx) (ad_mul (g := zD F k) (isAdelicFamily_tp_of_units _ _) hg)
omit hx in
theorem oV_mul_of_mem_Kx {g u} (hg : IsAdelicFamily g) (hu : ∀ V, u V ∈ Kx _ V) : oV F Wh (g * u) = oV F Wh g := by
  rw [oV, oV, ← h.2.2.1 _ _ (ad_dn_zD_mul mx hg) (KN_zero_iff_forall_mem_Kx.2 fun V => dn_K mx (hu V))]
  exact congrArg Wh (funext fun V => by simp only [Pi.mul_apply, ← dn_hom mx, mul_assoc])
variable {τ : Fam ka K (k + 1)} (t1 : ∀ V, V ≠ F.v → τ V = zD F k V)
include t1
omit hx in
theorem whittakerColumn_cyclicPermMatrix_zero {g} (hg : IsAdelicFamily g) : WhittakerColumnTranslate x (cy (k + 2) K) Wh (g * τ) 0 = oV F Wh g := by
  have : col (0 : Fin (k + 1) → K) = 1 := by simpa using ((mx K k).2.1 0).2.1 0
  rw [oV, ← h.2.2.1 _ (fun _ => cy (k + 2) K) (ad_dn_zD_mul mx hg) (KN_zero_iff_forall_mem_Kx.2 fun V => cyclicPermMatrix_mem_maximalCompact mx), WhittakerColumnTranslate, this, Pi.mulSingle_one]
  refine sph_congr h fun V hV => ?_
  rw [centralDivisorElement_mul_comm]; simp [dn, t1 V (ne_and_notMem_of_notMem_places hV).1]
include kf hF in
theorem whittakerColumn_single_last_eq_char_mul_prod (hD : F.D x = 0) {g} (hg : IsAdelicFamily g) {ε : K} (hε : ε = 1 ∨ ε = -1) :
    WhittakerColumnTranslate x (cy (k + 2) K) Wh (g * (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)))) (Pi.single (Fin.last k) (ε / F.pi x)) =
      F.ps x (ε * (g x)⁻¹.val (Fin.last k) 0 / F.pi x) * ((w x).prod * oV F Wh g) := by
  obtain ⟨n, u, hu, hn, e1, e2⟩ := cell mx (unV hF x) hε (g x)
  have a1 := ad_mul (ad_dn_zD_mul (F := F) mx hg) (ad_single x (Lo.pw (F.pi x) 1))
  rw [← e1, oV, ← sph_cen kf hF h hx (ad_dn_zD_mul mx hg), ← spherical_mulSingle_unipotent_mul h hx _ _ hn a1,
    ← h.2.2.1 _ (fun V => if V = x then u else cy (k + 2) K) (ad_mul (ad_single _ _) a1) (KN_zero_iff_forall_mem_Kx.2 fun V => by split_ifs with e; exacts [e ▸ hu, cyclicPermMatrix_mem_maximalCompact mx])]
  refine sph_congr h fun V hV => ?_
  rw [centralDivisorElement_mul_comm]
  by_cases e : V = x
  · subst e
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same, t1 V (ne_and_notMem_of_notMem_places hV).1, centralDivisorElement_apply_eq_one hD, one_mul, mul_one, if_true, e2]; simp only [mul_assoc]
  · simp [dn, t1 V (ne_and_notMem_of_notMem_places hV).1, e]
omit t1
variable (cc : LocalMatrixFunctionProperty) (hD : F.D x = 0) {κ : Fam ka K (k + 1) → Om} (hκ : Kap F (tp F.pi (a0 F k)) κ) {A : Sat ka K Om} (hA : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V)
  {W : ResidueVectorForm Om x k} (hQ : ∀ y, Q F x A fun g => W g y) (hE : IsMulVecEquivariant W) (d : ℤ) {B : Multiset Om} {cV : Om} (ev : FourierSideEigenvalueCondition hF κ cV)
include kf kl hw cc hD hκ hA hQ hE ev
theorem cl1 (hB : (A.mul w).IsPartialLFunction₄ (pl (insert x F.T)) B 0) (hf : HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F 1 Wh κ W ξ) g) :
    F.sq ^ (d - hd (a0 F k) (k + 1)) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F 1 Wh κ W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * oU Wh (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (d - hd (a0 F k) (k + 1) - m * x.deg) *
        OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList m (FT F x 1 W) (tp F.pi (a0 F k)) (Pi.single (Fin.last k) 1)) := by
  obtain ⟨e1, e2⟩ := ev d _ hf (fun n g hn => finsum_congr fun ξ => cut_up hn _ _ _ (Ph_left_mul_of_up mx h (Or.inl rfl) hκ hQ ξ n g hn)) fun g hg => by
    obtain ⟨ξ, e⟩ := ex_ne hg
    exact ⟨(cut_ne e).1, (cut_ne e).2.1, right_ne_zero_of_mul (left_ne_zero_of_mul (cut_ne e).2.2)⟩
  rw [e2, mul_left_comm, sideU kf kl mx hF hw h cc hx hD hκ hA (fourierTransform_mem_of_forall_mem hQ 1) d _ e1 hB (hE.ft 1) fun a ha => ?_]
  simp only [degreeCutoff_apply_torusPoint hF ha, WhittakerResidueColumnValue, whittakerColumn_one mx h hx (isAdelicFamily_tp_of_units _ _)]
  by_cases z : oU Wh (tp F.pi a) = 0
  · simp [z]
  · have i1 := last_row_integral_of_oU_ne_zero kf kl mx hF hw h hx hD z
    rw [LastRowEvaluation, if_pos i1, Cv.FT, mul_finsum]
    refine finsum_congr fun ξ => ?_
    have := residueCharacter_red_eq_div_uniformizer hF (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD) (sum_mem fun j (_ : j ∈ Finset.univ) => mul_mem (i1 j) (lift_mem (ξ j)))
    simp only [red_dot i1 fun j => lift_mem (ξ j), red_lift, Finset.sum_div, mul_div_assoc] at this
    simp only [mulVec, dotProduct, Units.val_one, Int.cast_one, one_mul, this]; ring
variable (ta : IsAdelicFamily τ) {e : ℤ} (td : IsDeg τ e) (t2 : NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v)) {C η : Om} (hC : C ≠ 0) (hη : η ≠ 0) {s : ℤˣ}
  (tw : ∀ g ξ, W (g * τ) ξ = η * W g ((-((s : ℤ) : Lo.κ x.1)) • ξ)) (hκ' : Kap F (tp F.pi (a0 F k) * τ) fun g => C * κ (g * τ⁻¹)) (hB : (A.mul w).inv.IsPartialLFunction₄ (pl (insert x F.T)) B 0)
include ta td t1 t2 hC hη tw hκ' hB
theorem cl2 (h0 : ∀ ξ, ξ ≠ 0 → ∀ g, W g ξ = 0) (hf : HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) :
    F.sq ^ (hd (a0 F k) (k + 1) - (d - e)) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * (C * η * κ (tp F.pi (a0 F k))) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (hd (a0 F k) (k + 1) - (d - e) - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m W (tp F.pi (a0 F k)) (Pi.single 0 0)) := by
  have := hF.1.2.2.1
  obtain ⟨f1, f2⟩ := ms_comp_mul_right kf.1 τ (tau_J0 t1 t2) hf
  obtain ⟨e1, e2⟩ := ev (d - e) _ f1 (fun n g hn => finsum_congr fun ξ => by rw [mul_assoc]; exact cut_up hn _ _ _ (Ph_left_mul_of_up mx h (Or.inr rfl) hκ' hQ ξ n _ hn)) fun g hg => by
    obtain ⟨ξ, e⟩ := ex_ne hg
    rw [cut_mul ta td] at e
    exact ⟨(cut_ne e).1, (cut_ne e).2.1, by simpa using right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul (cut_ne e).2.2))⟩
  rw [← f2, e2, mul_left_comm, sideV kf kl mx hF hw h cc hx hD (kap_smul hκ (mul_ne_zero hC hη)) hA hQ (d - e) _ e1 hB hE 0 fun a ha => ?_]
  simp only [cut_mul ta td, degreeCutoff_apply_torusPoint hF ha]
  have := whittakerColumn_resLift_red_div (x := x) mx h (Or.inr rfl) hF (ad_mul (isAdelicFamily_tp_of_units F.pi a) ta) (v := 0) fun _ => zero_mem _
  simp only [Pi.zero_apply, red_zero, zero_div] at this
  rw [finsum_eq_single _ 0 fun ξ hξ => by rw [WhittakerResidueColumnValue, h0 ξ hξ, mul_zero], WhittakerResidueColumnValue, tw, smul_zero, mul_inv_cancel_right]
  simp only [Pi.zero_apply]
  rw [this.trans (whittakerColumn_cyclicPermMatrix_zero mx h t1 (isAdelicFamily_tp_of_units _ _))]
  by_cases z : oV F Wh (tp F.pi a) = 0
  · simp [z]
  · rw [InverseFirstColumnEvaluation, if_pos (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z)]
    simp only [mul_zero, ← Pi.zero_def]; ring
theorem cl3 (tj : TransformsByLevelCharacter₂ hF W) (h0 : ∀ g, W g 0 = 0) (hf : ∀ ξ, HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (AdelicCongruenceSubgroup _ (lvl F x)) (cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ))) :
    F.sq ^ (hd (a0 F k) (k + 1) - (d - (e + (k + 2) * x.deg))) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * (C * η * (w x).prod * κ (tp F.pi (a0 F k))) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (hd (a0 F k) (k + 1) - (d - (e + (k + 2) * x.deg)) - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m (FT F x (-1) (ResidueVectorTransform F x W)) (tp F.pi (a0 F k) * Pi.mulSingle x (Lo.pw (F.pi x) 1)) (Pi.single 0 ((s : ℤ) : Lo.κ x.1))) := by
  have := hF.1.2.2.1
  have xv := (ne_and_notMem_of_notMem_places hx).1
  have fr := frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD
  have ch : Lo.Chain := kl.2.2.2.2.2.1
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := sgn_facts (x := x) s
  have s5 := left_ne_zero_of_mul_eq_one s4
  obtain ⟨j1, j2, -, j4, -⟩ := JN_J0_inclusions_and_relIndex (k := k) kf hF hx
  have pj := Ph_right_mul_of_mem_J0 mx h (Or.inr rfl) hκ' tj
  have pn := Ph_left_mul_of_up mx h (Or.inr rfl) hκ' hQ
  have p0 : ∀ g, WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W 0 g = 0 := fun g => by rw [WhittakerResidueColumnValue, h0, mul_zero]
  have cz : ∀ g : Fam ka K (k + 1), Pi.mulSingle x (Lo.pw (F.pi x) 1) * g = g * Pi.mulSingle x (Lo.pw (F.pi x) 1) := fun g => by
    rw [single_conj g, show g x * Lo.pw (F.pi x) 1 = _ from (pw_const_mul_eq_mul_pw_const 1 _).symm, mul_inv_cancel_right]; rfl
  have tx : τ x = 1 := (t1 x xv).trans (centralDivisorElement_apply_eq_one hD)
  have ev1 : ∀ g, IsAdelicFamily g → WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))) (g * (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)))) =
      C * η * (w x).prod * κ g * oV F Wh g * (F.ps x (-((s : ℤ) : K) * (g x)⁻¹.val (Fin.last k) 0 / F.pi x) *
        W (g * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))) (Pi.single (Fin.last k) 1)) := fun g hg => by
    have a := whittakerColumn_resLift_red_div (x := x) mx h (Or.inr rfl) hF (ad_mul hg (ad_mul ta (ad_single x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))))) (v := Pi.single (Fin.last k) (-((s : ℤ) : K))) fun i => by
      rw [Pi.single_apply]; split_ifs; exacts [s2, zero_mem _]
    have b : ∀ i, red x ((Pi.single (Fin.last k) (-((s : ℤ) : K)) : Fin (k + 1) → K) i) = (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1)) : Fin (k + 1) → _) i := fun i => by
      rw [Pi.single_apply, Pi.single_apply]; split_ifs; exacts [s3, red_zero]
    have c : (fun i => (Pi.single (Fin.last k) (-((s : ℤ) : K)) : Fin (k + 1) → K) i / F.pi x) = Pi.single (Fin.last k) (-((s : ℤ) : K) / F.pi x) := funext fun i => by
      rw [Pi.single_apply, Pi.single_apply]; split_ifs; exacts [rfl, zero_div _]
    simp only [b, c] at a
    rw [WhittakerResidueColumnValue, a, whittakerColumn_single_last_eq_char_mul_prod kf mx hF h hx t1 hD hg s1, single_comm tx, ← mul_assoc g, tw, mul_inv_cancel_right, ← Pi.single_smul, smul_eq_mul, s4,
      kap_congr hκ (g' := g) fun z hz => by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : z = x => hx (e ▸ hz)), mul_one]]
    ring
  generalize WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W = Φ at *
  have la : AdelicCongruenceSubgroup (k + 1) (lvl F x) ≤ MulVecStabilizerSubgroup hF (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))) := fun u hu => ⟨j2 hu, by rw [(lvl_J0 hF (kG1 kf) hx ((j1 u).1 hu)).2.1, one_mulVec]⟩
  have lb : AdelicCongruenceSubgroup (k + 1) (lvl F x) ≤ VecMulStabilizerSubgroup (x := x) hF (Pi.single (Fin.last k) 1) := fun u hu => ⟨j2 hu, by rw [(lvl_J0 hF (kG1 kf) hx ((j1 u).1 hu)).2.1, vecMul_one]⟩
  have ra : ∀ ξ, MulVecStabilizerSubgroup (x := x) hF ξ ≤ J0 hF (k + 1) := fun _ _ h => h.1
  have rb : ∀ ξ, VecMulStabilizerSubgroup (x := x) hF ξ ≤ J0 hF (k + 1) := fun _ _ h => h.1
  have fa := (ms_eq_ix_mul_ms kf.1 kf.2.2.1 la (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_right (ra _) z)) (hf (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))))
    fun g u hu => cut_J hu.1 d g fun hg => by rw [pj _ g hg u hu.1, hu.2]).1
  have ma := ((kf.2.2.1 _ Om _ (J0 hF _) _ (ra _) (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_left la z)) _).2 fa).2
  rw [show hk _ _ _ = _ from funext fun g => hk_Ja_eq_finsum xv (Fin.last k) s5 _ g (fun ξ => cut d (Φ ξ) g) (by simp [cut, p0]) fun u hu => cut_J hu d g fun hg => pj _ g hg u hu] at ma
  obtain ⟨fb, mb⟩ := ms_comp_mul_right kf.1 _ (jab xv t1 t2 (Fin.last k) s5) fa
  obtain ⟨f1, f2⟩ := (kf.2.2.1 _ Om _ (J0 hF _) _ (rb _) (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_left lb z)) _).2 fb
  have sa := ad_mul ta (ad_single x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)))
  have sd : IsDeg (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))) (e + (k + 2) * x.deg) := by
    have := isDeg_tp_hd hF.2.1 (sg x (Pi.single (Fin.last k) 1 + 1))
    rw [tp_sg_eq_mulSingle, hd_sg_eq_sum_mul_deg] at this
    refine deg_mul td (by convert this using 2; simp [Finset.sum_add_distrib]; ring)
  have kj : ∀ g, ∀ u ∈ J0 hF (k + 1), κ (g * u) = F.ps F.v (ell (F.pi F.v) (u F.v)) * κ g := fun g u hu => hκ.2.2.2.1 _ _ (fun z _ => hu.1 z) hu.2
  obtain ⟨e1, e2⟩ := ev (d - (e + (k + 2) * x.deg)) _ f1 (fun n g hn => finsum_congr fun c => finsum_congr fun _ => by
      simp only [mul_assoc n]; exact cut_up hn _ _ _ (pn _ n _ hn)) fun g hg => by
    obtain ⟨c, e⟩ := ex_ne hg
    obtain ⟨hc, e⟩ := ex_ne e
    dsimp only at e
    rw [cut_mul sa sd, cut_mul (ad_K hc.1) (deg_K hc.1), sub_zero] at e
    obtain ⟨a, b, e⟩ := cut_ne e
    refine ⟨a, b, fun z => e ?_⟩
    rw [ev1 _ (ad_mul a (ad_K hc.1)), kj g _ hc, z]; simp
  have jp := eqP_JJ_of_eqM ch fr hE h0
  have hQ' : ∀ y, Q F x A fun g => FT F x (-1) (ResidueVectorTransform F x W) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) y := fun y =>
    q_tr (W := fun g => FT F x (-1) (ResidueVectorTransform F x W) g y) (fourierTransform_mem_of_forall_mem (residueVectorTransform_mem_of_forall_mem ch fr hE h0 hQ) (-1) y) (Lo.pw (F.pi x) 1)
  have hE' : IsMulVecEquivariant fun g => FT F x (-1) (ResidueVectorTransform F x W) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) := fun g u hu ξ => by
    beta_reduce; rw [mul_assoc g, ← cz (Pi.mulSingle x u), ← mul_assoc g, jp.ft (-1) _ u hu]
  have hk2 := kap_smul hκ (mul_ne_zero (mul_ne_zero hC hη) (Multiset.prod_ne_zero (weightsAdmissible hw hx).2))
  have E := ma.trans (mb.symm.trans (f2.symm.trans e2))
  generalize hf' : hk (Om := Om) (VecMulStabilizerSubgroup (x := x) hF (Pi.single (Fin.last k) 1)) _ _ = f' at E e1
  simp only [← Pw_Rm_central_translate _ cz]
  have S := fun (f : ResidueVectorForm Om x k) (hE' : IsMulVecEquivariant f) (hQ' : ∀ y, Q F x A fun g => f g y) => sideV kf kl mx hF hw h cc hx hD hk2 hA
    hQ' _ (fun a => f' (tp F.pi a)) e1 hB hE' ((s : ℤ) : Lo.κ x.1)
  rw [E, mul_left_comm _ cV, S _ hE' hQ' fun a ha => ?_]
  beta_reduce
  have ga := isAdelicFamily_tp_of_units F.pi a
  rw [← hf', hk_Jb_of_row_vector_function xv _ _ _ (fun y => C * η * (w x).prod * κ (tp F.pi a) * oV F Wh (tp F.pi a) * (residueAdditiveCharacter F x ((((-1 : ℤˣ) : ℤ) : Lo.κ x.1) *
    ((fun j => red x ((tp F.pi a x)⁻¹.val j 0) * ((s : ℤ) : Lo.κ x.1)) ⬝ᵥ y)) * ResidueVectorTransform F x W (tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1)) y))
    (by simp only [(residueVectorTransform_vecMul_residueMatrix_inv ch fr hE h0 _).1, mul_zero]) fun u hu => ?_, ← mul_finsum]
  · by_cases z : oV F Wh (tp F.pi a) = 0
    · simp [z]
    · rw [InverseFirstColumnEvaluation, if_pos (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z)]; rfl
  · rw [cut_mul sa sd, cut_mul (ad_K hu.1) (deg_K hu.1), sub_zero, degreeCutoff_apply_torusPoint hF ha, ev1 _ (ad_mul ga (ad_K hu.1)), oV_mul_of_mem_Kx mx h ga hu.1, (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE h0 _).2 _ (hu.1 x), kj _ _ hu]
    by_cases z : oV F Wh (tp F.pi a) = 0
    · simp [z]
    obtain ⟨c1, c2⟩ := col_mul (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z) (mem_Kg_iff_integral_and_inv_integral.1 (hu.1 x)).2 ((s : ℤ) : Lo.κ x.1)
    have hu' := mul_mem (inv_mem (single_J0 hF xv (hu.1 x))) hu
    have t := tj _ (ad_mul (ad_mul ga (ad_single x (Lo.pw (F.pi x) 1))) (ad_single x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1)))) _ hu' (Pi.single (Fin.last k) 1)
    have q : tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1) * Pi.mulSingle x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1)) * ((Pi.mulSingle x (u x))⁻¹ * u) =
        tp F.pi a * u * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)) := funext fun V => by
      by_cases e : V = x
      · subst e
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_mul_cancel, mul_one, uniformizerDiagonal_add, mul_assoc]
        rw [show Lo.pw (F.pi V) 1 * _ = _ from pw_const_mul_eq_mul_pw_const 1 _, mul_assoc]; rfl
      · simp [e]
    simp only [q, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_mul_cancel, residueMatrix_one₂, one_mulVec, Pi.mulSingle_eq_of_ne xv.symm, inv_one, one_mul] at t
    have r := red_dot (k := 1) (fun _ => s2) fun _ => c1 (Fin.last k)
    simp only [Fin.sum_univ_one, s3] at r
    rw [t, Pi.mul_apply, ← residueCharacter_red_eq_div_uniformizer hF fr (mul_mem s2 (c1 _)), r, dotProduct_comm, ← dotProduct_mulVec, ← c2, single_dotProduct]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul, mul_comm ((s : ℤ) : Lo.κ x.1)]
    linear_combination (C * η * (w x).prod * κ (tp F.pi a) * oV F Wh (tp F.pi a) * residueAdditiveCharacter F x (-(red x ((tp F.pi a x * u x)⁻¹.val (Fin.last k) 0) * ((s : ℤ) : Lo.κ x.1))) *
      W (tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1) * Pi.mulSingle x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1)) * ps_neg F F.v (ell (F.pi F.v) (u F.v))
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
