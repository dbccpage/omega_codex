import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TwoSides
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
def J0 (hF : F.IsAdmissibleAdditiveCharacterFrame) (k : ℕ) : Subgroup (Fam ka K k) where
  carrier := {u | (∀ V, u V ∈ Kx k V) ∧ Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u F.v)}
  one_mem' := ⟨fun _ => one_mem _, (IwahoriSubgroup₇ (unV hF _) k).one_mem⟩
  mul_mem' a b := ⟨fun V => mul_mem (a.1 V) (b.1 V), (IwahoriSubgroup₇ (unV hF _) k).mul_mem a.2 b.2⟩
  inv_mem' a := ⟨fun V => inv_mem (a.1 V), (IwahoriSubgroup₇ (unV hF _) k).inv_mem a.2⟩
theorem ell_one {π : Kˣ} : ell π (1 : GL (Fin (k + 1)) K) = 0 := by simp [ell, sd_one]
theorem single_J0 (hF : F.IsAdmissibleAdditiveCharacterFrame) {V} (hV : V ≠ F.v) {u} (hu : u ∈ Kx k V) : Pi.mulSingle V u ∈ J0 hF k :=
  ⟨single_K hu, by rw [Pi.mulSingle_eq_of_ne hV.symm]; exact (IwahoriSubgroup₇ (unV hF _) k).one_mem⟩
theorem lvl_nonneg : 0 ≤ lvl F x := add_nonneg (Finsupp.single_nonneg.2 (by norm_num)) (Finsupp.single_nonneg.2 (by norm_num))
theorem lvl_J0 (hF : F.IsAdmissibleAdditiveCharacterFrame) (g1 : B2.G1) (hx : x ∉ F.T) {h : Fam ka K (k + 1)} (hh : IsInPrincipalCongruenceLevel (lvl F x) h) :
    h ∈ J0 hF _ ∧ rm x (h x) = 1 ∧ F.ps F.v (-ell (F.pi F.v) (h F.v)) = 1 := by
  have xv := (ne_and_notMem_of_notMem_places hx).1
  have l1 : lvl F x F.v = 2 := by simp [lvl, xv]
  have l2 : lvl F x x = 1 := by simp [lvl, xv]
  have hv := hh F.v
  have hx' := hh x
  rw [l1] at hv; rw [l2] at hx'
  refine ⟨⟨fun V => (hh V).1, fun a b => dv_sub_one_of_cong (hF.2.1 _) (by split_ifs <;> norm_num) hv a b⟩, ?_, (frame_v hF g1).2.2.2.2.1 _ (neg_mem (add_mem ?_ ?_))⟩
  · rw [← residueMatrix_one₂]; ext a b
    refine (red_eq (unV hF x) ((mem_Kg_iff_integral_and_inv_integral.1 hx'.1).1 a b) ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 a b)).2 ?_
    simpa [Lo.IsDivisibleByUniformizerPow] using dv_sub_one_of_cong (hF.2.1 _) le_rfl hx' a b
  · rw [sd_eq, Finset.sum_div]
    exact sum_mem fun i _ => by simpa only [Lo.IsDivisibleByUniformizerPow, zpow_one] using dv_sub_one_of_cong (hF.2.1 _) (m := 1) (by norm_num) hv _ _
  · simpa only [Lo.IsDivisibleByUniformizerPow, zpow_ofNat] using dv_sub_one_of_cong (hF.2.1 _) le_rfl hv _ _
theorem npl {T : Finset (P ka K)} {V : P ka K} (h : V ∉ T) : V.1 ∉ pl T := fun ⟨_, hz, e⟩ => h (Subtype.ext e ▸ hz)
theorem neg_K : (-1 : GL (Fin k) K) ∈ Kx k x ∧ rm x (-1 : GL (Fin k) K) = -1 := by
  have h : Lo.Int x.1 (1 : GL (Fin k) K) := (mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1
  have : Lo.Int x.1 (-1 : GL (Fin k) K) := fun a b => neg_mem (h a b)
  exact ⟨mem_Kg_iff_integral_and_inv_integral.2 ⟨this, by rwa [inv_neg, inv_one]⟩, by rw [← residueMatrix_one₂]; ext a b; exact red_neg (h a b)⟩
variable (F) in
def IsResidueVectorWhittakerFunction (φ W : ResidueVectorForm Om x k) : Prop := ∀ ξ, IsWhittakerFunction₂ F.om F.ψ⁻¹ (fun g => φ g ξ) fun g => W g ξ
def TransformsByLevelCharacter₂ (hF : F.IsAdmissibleAdditiveCharacterFrame) (W : ResidueVectorForm Om x k) : Prop := ∀ g, IsAdelicFamily g → ∀ u ∈ J0 hF (k + 1), ∀ ξ, W (g * u) ξ = F.ps F.v (-ell (F.pi F.v) (u F.v)) * W g (rm x (u x) *ᵥ ξ)
section
variable {A : Sat ka K Om}
theorem q_tr {W : Fam ka K (k + 1) → Om} (h : Q F x A W) (u) : Q F x A fun g => W (g * Pi.mulSingle x u) :=
  ⟨fun n g hn hg => by simp only [mul_assoc]; exact h.1 _ _ hn (ad_mul hg (ad_single _ _)), fun V hV s hs g μ hg e => by
    have : V ≠ x := fun e => hV (e ▸ Finset.mem_insert_self _ _)
    dsimp only
    rw [mul_assoc g, (Pi.mulSingle_commute this _ _).eq, ← mul_assoc, h.2 V hV s hs _ μ (ad_mul hg (ad_single _ _)) (by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne this, mul_one, e])]⟩
theorem fourierTransform_mem_of_forall_mem {W : ResidueVectorForm Om x k} (h : ∀ ξ, Q F x A fun g => W g ξ) (s y) : Q F x A fun g => FT F x s W g y :=
  ⟨fun n g hn hg => by
    simp only [FT, mul_finsum]; exact finsum_congr fun ξ => by rw [show W (n * g) ξ = _ from (h ξ).1 n g hn hg]; ring,
  fun V hV s hs g μ hg e => by
    simp only [FT, mul_finsum]; exact finsum_congr fun ξ => by rw [show W (g * _) ξ = _ from (h ξ).2 V hV s hs g μ hg e]; ring⟩
theorem residueVectorTransform_mem_of_forall_mem (ch : Lo.Chain) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {W : ResidueVectorForm Om x k} (e : IsMulVecEquivariant W) (h0 : ∀ g, W g 0 = 0) (h : ∀ ξ, Q F x A fun g => W g ξ) (y) :
    Q F x A fun g => ResidueVectorTransform F x W g y := by
  by_cases hy : y = 0
  · simp only [hy, (residueVectorTransform_vecMul_residueMatrix_inv ch fr e h0 _).1]; exact ⟨by simp, by simp⟩
  · obtain ⟨u, hu, rfl⟩ := trans_row hy (Fin.last k)
    simp only [(residueVectorTransform_vecMul_residueMatrix_inv ch fr e h0 _).2 u hu]; exact q_tr (h _) _
end
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hF : F.IsAdmissibleAdditiveCharacterFrame)
include kf
theorem kWU : WhittakerFunctionUniqueness₂ := kf.2.2.2.2.2.2.2.2.2.2.2.2.1
include hF
theorem whittaker_eq_of_isWhittakerFunction {φ W : Fam ka K (k + 1) → Om} (h : IsWhittakerFunction₂ F.om F.ψ⁻¹ φ W) : wh F φ = W := by
  have e : ∃ W, IsWhittakerFunction₂ F.om F.ψ⁻¹ φ W := ⟨W, h⟩
  rw [wh, dif_pos e]; exact isWh_unique (kWU kf) (fr_neg hF) h e.choose_spec
theorem fin_res (x : P ka K) : Finite (Lo.κ x.1) := (frame hF (kG1 kf) x).2.choose_spec.1.1
theorem residueWhittakerPair_fourierTransform {φ W : ResidueVectorForm Om x k} (h : IsResidueVectorWhittakerFunction F φ W) (s) : IsResidueVectorWhittakerFunction F (FT F x s φ) (FT F x s W) := fun y => by
  have := fin_res kf hF x
  have := Fintype.ofFinite (Fin (k + 1) → Lo.κ x.1)
  simp only [FT, finsum_eq_sum_of_fintype]
  exact isWhittakerFunction_finset_sum (kWU kf) (fr_neg hF) _ fun ξ => isWhittakerFunction_const_mul (kWU kf) (fr_neg hF) (h ξ) _
theorem isResidueVectorWhittakerFunction_power_sum {R : ℕ → ResidueVectorForm Om x k → ResidueVectorForm Om x k} (hR : ∀ i φ W, IsResidueVectorWhittakerFunction F φ W → IsResidueVectorWhittakerFunction F (R i φ) (R i W)) {φ W : ResidueVectorForm Om x k} (h : IsResidueVectorWhittakerFunction F φ W) (l : List Om) :
    ∀ n, IsResidueVectorWhittakerFunction F (OperatorProductCoeff R l n φ) (OperatorProductCoeff R l n W) := by
  induction l with
  | nil => intro n; unfold OperatorProductCoeff; split_ifs; exacts [h, fun _ => isWhittakerFunction_zero_zero]
  | cons y l ih =>
    intro n ξ; unfold OperatorProductCoeff
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact isWhittakerFunction_finset_sum (kWU kf) (fr_neg hF) _ fun i => isWhittakerFunction_const_mul (kWU kf) (fr_neg hF) (hR _ _ _ (ih _) ξ) _
include kl in
theorem rw_R (i : ℕ) (φ W : ResidueVectorForm Om x k) (h : IsResidueVectorWhittakerFunction F φ W) : IsResidueVectorWhittakerFunction F (ResidueVectorHeckeSum F x i φ) (ResidueVectorHeckeSum F x i W) ∧ IsResidueVectorWhittakerFunction F (ResidueFormHeckeOperator F x i φ) (ResidueFormHeckeOperator F x i W) := by
  obtain ⟨a, b⟩ := finite_cosets_length_and_inv_length (k := k + 1) kl.2.1 (frame hF (kG1 kf) x).2.choose_spec.1 i
  exact ⟨fun _ => isWh_finsum (kWU kf) (fr_neg hF) a fun c => isWhittakerFunction_translate (kWU kf) (fr_neg hF) (h _) (ad_single _ _),
    fun _ => isWh_finsum (kWU kf) (fr_neg hF) b fun c => isWhittakerFunction_translate (kWU kf) (fr_neg hF) (h _) (ad_single _ _)⟩
theorem residueWhittakerPair_residueVectorTransform (ch : Lo.Chain) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {φ W : ResidueVectorForm Om x k} (e : IsMulVecEquivariant φ) (h0 : ∀ g, φ g 0 = 0) (e' : IsMulVecEquivariant W) (h0' : ∀ g, W g 0 = 0) (h : IsResidueVectorWhittakerFunction F φ W) :
    IsResidueVectorWhittakerFunction F (ResidueVectorTransform F x φ) (ResidueVectorTransform F x W) := fun y => by
  by_cases hy : y = 0
  · simp only [hy, (residueVectorTransform_vecMul_residueMatrix_inv ch fr e h0 _).1, (residueVectorTransform_vecMul_residueMatrix_inv ch fr e' h0' _).1]; exact isWhittakerFunction_zero_zero
  · obtain ⟨u, hu, rfl⟩ := trans_row hy (Fin.last k)
    simp only [(residueVectorTransform_vecMul_residueMatrix_inv ch fr e h0 _).2 u hu, (residueVectorTransform_vecMul_residueMatrix_inv ch fr e' h0' _).2 u hu]; exact isWhittakerFunction_translate (kWU kf) (fr_neg hF) (h _) (ad_single _ _)
variable (hx : x ∉ F.T) {A η} {φ : ResidueVectorForm Om x k} (hd : ∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) (hE : IsMulVecEquivariant φ)
include hx hd hE
omit kf in
theorem transformsByLevelCharacter_of_datum : TransformsByLevelCharacter₂ hF φ := fun g hg u hu ξ => by
  have xv := (ne_and_notMem_of_notMem_places hx).1
  let u' : Fam ka K (k + 1) := fun V => if V ∈ ({F.v, x} : Finset _) then 1 else u V
  have e : u = u' * Pi.mulSingle F.v (u F.v) * Pi.mulSingle x (u x) := funext fun V => by
    by_cases h1 : V = F.v
    · subst h1; simp [u', xv.symm]
    · by_cases h2 : V = x
      · subst h2; simp [u', xv]
      · simp [u', h1, h2]
  have e1 : ∀ ξ, φ (g * u') ξ = φ g ξ := fun ξ => by
    rcases (hd ξ).2.1 with z | ⟨N, c, -, z⟩
    · exact (congrFun z _).trans (congrFun z g).symm
    · refine c.2.2.1 g u' hg fun V => ?_
      simp only [u']; split_ifs with hV
      exacts [cong_one _ _, (z V (npl hV)).1 ▸ cong_zero (hu.1 V)]
  have e2 := (hd (rm x (u x) *ᵥ ξ)).2.2.1 (g * u') _ hu.2
  change φ _ _ * F.ps F.v (ell _ _) = φ _ _ at e2
  rw [← e1, ← e2, mul_left_comm, ps_neg, mul_one, ← hE _ _ (hu.1 x), mul_assoc g, mul_assoc g, ← e]
theorem dat_c0 (ξ) : IsCuspFormWithoutCentralCharacter (lvl F x) fun g => φ g ξ := by
  rcases (hd ξ).2.1 with z | ⟨N, c, -, -⟩
  · rw [z]; exact ⟨lvl_nonneg, by simp, by simp, by simp⟩
  · refine ⟨lvl_nonneg, c.2.1, fun g h hg hh => ?_, c.2.2.2.2⟩
    obtain ⟨a, b, c⟩ := lvl_J0 hF (kG1 kf) hx hh
    simp only [transformsByLevelCharacter_of_datum hF hx hd hE g hg h a, b, c, one_mul, one_mulVec]
omit hx hE in
theorem dat_A (h0 : φ ≠ 0) : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V := fun V hV => by
  obtain ⟨ξ, h⟩ : ∃ ξ, (fun g => φ g ξ) ≠ 0 := by
    by_contra e; push Not at e; exact h0 (funext fun g => funext fun ξ => congrFun (e ξ) g)
  obtain ⟨N, c, n, z⟩ := (hd ξ).2.1.resolve_left h
  obtain ⟨z1, z2⟩ := z V (npl (by simp [AdditiveCharacterFrame.T] at hV ⊢; tauto))
  have tw : CuspFormTwistsAndAdjoints := kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have g0 := (kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 1) hF.1).2.1
  exact ⟨z2.1, ((tw ka K Om _ _ _ _ (k + 1) hF.1 F.sq N _ 0 V _ hF.2.2.2.2.2.2.2.1
    ⟨c.1, fun g hg γ _ h hh => (c.2.2.1 _ h (ad_mul (g0 γ).1 hg) hh).trans (c.2.1 g hg γ)⟩ z1 z2).2.1 _ n z2).2⟩
include kl in
theorem exists_W (h0 : φ ≠ 0) : ∃ W : ResidueVectorForm Om x k, IsResidueVectorWhittakerFunction F φ W ∧ (∀ ξ, Q F x A fun g => W g ξ) ∧ TransformsByLevelCharacter₂ hF W ∧ IsMulVecEquivariant W ∧ (∀ b, IsFrameShiftElement F b → IsAdelicFamily b → ∀ g ξ, W (g * b) ξ = η * W g ξ) ∧
    (∀ g ξ, W (g * Pi.mulSingle F.v (-1)) ξ = W g (-ξ)) ∧ ∀ ξ, (∀ g, φ g ξ = 0) → ∀ g, W g ξ = 0 := by
  have fo : Four := kf.2.2.2.2.2.2.2.2.2.2.2.1
  choose W hW using fun ξ => (fo ka K Om _ _ _ _ k (fr_neg hF) _ _ (dat_c0 kf hF hx hd hE ξ)).exists
  have tj := transformsByLevelCharacter_of_datum hF hx hd hE
  have tj' : TransformsByLevelCharacter₂ hF fun g ξ => W ξ g := fun g _ u hu ξ => whittaker_translate_eq_mul (kWU kf) (fr_neg hF) (hW _) (hW _) (ad_K hu.1) (fun g hg => tj g hg u hu ξ) g
  refine ⟨fun g ξ => W ξ g, hW, fun ξ => ⟨(hW ξ).1, fun V hV s hs g μ hg e => ?_⟩, tj', fun g u hu ξ => ?_,
    fun b hb ha g ξ => whittaker_translate_eq_mul (kWU kf) (fr_neg hF) (hW _) (hW _) ha (fun g _ => (hd ξ).2.2.2 b g hb) g, fun g ξ => ?_,
    fun ξ h => congrFun ((kWU kf ka K Om _ _ _ _ k (fr_neg hF) _ _ 0 0 (hW ξ)).1 fun g _ => h g)⟩
  · have hA := dat_A kf hF hd h0 V hV
    have hT : V ∉ F.T := fun h => hV (Finset.mem_insert_of_mem h)
    have hVx : x ≠ V := fun e => hV (e ▸ Finset.mem_insert_self _ _)
    have ei : EigAt F.sq (fun g => φ g ξ) V (A V) := by
      rcases (hd ξ).2.1 with z | ⟨N, -, -, z⟩
      · rw [z]; exact ⟨hA.1, by simp⟩
      · exact (z V (npl (by simp [AdditiveCharacterFrame.T] at hV ⊢; tauto))).2
    obtain ⟨a', ψ, b, c⟩ := frame hF (kG1 kf) V
    rw [K0_eq F (ne_and_notMem_of_notMem_places hT).2] at c
    exact whittaker_shintani_formula (kZT kf) kl.2.2.1 kl.2.2.2.2.2.2.2.2.2.1 (eigAt_whittaker_of_eigAt (kWU kf) (fr_neg hF) (hW ξ) (hF.2.1 V) (fun n => (finite_cosets_length_and_inv_length kl.2.1 b n).1) ei) hA.2 (hF.2.1 V) (fr_inv b) a'
      (χ := fun y => F.ps V (-y)) (e := F.D V) (fun y => by rw [AddChar.inv_apply, c, neg_div])
      (fun n g hn hg => by rw [(hW ξ).1 _ _ (up_single V hn) hg, unipotentCharacter_mulSingle, ps_inv])
      (fun g hg u hu => by simpa [(ne_and_notMem_of_notMem_places hT).1.symm, hVx, ell_one, ps_zero, residueMatrix_one₂] using tj' g hg _ (single_J0 hF (ne_and_notMem_of_notMem_places hT).1 hu) ξ)
      hs hg (e.trans (congrArg _ (funext (a0_off hT)))) μ
  · exact (whittaker_translate_eq_mul (kWU kf) (fr_neg hF) (hW _) (hW _) (ad_single _ _) (c := 1) (fun g _ => by rw [one_mul]; exact hE g u hu ξ) g).trans (one_mul _)
  · refine (whittaker_translate_eq_mul (kWU kf) (fr_neg hF) (hW _) (hW _) (ad_single _ _) (c := 1) (fun g hg => ?_) g).trans (one_mul _)
    let u : Fam ka K (k + 1) := fun V => if V = F.v then 1 else -1
    have hu : u ∈ J0 hF _ := ⟨fun V => by simp only [u]; split_ifs; exacts [one_mem _, neg_K.1], by simp only [u, if_pos]; exact (IwahoriSubgroup₇ (unV hF _) _).one_mem⟩
    have e : cst (-1 : GL (Fin (k + 1)) K) * (g * Pi.mulSingle F.v (-1)) = g * u := funext fun V => by
      by_cases h : V = F.v
      · subst h; simp [cst, u]
      · simp [cst, u, h]
    have := (dat_c0 kf hF hx hd hE ξ).2.1 _ (ad_mul hg (ad_single F.v (-1))) (-1)
    dsimp only at this ⊢
    rw [← this, e, tj g hg u hu]
    simp [u, (ne_and_notMem_of_notMem_places hx).1, ell_one, ps_zero, neg_K.2, neg_mulVec]
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
