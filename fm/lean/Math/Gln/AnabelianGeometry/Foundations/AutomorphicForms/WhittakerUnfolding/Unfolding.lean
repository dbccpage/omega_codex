import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.WhittakerExistence
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2 DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
variable (x) in
def WhittakerColumnTranslate (s : GL (Fin (k + 2)) K) (Wh : Fam ka K (k + 2) → Om) (g : Fam ka K (k + 1)) (v : Fin (k + 1) → K) : Om :=
  Wh fun V => s * up (g V) * (Pi.mulSingle x (col v) : Fam ka K (k + 2)) V
variable (F) in
def WhittakerResidueColumnValue (s : GL (Fin (k + 2)) K) (Wh : Fam ka K (k + 2) → Om) (κ : Fam ka K (k + 1) → Om) (W : ResidueVectorForm Om x k) (ξ : Fin (k + 1) → Lo.κ x.1) (g : Fam ka K (k + 1)) : Om :=
  WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) * κ g * W g ξ
theorem unipotentCharacter_inv_mul_off_mul_on (n : Fam ka K (k + 1)) : psN F.om F.ψ⁻¹ n * (psN F.om F.ψ (off F n) * psN F.om F.ψ (on F n)) = 1 := by
  have : (fun V => Lo.sd (off F n V)) + (fun V => Lo.sd (on F n V)) = fun V => Lo.sd (n V) := funext fun V => by
    simp only [off, on, Pi.add_apply]; split_ifs <;> simp [sd_one]
  change F.ψ⁻¹ (F.om fun V => Lo.sd (n V)) * (F.ψ (F.om fun V => Lo.sd (off F n V)) * F.ψ (F.om fun V => Lo.sd (on F n V))) = 1
  rw [← AddChar.map_add_eq_mul, ← map_add, this, AddChar.inv_apply, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
section
variable (mx : Mx) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (h : Sph F w Wh) {s : GL (Fin (k + 2)) K} (hs : s = 1 ∨ s = cy (k + 2) K)
include mx hs
theorem s_K (V : P ka K) : s ∈ Kx _ V := by rcases hs with rfl | rfl; exacts [one_mem _, cyclicPermMatrix_mem_maximalCompact mx]
theorem isAdelicFamily_mul_up_mul_mulSingle_col {g : Fam ka K (k + 1)} (hg : IsAdelicFamily g) (v) : IsAdelicFamily fun V => s * up (g V) * (Pi.mulSingle x (col v) : Fam ka K (k + 2)) V :=
  ad_mul (ad_map (f := fun u => s * up u) (fun V _ hu => mul_mem (s_K mx hs V) (up_K mx hu)) hg) (ad_single _ _)
include h
theorem whittakerColumn_resLift_red_div (hF : F.IsAdmissibleAdditiveCharacterFrame) {g} (hg : IsAdelicFamily g) {v : Fin (k + 1) → K} (hv : ∀ i, v i ∈ x.1) :
    WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (red x (v i)) / F.pi x) = WhittakerColumnTranslate x s Wh g fun i => v i / F.pi x := by
  rw [WhittakerColumnTranslate, WhittakerColumnTranslate, ← sph_rk h x _ (isAdelicFamily_mul_up_mul_mulSingle_col mx hs hg fun i => v i / F.pi x) _ (col_K mx fun i => (red_eq (unV hF x) (lift_mem _) (hv i)).1 (red_lift _))]
  refine congrArg _ (funext fun V => ?_)
  rw [Pi.mul_apply, mul_assoc (s * _), ← Pi.mul_apply, ← Pi.mulSingle_mul, ← ((mx K k).2.1 _).2.1]
  congr 3; funext i; simp only [Pi.add_apply]; ring
theorem whittakerColumn_mul_maximalCompact {g u} (hg : IsAdelicFamily g) (hu : ∀ V, u V ∈ Kx _ V) (v) : WhittakerColumnTranslate x s Wh (g * u) v = WhittakerColumnTranslate x s Wh g ((u x).val *ᵥ v) := by
  rw [WhittakerColumnTranslate, WhittakerColumnTranslate, ← h.2.2.1 _ _ (isAdelicFamily_mul_up_mul_mulSingle_col mx hs hg _) (KN_zero_iff_forall_mem_Kx.2 fun V => up_K mx (hu V))]
  refine congrArg _ (funext fun V => ?_)
  by_cases e : V = x
  · subst e; simp only [Pi.mul_apply, Pi.mulSingle_eq_same, up_hom mx, mul_assoc, ((mx K k).2.1 v).2.2]
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne e, up_hom mx, mul_assoc, mul_one]
theorem whittakerColumn_unipotent_mul {g n} (hg : IsAdelicFamily g) (hn : Up n) (v) : WhittakerColumnTranslate x s Wh (n * g) v = psN F.om F.ψ (off F n) * WhittakerColumnTranslate x s Wh g v := by
  have e : ∀ V, Lo.Up (s * up (n V) * s⁻¹) ∧ Lo.sd (s * up (n V) * s⁻¹) = Lo.sd (n V) := fun V => by
    have := (mx K k).2.2.2 _ (hn.2 V)
    rcases hs with rfl | rfl
    · simpa using ⟨this.1, this.2.1⟩
    · exact this.2.2
  have := h.2.1 (fun V => s * up (n V) * s⁻¹) _ ⟨ad_map (f := fun u => s * up u * s⁻¹)
    (fun V _ hu => mul_mem (mul_mem (s_K mx hs V) (up_K mx hu)) (inv_mem (s_K mx hs V))) hn.1, fun V => (e V).1⟩ (isAdelicFamily_mul_up_mul_mulSingle_col (x := x) mx hs hg v)
  refine Eq.trans (congrArg Wh (funext fun V => by simp [up_hom mx, mul_assoc])) (this.trans (congrArg (· * _) (congrArg (fun y => F.ψ (F.om y)) (funext fun V => ?_))))
  change Lo.sd _ = Lo.sd _
  simp only [off]; split_ifs; exacts [sd_one.trans sd_one.symm, (e V).2]
theorem whittakerColumn_resLift_residueMatrix_mulVec (hF : F.IsAdmissibleAdditiveCharacterFrame) {g u} (hg : IsAdelicFamily g) (hu : ∀ V, u V ∈ Kx _ V) (ξ : Fin (k + 1) → Lo.κ x.1) :
    WhittakerColumnTranslate x s Wh (g * u) (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) = WhittakerColumnTranslate x s Wh g fun i => FunctionFieldLFunctionRoots.resLift x ((rm x (u x) *ᵥ ξ) i) / F.pi x := by
  have i1 := (mem_Kg_iff_integral_and_inv_integral.1 (hu x)).1
  have := whittakerColumn_resLift_red_div mx h hs hF hg (v := fun i => ∑ j, (u x).val i j * FunctionFieldLFunctionRoots.resLift x (ξ j)) fun i => sum_mem fun j _ => mul_mem (i1 i j) (lift_mem _)
  simp only [red_dot (i1 _) fun j => lift_mem (ξ j), red_lift] at this
  rw [whittakerColumn_mul_maximalCompact mx h hs hg hu]
  refine Eq.trans (congrArg _ (funext fun i => ?_)) this.symm
  simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
variable {t κ} (hκ : Kap F t κ) {W : ResidueVectorForm Om x k}
include hκ
theorem Ph_left_mul_of_up {A} (hQ : ∀ ξ, Q F x A fun g => W g ξ) (ξ n g) (hn : Up n) (hg : IsAdelicFamily g) : WhittakerResidueColumnValue F s Wh κ W ξ (n * g) = WhittakerResidueColumnValue F s Wh κ W ξ g := by
  rw [WhittakerResidueColumnValue, WhittakerResidueColumnValue, whittakerColumn_unipotent_mul mx h hs hg hn, hκ.2.1 _ _ hn, show W (n * g) ξ = _ from (hQ ξ).1 n g hn hg]
  linear_combination (WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) * κ g * W g ξ) * unipotentCharacter_inv_mul_off_mul_on (F := F) n
theorem Ph_right_mul_of_mem_J0 {hF : F.IsAdmissibleAdditiveCharacterFrame} (tj : TransformsByLevelCharacter₂ hF W) (ξ g) (hg : IsAdelicFamily g) (u) (hu : u ∈ J0 hF _) : WhittakerResidueColumnValue F s Wh κ W ξ (g * u) = WhittakerResidueColumnValue F s Wh κ W (rm x (u x) *ᵥ ξ) g := by
  rw [WhittakerResidueColumnValue, WhittakerResidueColumnValue, whittakerColumn_resLift_residueMatrix_mulVec mx h hs hF hg hu.1, hκ.2.2.2.1 _ _ (fun z _ => hu.1 z) hu.2, tj g hg u hu]
  have := ps_neg F F.v (ell (F.pi F.v) (u F.v))
  unfold ell at *
  linear_combination (WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x ((rm x (u x) *ᵥ ξ) i) / F.pi x) * κ g * W g (rm x (u x) *ᵥ ξ)) * this
end
theorem cut_J {hF : F.IsAdmissibleAdditiveCharacterFrame} {f f' : Fam ka K k → Om} {u} (hu : u ∈ J0 hF k) (d g) (e : IsAdelicFamily g → f (g * u) = f' g) : cut d f (g * u) = cut d f' g := by
  rw [cut_mul (ad_K hu.1) (deg_K hu.1), sub_zero]
  simp only [cut]; split_ifs with c; exacts [e c.1, rfl]
theorem degreeClassIntegral_sum_mul (fs : CuspFormsFiniteSupport) (hF : F.IsAdmissibleAdditiveCharacterFrame) {I : Type} [Fintype I] {N d} {φ p : I → Fam ka K k → Om} (h : ∀ i, IsCuspFormWithoutCentralCharacter N (φ i)) :
    DegreeClassIntegral N d (fun g => ∑ i, p i g * φ i g) = ∑ i, DegreeClassIntegral N d (p i * φ i) := by
  unfold DegreeClassIntegral
  rw [← finsum_sum_comm]
  · refine finsum_congr fun c => ?_
    simp only [finsum_eq_if]; split_ifs <;> simp [Finset.sum_div]
  · intro i _
    refine (fs ka K Om _ _ _ _ k hF.1 N d).subset fun c hc => ?_
    rw [Function.mem_support, finsum_eq_if] at hc
    by_cases e : IsAdelicFamily c.out ∧ IsDeg c.out d
    · rw [if_pos e] at hc
      exact ⟨e.1, e.2, _, h i, fun z => hc (by simp [z])⟩
    · exact (hc (if_neg e)).elim
abbrev RationalUnipotentSubgroup₃ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (k : ℕ) := cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)
variable (kf : CuspFormHypothesesConjunction) (hF : F.IsAdmissibleAdditiveCharacterFrame) (hx : x ∉ F.T)
include kf hF hx
theorem JN_J0_inclusions_and_relIndex : (∀ u, u ∈ AdelicCongruenceSubgroup (k + 1) (lvl F x) ↔ IsInPrincipalCongruenceLevel (lvl F x) u) ∧ AdelicCongruenceSubgroup (k + 1) (lvl F x) ≤ J0 hF _ ∧ J0 hF (k + 1) ≤ AdelicCongruenceSubgroup _ 0 ∧ (AdelicCongruenceSubgroup (k + 1) (lvl F x)).relIndex (J0 hF _) ≠ 0 ∧
    ∀ u ∈ AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K), ∀ V, u V ∈ Kx _ V := by
  have g0 := (kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 1) hF.1).2.2
  have a := g0 _ (lvl_nonneg (F := F) (x := x))
  have b := (g0 0 le_rfl).1
  have c : J0 hF (k + 1) ≤ AdelicCongruenceSubgroup _ 0 := fun u hu => (b u).2 (KN_zero_iff_forall_mem_Kx.2 hu.1)
  exact ⟨a.1, fun u hu => (lvl_J0 hF (kG1 kf) hx ((a.1 u).1 hu)).1, c, fun e => a.2.1 (Subgroup.relIndex_eq_zero_of_le_right c e), fun u hu => KN_zero_iff_forall_mem_Kx.1 ((b u).1 hu)⟩
theorem core (mx : Mx) (w3 : WhittakerSumInvariance) : ∃ c cV : Om, c ≠ 0 ∧ cV ≠ 0 ∧ (∀ {w} {Wh : Fam ka K (k + 2) → Om} {s t κ A η} {φ W : ResidueVectorForm Om x k} (d : ℤ), HasRankAndHeckeDeterminant F (k + 2) w → Nonempty (Om ≃+* ℂ) → Sph F w Wh → (s = 1 ∨ s = cy (k + 2) K) →
      Kap F t κ → (∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) → IsMulVecEquivariant φ → IsResidueVectorWhittakerFunction F φ W → (∀ ξ, Q F x A fun g => W g ξ) → TransformsByLevelCharacter₂ hF W →
      (∀ ξ, HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (AdelicCongruenceSubgroup _ (lvl F x)) (cut d (WhittakerResidueColumnValue F s Wh κ W ξ))) ∧ HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F s Wh κ W ξ) g) ∧
        DegreePairing F x s Wh κ φ d = c * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F s Wh κ W ξ) g) ∧
    ∀ {a₀ κ} (d : ℤ) (f : Fam ka K (k + 1) → Om), Kap F (tp F.pi a₀) κ → HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) f → (∀ n g, Up n → f (n * g) = f g) → (∀ g, f g ≠ 0 → IsAdelicFamily g ∧ IsDeg g d ∧ κ g ≠ 0) →
      {a | hd a (k + 1) = d ∧ f (tp F.pi a) ≠ 0}.Finite ∧ ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) f = cV * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * f (tp F.pi a) := by
  have := hF.1.2.2.1
  have := fin_res kf hF x
  have := Fintype.ofFinite (Fin (k + 1) → Lo.κ x.1)
  have vo : UnipotentQuotientVolume := kf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have un : PoincareSeriesUnfolding := kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cV, v0, vo⟩ := vo ka K Om _ _ _ _ k hF.1
  obtain ⟨cU, u0, un⟩ := un ka K Om _ _ _ _ k (fr_neg hF)
  obtain ⟨j1, j2, j3, j4, j5⟩ := JN_J0_inclusions_and_relIndex (k := k) kf hF hx
  have v1 : (cV : Om) ≠ 0 := by exact_mod_cast v0.ne'
  have u1 : (cU : Om) ≠ 0 := by exact_mod_cast u0.ne'
  have i1 : (ix (AdelicCongruenceSubgroup (k + 1) (lvl F x)) (J0 hF _) : Om) ≠ 0 := Nat.cast_ne_zero.2 (ix_ne_zero_of_relIndex_ne_zero j2 j4)
  have au : ∀ f : Fam ka K (k + 1) → Om, (∀ g, IsAdelicFamily g → ∀ u, IsInPrincipalCongruenceLevel (lvl F x) u → f (g * u) = f g) → IsLeftRightInvariantOfLevel ⊥ (lvl F x) f := fun f e =>
    ⟨lvl_nonneg, fun g hg γ hγ u hu => by rw [Subgroup.mem_bot.1 hγ, show cst 1 = 1 from rfl, one_mul, e g hg u hu]⟩
  refine ⟨cU * ix (AdelicCongruenceSubgroup (k + 1) (lvl F x)) (J0 hF _) / cV, cV, by simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, u1, i1, v1, or_self, not_false_eq_true], v1, ?_, ?_⟩
  · intro w Wh s t κ A η φ W d hw ne h hs hκ hd hE rw hQ tj
    have c0 := dat_c0 kf hF hx hd hE
    have U := fun ξ => un F.pi (lvl F x) d _ _ (fun g => WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) * κ g) hF.2.1 (c0 ξ) (rw ξ)
      ⟨au _ fun g hg u hu => by
        obtain ⟨a, b, c⟩ := lvl_J0 hF (kG1 kf) hx hu
        have := ps_neg F F.v (ell (F.pi F.v) (u F.v))
        rw [c, one_mul, ell] at this
        rw [whittakerColumn_resLift_residueMatrix_mulVec mx h hs hF hg a.1, hκ.2.2.2.1 _ _ (fun z _ => a.1 z) a.2, b, this, one_mul, one_mulVec],
      fun n g hn hg => by
        dsimp only
        rw [whittakerColumn_unipotent_mul mx h hs hg hn, hκ.2.1 _ _ hn]
        linear_combination (WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) * κ g) * unipotentCharacter_inv_mul_off_mul_on (F := F) n⟩
      (fun g hg => (w3 ka K Om F k hF ne w Wh t κ hw h hκ s hs).1 (Pi.mulSingle x (col fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x)) g (ad_single _ _) hg)
    have V := fun ξ => vo F.pi (lvl F x) d (WhittakerResidueColumnValue F s Wh κ W ξ) hF.2.1 (au _ fun g hg u hu => by
      obtain ⟨a, b, -⟩ := lvl_J0 hF (kG1 kf) hx hu
      rw [Ph_right_mul_of_mem_J0 mx h hs hκ tj ξ g hg u a, b, one_mulVec]) (Ph_left_mul_of_up mx h hs hκ hQ ξ)
    have f1 := fun ξ => (V ξ).1.2 (U ξ).1
    obtain ⟨s1, s2⟩ := ms_finset_sum kf.1 Finset.univ f1
    obtain ⟨s3, s4⟩ := ms_eq_ix_mul_ms kf.1 kf.2.2.1 j2 j4 s1 fun g u hu => Fintype.sum_equiv (mvE (hu.1 x)) _ _ fun ξ =>
      cut_J hu d g fun hg => Ph_right_mul_of_mem_J0 mx h hs hκ tj ξ g hg u hu
    have pe : ∀ v h, WhittakerCosetSum s Wh κ (Pi.mulSingle x (col v)) h = PoincareSeries₄ (fun g => WhittakerColumnTranslate x s Wh g v * κ g) h := fun _ _ => finsum_congr fun _ => rfl
    simp only [finsum_eq_sum_of_fintype, DegreePairing, pe]
    refine ⟨f1, s3, ?_⟩
    have is := degreeClassIntegral_sum_mul (d := d) kf.2.2.2.2.2.2.2.2.2.2.1 hF (p := fun ξ => PoincareSeries₄ fun g => WhittakerColumnTranslate x s Wh g (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x) * κ g) c0
    rw [is, Finset.sum_congr rfl fun ξ _ => (U ξ).2, div_mul_eq_mul_div, mul_assoc, ← s4, s2, Finset.sum_congr rfl fun ξ _ => (V ξ).2 (f1 ξ), ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_cancel_left₀ _ v1]
    rfl
  · intro a₀ κ d f hκ hf hN hS
    have iv : ∀ g, ∀ u ∈ J0 hF _, f (g * u) = f g := fun g u hu => by simpa using hf.1 g 1 (one_mem _) u hu
    have f1 := ((kf.2.2.1 _ Om _ _ _ j2 j4 f).1 hf).1
    have e := (ms_eq_ix_mul_ms kf.1 kf.2.2.1 j2 j4 f1 iv).2
    have cu : cut d f = f := funext fun g => by
      simp only [cut]; split_ifs with c; exacts [rfl, (not_not.1 fun z => c ⟨(hS g z).1, (hS g z).2.1⟩).symm]
    have V := vo F.pi (lvl F x) d f hF.2.1 (au _ fun g _ u hu => iv g u (j2 ((j1 u).2 hu))) fun n g hn _ => hN n g hn
    rw [cu] at V
    refine ⟨(V.1.1 f1).subset fun a ha => ⟨ha.1, 1, KN_zero_iff_forall_mem_Kx.2 fun _ => one_mem _, by rw [mul_one]; exact ha.2⟩, mul_left_cancel₀ i1 ?_⟩
    rw [← e, V.2 f1, mul_left_comm, TorusDivisorSum, mul_finsum _ (ix _ _ : Om)]
    refine congrArg _ (finsum_congr fun a => ?_)
    rw [hk_eq_ix_mul_of_support_subset j4 _ j3 f _ (iv _) fun u hu z => ⟨j5 u hu, ?_⟩]
    · simp only [finsum_eq_if]; split_ifs <;> ring
    · obtain ⟨n, u', hn, -, hv, e⟩ := hκ.2.2.2.2 _ (hS _ z).2.2
      have e := congrFun e F.v
      simp only [on, if_pos vT, Pi.mul_apply, tp] at e
      have hK := mem_Kg_of_iwahori (unV hF _) hv
      have e1 := (unV hF F.v).torus (hn.2 _) (mul_mem hK (inv_mem (j5 u hu F.v))) (by rw [← mul_assoc, ← e, mul_inv_cancel_right])
      rw [e1] at e
      have e2 : u F.v * (u' F.v)⁻¹ = (Lo.pw (F.pi F.v) fun i => a₀ i F.v)⁻¹ * n F.v * (Lo.pw (F.pi F.v) fun i => a₀ i F.v)⁻¹⁻¹ := by
        rw [inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, e, mul_assoc]
      have : Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u F.v * (u' F.v)⁻¹) := iwahori_of_up_of_int (by rw [e2, pw_inv_eq_pw_neg, pw_inv_eq_pw_neg]; exact up_conj _ (hn.2 _)) (mem_Kg_iff_integral_and_inv_integral.1 (mul_mem (j5 u hu F.v) (inv_mem hK))).1
      have := (IwahoriSubgroup₇ (unV hF F.v) _).mul_mem this hv
      rwa [inv_mul_cancel_right] at this
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
