import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.FormSpace
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CoefficientFunctionalEquation
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {R : Finset (P ka K)} {A w : Sat ka K Om} {η : Om}
variable (F x) in
def W9 (w : Sat ka K Om) (Wh : Fam ka K (k + 2) → Om) (s : ℤˣ) (g₀ : Fam ka K (k + 1)) (κ κ' : Fam ka K (k + 1) → Om) (d₀ : ℤ) (c₁ : Om) : Prop :=
  ∀ A η B B' (φ : ResidueVectorForm Om x k) (d : ℤ), (∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) →
    (∀ g (h : GL (Fin (k + 1)) x.1) ξ, lc x φ g (GeneralLinearGroup.map x.1.subtype h) ξ = φ g ((h.val.map (IsLocalRing.residue x.1)).mulVec ξ)) →
    (A.mul w).IsPartialLFunction₄ (pl (insert x F.T)) B 0 → (A.mul w).inv.IsPartialLFunction₄ (pl (insert x F.T)) B' 0 → let a : ℤ := (k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
    F.sq ^ (d - d₀) * DegreePairing F x 1 Wh κ φ d = c₁ * ∑ᶠ n : ℕ, EulerPolynomialCoeff B (d - d₀ - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (Cv.ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList n (Cv.FT F x 1 φ) g (Pi.single (Fin.last k) 1)) g₀ ∧
    ((∀ g ξ, ξ ≠ 0 → φ g ξ = 0) → F.sq ^ (d₀ + a - d) * DegreePairing F x (cy (k + 2) K) Wh κ' φ d = c₁ * η ^ (k + 2) * ∑ᶠ n : ℕ, EulerPolynomialCoeff B' (d₀ + a - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n φ g 0) g₀) ∧
    ((∀ g, φ g 0 = 0) → F.sq ^ (d₀ + a + (k + 2) * x.deg - d) * DegreePairing F x (cy (k + 2) K) Wh κ' φ d = c₁ * η ^ (k + 2) * (w x).prod * ∑ᶠ n : ℕ, EulerPolynomialCoeff B' (d₀ + a + (k + 2) * x.deg - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n (Cv.FT F x (-1) (ResidueVectorTransform F x φ)) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) (Pi.single 0 ((s : ℤ) : Lo.κ x.1))) g₀)

theorem eta_ne {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) (hne : φ ≠ 0) : η ≠ 0 := by
  rintro rfl
  obtain ⟨β, hβ, -⟩ := WhittakerUnfolding.exists_matrix_valuation_det_eq_zpow_add_two (O := F.v.1) (π := F.pi F.v) (k := k)
  let b : Fam ka K (k + 1) := Function.update (fun V => Lo.pw (F.pi V) fun _ => F.D V) F.v β
  refine hne (funext fun g => ?_)
  simpa using h.2.2.2 b (g * b⁻¹) ⟨fun V hV => Function.update_of_ne hV _ _, by simpa [b] using hβ⟩

theorem whittaker_eq_whittakerFunction_inv_char (E : EnF F) {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero F.sq R A φ) : wh F φ = WhittakerFunctionOfForm F.om F.ψ⁻¹ φ := by
  have e : ∃ W, IsWhittakerFunction₂ F.om F.ψ⁻¹ φ W := ⟨_, (E.wf h).1⟩
  rw [wh, dif_pos e]; exact ((E.wf h).2 _ e.choose_spec).symm
theorem whittaker_smul₃ (E : EnF F) {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero F.sq R A φ) (c : Om) : wh F (c • φ) = c • wh F φ := by
  rw [whittaker_eq_whittakerFunction_inv_char E h, whittaker_eq_whittakerFunction_inv_char E ((E.CuspidalEigenspace k R A).smul_mem c h)]; exact (E.WhittakerLinearMap₂ k R A).map_smul c ⟨φ, h⟩

theorem exists_isL_insert (E : EnF F) {T : Finset (P ka K)} (hx : x ∉ T) {Z : Sat ka K Om} {B : Multiset Om} (h : Z.IsPartialLFunction₄ (pl T) B 0) (h0 : 0 ∉ Z x) :
    ∃ R, Z.IsPartialLFunction₄ (pl (insert x T)) (B + R) 0 ∧ ∀ t, InverseLocalEulerFactorValue R t = InverseLocalEulerFactorValue (Z x) (t ^ x.deg) := by
  have := E.fr.1
  have := E.fr.2.2.1
  have := E.fr.2.2.2.1
  obtain ⟨R, r0, r1, r2⟩ := roots_ex (Z x) x.deg (by have := E.deg x; omega) h0
  refine ⟨R, ⟨by simp [h.1, r0], fun n hn => ?_⟩, r1⟩
  have e := h.2 n hn
  have e1 : psm (B + R) n = psm B n + psm R n := by simp [psm]
  have m : ∀ (S : Finset (P ka K)) (V : P ka K), V.1 ∈ pl S ↔ V ∈ S := fun _ _ => mem_valuationSubring_set_iff
  rw [e1, ← sub_sub, ← e, r2]
  simp only [Sat.sn, m]
  split_ifs with hd
  · obtain ⟨_, hc⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K E.fr.2.1).2.2
    have fin : {V : P ka K | V ∉ insert x T ∧ V.deg ∣ n}.Finite :=
      ((Set.finite_le_nat n).biUnion fun m _ => (hc m).1).subset fun V hV => Set.mem_biUnion (Nat.le_of_dvd hn hV.2) rfl
    have := finsum_mem_insert (a := x) (fun V : P ka K => (V.deg : Om) * psm (Z V) (n / V.deg)) (by simp) fin
    refine eq_sub_of_add_eq' (this.symm.trans (finsum_congr fun V => finsum_congr_Prop (propext ?_) fun _ => rfl))
    by_cases e : V = x
    · simp [e, hx, hd]
    · simp [e]
  · rw [sub_zero]
    refine finsum_congr fun V => finsum_congr_Prop (propext ?_) fun _ => rfl
    by_cases e : V = x
    · simp [e, hd]
    · simp [e]

theorem Lv_map_bind_eq_prod (A w : Multiset Om) (f : Om →* Om) (T : Om) :
    InverseLocalEulerFactorValue ((A.bind fun a => w.map (a * ·)).map f) T = (w.map fun y => InverseLocalEulerFactorValue (A.map f) (f y * T)).prod := by
  simp only [InverseLocalEulerFactorValue, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp, map_mul, mul_assoc]
  exact Multiset.prod_map_prod_map _ _

def tI (h : GL (Fin k) K) : GL (Fin k) K := ⟨(h⁻¹).valᵀ, h.valᵀ, by rw [← transpose_mul, Units.mul_inv]; simp, by rw [← transpose_mul, Units.inv_mul]; simp⟩
theorem transposeInv_mul₇ (a b : GL (Fin k) K) : tI (a * b) = tI a * tI b := Units.ext (by
  change ((a * b)⁻¹).valᵀ = _ * _
  rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]; rfl)
theorem transposeInv_transposeInv₈ (a : GL (Fin k) K) : tI (tI a) = a := Units.ext rfl
theorem tI_mem_Kg_iff {O : ValuationSubring K} {a : GL (Fin k) K} : tI a ∈ Lo.IntegralGeneralLinearSubgroup O k ↔ a ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  rw [mem_Kg_iff_integral_and_inv_integral, mem_Kg_iff_integral_and_inv_integral]; exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩, fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
theorem dualInvolution_apply_eq_transposeInv (g : Fam ka K k) (V) : dv g V = tI (g V) := by
  have : ((g V)⁻¹.valᵀ).det ≠ 0 := (tI (g V)).det_ne_zero
  simp only [dv, gl, dif_pos this]; exact Units.ext rfl

theorem Zm_mul_mulSingle_eq_hC_mul (E : EnF F) {f : Fam ka K (k + 1) → Om} (h : Dat F R A η f) (hne : f ≠ 0) (hx : x ∉ R) (n : ℕ) (g) :
    WhittakerUnfolding.InverseHeckeCosetSum x.1 (F.pi x) n (fun c => f (g * Pi.mulSingle x c)) 1 = (F.sq ^ (k * x.deg)) ^ n * FunctionFieldLFunctionRoots.hC ((A x).map (·⁻¹)) n * f g := by
  by_cases hg : IsAdelicFamily g
  swap
  · simp [WhittakerUnfolding.InverseHeckeCosetSum, h.1 g hg, fun c => h.1 (g * Pi.mulSingle x c) (by rwa [ad_iff (ad_single _ _)])]
  obtain ⟨hc, N, a, b⟩ := (eigenCondition_of_formData h).2.resolve_left hne
  have e := (E.p.tw ka K Om _ _ _ _ (k + 1) E.fr F.sq N f f x _ E.sq (au_top_of_isC0_of_adelic_cst E.cst a) (b x hx).1 (b x hx).2).2.2.2.2 (E.cusp_ne hc hx).2
  have e1 := WhittakerUnfolding.eig_loc e (E.un x) (g := dv g) (hg.subset fun V hV e => hV (by rw [dualInvolution_apply_eq_transposeInv]; exact tI_mem_Kg_iff.2 e)) n 1
  have e2 : ∀ c, dv (dv g * Pi.mulSingle x c) = g * Pi.mulSingle x (tI c) := fun c => funext fun V => by
    rw [dualInvolution_apply_eq_transposeInv, Pi.mul_apply, dualInvolution_apply_eq_transposeInv, transposeInv_mul₇, transposeInv_transposeInv₈, Pi.mul_apply]
    by_cases e : V = x
    · subst e; simp
    · simp only [Pi.mulSingle_eq_of_ne e]; congr 1; exact Units.ext (by simp [tI])
  have rk : Lo.IsRightIntegralInvariant₄ x.1 fun c => f (g * Pi.mulSingle x c) := fun c u hu => by
    simp only [Pi.mulSingle_mul, ← mul_assoc]; exact dat_K h hx hu _
  simp only [e2] at e1
  rw [show tI (1 : GL (Fin (k + 1)) K) = 1 from Units.ext (by simp [tI]), Pi.mulSingle_one, mul_one, ← pow_mul, ← mul_assoc, mul_comm x.deg, pow_mul] at e1
  rw [← e1, Lo.Zn]
  simp only [one_mul]
  refine (WhittakerUnfolding.quot_reindex (Lo.IntegralGeneralLinearSubgroup x.1 (k + 1)) (Function.Involutive.toPerm tI transposeInv_transposeInv₈) (fun a b => ?_)
    (fun c => ∑ᶠ (_ : Lo.Len x.1 (F.pi x) c⁻¹ n), f (g * Pi.mulSingle x (1 * c))) (fun c => WhittakerUnfolding.finsum_len_inv_mul_Kg rk n 1 c)).symm.trans
    (finsum_congr fun c => finsum_congr_Prop (propext ?_) fun _ => by simp only [one_mul]; rfl)
  · change tI a⁻¹ * tI b ∈ _ ↔ _; rw [← transposeInv_mul₇, tI_mem_Kg_iff]
  · refine and_congr ⟨fun h i j => h j i, fun h i j => h j i⟩ ?_
    change x.1.valuation (c.out.valᵀ).det = _ ↔ _
    rw [det_transpose]

variable (x) in
def sph (f : Fam ka K (k + 1) → Om) : ResidueVectorForm Om x k := fun g ξ => if ξ = 0 then f g else 0
theorem sph_dat {f : Fam ka K (k + 1) → Om} (h : Dat F R A η f) (ξ) : Dat F R A η fun g => sph x f g ξ := by
  unfold sph; split_ifs; exacts [h, dat_zero]
theorem residueMatrix_mulVec_eq_zero_iff {u : GL (Fin k) K} (hu : u ∈ Kx k x) {ξ} : rm x u *ᵥ ξ = 0 ↔ ξ = 0 :=
  ⟨fun h => (WhittakerUnfolding.mvE hu).injective (h.trans (mulVec_zero (rm x u)).symm), fun h => by simp [h]⟩
theorem eqM_sph_of_dat {f : Fam ka K (k + 1) → Om} (h : Dat F R A η f) (hx : x ∉ R) : IsMulVecEquivariant (sph x f) := fun g u hu ξ => by
  simp only [sph, residueMatrix_mulVec_eq_zero_iff hu, dat_K h hx hu]

theorem split (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (hx : x ∉ F.T) (hD : F.D x = 0) {Wh : Fam ka K (k + 2) → Om} {s g₀ κ κ' d₀ c₁} (w9 : W9 F x w Wh s g₀ κ κ' d₀ c₁)
    (hw : 0 ∉ w x) (hv : (w F.v).card = k + 2) {f : Fam ka K (k + 1) → Om} (h : Dat F {F.v} A η f) (hne : f ≠ 0) {c : Om}
    (fe : LFunctionFunctionalEquation F k F.v (insert F.v F.T) A w η c 1 1) (d : ℤ) :
    DegreePairing F x 1 Wh κ (sph x f) d = c / F.sq ^ ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) * DegreePairing F x (cy (k + 2) K) Wh κ' (sph x f) d := by
  have := E.fr.2.2.1
  have xv : x ∉ ({F.v} : Finset (P ka K)) := by simpa using (ne_and_notMem_of_notMem_places hx).1
  have fr := WhittakerUnfolding.frame0 hF E.p.g1 (ne_and_notMem_of_notMem_places hx).2 hD
  have sq0 := WhittakerUnfolding.sq_ne hF
  have hd : x.deg ≠ 0 := by have := E.deg x; omega
  obtain ⟨hc, N, -, b⟩ := (eigenCondition_of_formData h).2.resolve_left hne
  have a0 := (E.cusp_ne hc xv).2
  rw [Finset.insert_eq_of_mem vT] at fe
  obtain ⟨B, B', l1, l2, -, l3⟩ := fe
  have z0 : 0 ∉ A.mul w x := by
    simp only [Sat.mul, Multiset.mem_bind, Multiset.mem_map, mul_eq_zero]
    rintro ⟨a, ha, y, hy, rfl | rfl⟩; exacts [a0 ha, hw hy]
  obtain ⟨R, r1, r2⟩ := exists_isL_insert E hx l1 z0
  obtain ⟨R', r1', r2'⟩ := exists_isL_insert E hx l2 (by simpa [Sat.inv] using z0)
  obtain ⟨p1, p2, -⟩ := w9 A η _ _ (sph x f) d (sph_dat (dat_mono (by simp) h))
    (fun g u ξ => (eqM_sph_of_dat h xv g _ ⟨u, rfl⟩ ξ).trans (by rw [WhittakerUnfolding.rm_map_eq_map_residue])) r1 r1'
  replace p2 := p2 fun g ξ e => if_neg e
  have t1 : Cv.FT F x 1 (sph x f) = LinearMap.toSpanSingleton Om (ResidueVectorForm Om x k) (fun g _ => f g) 1 := by
    funext g y
    rw [Cv.FT, finsum_eq_single _ 0 fun ξ e => by simp [sph, e]]
    have := WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr (zero_mem _)
    rw [WhittakerUnfolding.red_zero, zero_div, WhittakerUnfolding.ps_zero] at this
    simp [sph, this]
  have t2 := map_Pw_of_intertwining (LinearMap.toSpanSingleton Om (ResidueVectorForm Om x k) (fun g _ => f g)) (fun i y => ((F.sq ^ (k * x.deg)) ^ i * FunctionFieldLFunctionRoots.hC (A x) i) * y) (Cv.ResidueVectorHeckeSum F x)
    fun i y => by
      funext g z
      have e1 := congrFun (((eig_iff E h.1).1 (b x xv).2).2 i) g
      have e2 := congrFun ((HeckeOperatorLinearMap₂ E x i).map_smul y f) g
      refine Eq.trans ?_ ((finsum_mem_eq_finite_toFinset_sum _ (finite_quotient_of_length E x i)).trans e2).symm
      simp only [Pi.smul_apply, e1, smul_eq_mul, LinearMap.toSpanSingleton_apply, Nat.add_sub_cancel, pow_mul]; ring
  let ZM : ℕ → (Fam ka K (k + 1) → Om) → Fam ka K (k + 1) → Om := fun i u g => WhittakerUnfolding.InverseHeckeCosetSum x.1 (F.pi x) i (fun c => u (g * Pi.mulSingle x c)) 1
  have t3 := map_Pw_of_intertwining (LinearMap.toSpanSingleton Om _ f) (fun i y => ((F.sq ^ (k * x.deg)) ^ i * FunctionFieldLFunctionRoots.hC ((A x).map (·⁻¹)) i) * y) ZM
    fun i y => by
      funext g
      have := Zm_mul_mulSingle_eq_hC_mul E h hne xv i g
      simp only [ZM, LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_right_comm, ← this, mul_comm]
      simp only [WhittakerUnfolding.InverseHeckeCosetSum, mul_finsum, finsum_eq_if, mul_ite, mul_zero]
  let ev : ResidueVectorForm Om x k →ₗ[Om] (Fam ka K (k + 1) → Om) := ⟨⟨fun φ g => φ g 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have t4 := map_Pw_of_intertwining ev (ResidueFormHeckeOperator F x) ZM fun i y => by
    funext g
    change ResidueFormHeckeOperator F x i y g 0 = _
    simp only [ResidueFormHeckeOperator, ZM, WhittakerUnfolding.InverseHeckeCosetSum, mulVec_zero, one_mul]; rfl
  have t5 : ∀ l n, (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) l n (sph x f) g 0) = OperatorProductCoeff (fun i y => ((F.sq ^ (k * x.deg)) ^ i * FunctionFieldLFunctionRoots.hC ((A x).map (·⁻¹)) i) * y) l n (1 : Om) • f :=
    fun l n => (t4 l n (sph x f)).trans (Eq.trans (by congr 1; funext g; simp [ev, sph]) (t3 l n 1).symm)
  have t6 : ∀ (l : List Om) n z, (fun g => OperatorProductCoeff (Cv.ResidueVectorHeckeSum F x) l n (Cv.FT F x 1 (sph x f)) g z) = OperatorProductCoeff (fun i y => ((F.sq ^ (k * x.deg)) ^ i * FunctionFieldLFunctionRoots.hC (A x) i) * y) l n (1 : Om) • f :=
    fun l n z => by rw [t1, ← t2]; rfl
  have s1 := split_conv B R (A x) (w x) (fun y => y) (· / F.sq ^ (k * x.deg)) _ (pow_ne_zero _ sq0) x.deg hd (fun _ => rfl)
    (fun T => by simpa [r2, Sat.mul] using Lv_map_bind_eq_prod (A x) (w x) (MonoidHom.id Om) (T ^ x.deg))
  have s2 := split_conv B' R' ((A x).map (·⁻¹)) (w x) (fun y => y⁻¹) (fun y => (y * F.sq ^ (k * x.deg))⁻¹) _ (pow_ne_zero (k * x.deg) sq0) x.deg hd
    (fun _ => by rw [mul_inv, div_eq_mul_inv]) (fun T => (r2' T).trans (Lv_map_bind_eq_prod (A x) (w x) invMonoidHom (T ^ x.deg)))
  simp only [smul_eq_mul] at s1 s2
  simp only [t5, t6, whittaker_smul₃ E (eigenCondition_of_formData h), Pi.smul_apply, smul_eq_mul, ← mul_assoc (EulerPolynomialCoeff _ _), ← finsum_mul, s1, s2] at p1 p2
  have s3 := coeff_functional_equation_of_value B B' (c * η ^ (k + 2)) (F.sq ^ 2) ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) (fun T hT => by
    have := l3 T hT
    simp only [Polynomial.eval_one, Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one, hv, mul_pow] at this
    rw [this, ← zpow_natCast (T ^ _), ← _root_.zpow_mul, mul_comm _ ((k + 2 : ℕ) : ℤ), mul_assoc c (η ^ _)]; push_cast; rfl) (d - d₀)
  generalize ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) = a at *
  obtain ⟨i, rfl⟩ : ∃ i, a = i + (d - d₀) := ⟨a - (d - d₀), by ring⟩
  rw [show d₀ + (i + (d - d₀)) - d = i by ring] at p2
  rw [add_sub_cancel_right, sq, _root_.inv_zpow, mul_zpow] at s3
  rw [zpow_add₀ sq0]
  have n1 := zpow_ne_zero i sq0
  have n2 := zpow_ne_zero (d - d₀) sq0
  rw [(eq_inv_mul_iff_mul_eq₀ n2).2 p1, (eq_inv_mul_iff_mul_eq₀ n1).2 p2, s3]
  field_simp
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
