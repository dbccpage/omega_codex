import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.LocalFunctionalEquation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.OrthogonalCase
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {A w : Sat ka K Om} {η : Om}

theorem wOk_mul_chS (hF : F.IsAdmissibleAdditiveCharacterFrame) {r : ℕ} (h : HasRankAndHeckeDeterminant F r w) : HasRankAndHeckeDeterminant F r (w.mul (chS F.pi F.ch)) := by
  obtain ⟨N, dt, ⟨a1, a2, a3⟩, b⟩ := h
  obtain ⟨c1, c2, c3⟩ := hF.2.2.2.2.2.2.2.2.1
  have mono : ∀ (V : P ka K) (y : K) (i j : ℕ), Lo.IsDivisibleByUniformizerPow V.1 (F.pi V) y ((i + j : ℕ) : ℤ) → Lo.IsDivisibleByUniformizerPow V.1 (F.pi V) y i := fun V y i j h => by
    have := mul_mem h (((unV hF V).zpow j).2 (by omega))
    unfold Lo.IsDivisibleByUniformizerPow
    convert this using 1
    simp only [zpow_natCast, pow_add]; field_simp
  refine ⟨N + 2 * F.m, dt * F.ch ^ r, ⟨a1.mul c1.pow, fun y hy => by simp [a2 y hy, c2 y hy], fun y h1 h2 => ?_⟩, fun V hV => ?_⟩
  · simp [a3 y h1 fun V hV => mono V _ _ _ (h2 V hV), c3 y h1 fun V hV => mono V _ _ _ (add_comm N _ ▸ h2 V hV)]
  · obtain ⟨b1, b2⟩ := b V hV
    simp only [chS, Multiset.singleton_inj] at b2
    simp [Sat.mul, chS, Multiset.prod_map_mul, b1, b2]
theorem zero_not_mem_and_card_eq_of_wOk {r : ℕ} (h : HasRankAndHeckeDeterminant F r w) {V} (hV : V ∉ F.S) : 0 ∉ w V ∧ (w V).card = r := by
  obtain ⟨N, dt, -, b⟩ := h
  obtain ⟨b1, b2⟩ := b V hV
  simp only [chS, Multiset.singleton_inj] at b2
  exact ⟨fun h => Units.ne_zero _ (b2.symm.trans (Multiset.prod_eq_zero h)), b1⟩

theorem eps_eq (E : EnF F) {T : Finset (P ka K)} {ε ε' : Om} (hη : η ≠ 0) (f : LFunctionFunctionalEquation F k F.v T A (chS F.pi F.ch) η ε 1 1) (f' : LFunctionFunctionalEquation F k F.v T A (chS F.pi F.ch) η ε' 1 1) :
    ε = ε' := by
  have := E.fr.2.2.1
  obtain ⟨B, B', l1, -, -, l3⟩ := f
  obtain ⟨C, C', m1, -, -, m3⟩ := f'
  have a := coeff_functional_equation_of_value B B' (ε * η) (F.sq ^ 2) _ (fun T hT => by simpa [chS, mul_assoc] using l3 T hT) ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
  have b := coeff_functional_equation_of_value C C' (ε' * η) (F.sq ^ 2) _ (fun T hT => by simpa [chS, mul_assoc] using m3 T hT) ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
  rw [sub_self, Lc_zero, zpow_zero, mul_one, mul_one] at a b
  apply mul_right_cancel₀ hη
  rw [← a, ← b]
  generalize (k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg = j
  by_cases h : j < 0
  · rw [Lc_neg _ h, Lc_neg _ h]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    exact (WhittakerUnfolding.LS_eq_Lc_of_isL E.p.e1 E.fr l1 j).symm.trans (WhittakerUnfolding.LS_eq_Lc_of_isL E.p.e1 E.fr m1 j)

theorem bridge (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (hx : x ∉ F.T) [Fintype (Lo.κ x.1)] {Wh : Fam ka K (k + 2) → Om} {s s' κ κ'} (p : TwoSumInvariances F w (WhittakerCosetSum s Wh κ)) (p' : TwoSumInvariances F w (WhittakerCosetSum s' Wh κ'))
    {φ : ResidueVectorForm Om x k} (h1 : IsMulVecEquivariant φ) (h2 : ∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) {l : Om} {d : ℤ} (h : DegreePairing F x s Wh κ φ d = l * DegreePairing F x s' Wh κ' φ d) :
    ∑ ξ, NormalisedIntegralInDegree d ((fun g => DD F x ((-l) • WhittakerCosetSum s' Wh κ' + WhittakerCosetSum s Wh κ) g ξ) * fun g => φ g ξ) = 0 := by
  obtain ⟨c, c0, hc⟩ := degreeClassIntegral_eq_mul_sum (k := k) (x := x) E kt
  have au := au_lvl_of_eqM_of_dat hF E hx h1 h2
  have e : ∀ {s κ}, TwoSumInvariances F w (WhittakerCosetSum s Wh κ) → DegreePairing F x s Wh κ φ d = c * ∑ ξ, NormalisedIntegralInDegree d ((fun g => DD F x (WhittakerCosetSum s Wh κ) g ξ) * fun g => φ g ξ) := fun p =>
    (degreeClassIntegral_congr fun g hg => by simp only [DD, tr_ad hg]; rfl).trans (hc _ φ d (isC0_lvl_DD hF E kt p hx) au)
  have gf : ∀ {U}, TwoSumInvariances F w U → ∀ ξ, HasFiniteMassInDegree d ((fun g => DD F x U g ξ) * fun g => φ g ξ) := fun p ξ => by
    rw [mul_comm]; exact hasFiniteMassInDegree_mul E kt (au ξ) (isC0_lvl_DD hF E kt p hx ξ) d
  rw [e p, e p', mul_left_comm] at h
  rw [Finset.sum_congr rfl fun ξ _ => (normalisedIntegralInDegree_congr (fun g hg => ?_) d).trans (II_add_smul E kt (gf p ξ) (gf p' ξ) (-l)), Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_left_cancel₀ c0 h]
  · ring
  · simp only [DD, tr_ad hg, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem vanish (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (hC : Nonempty (Om ≃+* ℂ)) (h8 : W8) (hx : x ∉ F.T) [Fintype (Lo.κ x.1)]
    {U : Fam ka K (k + 2) → Fam ka K (k + 1) → Om} (p : TwoSumInvariances F w U)
    (h1 : ∀ A η f d, Dat F {F.v} A η f → f ≠ 0 → ∑ ξ, NormalisedIntegralInDegree d ((fun g => DD F x U g ξ) * fun g => sph x f g ξ) = 0)
    (h2 : ∀ A η φ d, CaseA F x k A η → IsLowerResidueVectorForm F x A η φ → φ ≠ 0 → ∑ ξ, NormalisedIntegralInDegree d ((fun g => DD F x U g ξ) * fun g => φ g ξ) = 0) (ξ h) (hh : IsAdelicFamily h) :
    U (gx F x ξ) h = 0 := by
  obtain ⟨c, -, hc⟩ := degreeClassIntegral_eq_mul_sum (k := k) (x := x) E kt
  have c0 := isC0_lvl_DD hF E kt p hx
  have eq := eqM_DD hF E p hx
  have au : ∀ {A η} {φ : ResidueVectorForm Om x k}, IsLowerResidueVectorForm F x A η φ → ∀ ξ, IsLeftRightInvariantOfLevel ⊤ (lvl F x) fun g => φ g ξ := fun h =>
    au_lvl_of_eqM_of_dat hF E hx (LYm_iff_apply_zero_and_eqM.1 ((forall_ym_lc_iff_lYm _).1 h.1)).2 h.2
  have s1 : ∀ g, DD F x U g 0 = 0 := fun g => by
    by_cases hg : IsAdelicFamily g
    swap
    · exact truncation_eq_zero_of_not_isAdelicFamily hg
    have c1 : ∀ ξ : Fin (k + 1) → Lo.κ x.1, IsCuspFormWithoutCentralCharacter (lvl F x) fun g => if ξ = 0 then 0 else DD F x U g 0 := fun ξ => by
      split_ifs
      · convert c0_lin (c0 0) (c0 0) (-1) using 1; funext g; simp
      · exact c0 0
    have := h8 ka K Om F k hF hC x hx (fun g ξ => if ξ = 0 then 0 else DD F x U g 0) c1
      ((forall_ym_lc_iff_lYm _).2 (LYm_iff_apply_zero_and_eqM.2 ⟨fun _ => if_pos rfl, fun g u hu ξ => by simp only [residueMatrix_mulVec_eq_zero_iff hu, eq g u hu, mulVec_zero]⟩))
      (fun g u ξ hu => by
        beta_reduce
        split_ifs
        · simp
        · exact DD_mul_mulSingle_of_Iw hF p g u 0 hu) (fun A η φ d hφ => ?_) g hg
    · simpa using congrFun this 1
    obtain ⟨z, e⟩ := LYm_iff_apply_zero_and_eqM.1 ((forall_ym_lc_iff_lYm _).1 hφ.1)
    have gf : ∀ {R A} {f : Fam ka K (k + 1) → Om}, IsCuspidalEigenformOrZero F.sq R A f → HasFiniteMassInDegree d ((fun g => DD F x U g 0) * f) := fun hf =>
      hasFiniteMassInDegree_mul E kt (au_top_of_isC0_of_adelic_cst E.cst (c0 0)) (exists_isC0_of_ec hf).choose_spec d
    obtain ⟨ι, s, u, u1, u2⟩ := sph_decomp hF E kt (φ := ∑ ξ, fun g => φ g ξ) ((FormsWithGivenData hF E hx k A η).sum_mem fun ξ _ => hφ.2 ξ) fun g u hu => by
      simp only [Finset.sum_apply, e g u hu]; exact Equiv.sum_comp (WhittakerUnfolding.mvE hu) (φ g)
    rw [hc _ φ d c1 (au hφ), Finset.sum_congr rfl (g := fun ξ => NormalisedIntegralInDegree d ((fun g => DD F x U g 0) * fun g => φ g ξ)) fun ξ _ => normalisedIntegralInDegree_congr (fun g _ => by
        simp only [Pi.mul_apply]; split_ifs with e <;> simp [e, z]) d,
      ← (normalisedIntegralInDegree_sum E kt _ _ d fun ξ _ => gf (eigenCondition_of_formData (hφ.2 ξ))).2, ← Finset.mul_sum, u1, Finset.mul_sum, (normalisedIntegralInDegree_sum E kt _ _ d fun j _ => gf (u2 j).2).2,
      Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases hj : u j = 0
    · exact normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by simp [hj]
    obtain ⟨A', a⟩ := (u2 j).1
    rw [← h1 A' η _ d a hj, Finset.sum_eq_single 0 (fun ξ _ e => normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by simp [sph, e]) (by simp)]
    simp [sph]
  have r : ∀ (a : Fin (k + 1) → K), (∀ i, a i ∈ x.1) → ∀ h, IsAdelicFamily h → U (Pi.mulSingle x (Cv.col fun i => a i / F.pi x)) h = DD F x U h fun i => red x (a i) :=
    fun a ha h hh => by
      have := p.rx hF E hx hh (col_K hF (one_mem _) ha (fun i => WhittakerUnfolding.lift_mem (red x (a i))) (by simp [WhittakerUnfolding.residueMatrix_one₂, WhittakerUnfolding.red_lift]))
      rw [Pi.mulSingle_one, mul_one] at this
      rw [this, DD, tr_ad hh]; rfl
  have hz : ∀ h, IsAdelicFamily h → U (Pi.mulSingle x 1) h = 0 := fun h hh => by
    have := r 0 (fun _ => zero_mem _) h hh
    simp only [Pi.zero_apply, zero_div, WhittakerUnfolding.red_zero, col_eq] at this
    rw [← up_id, up_eq]; exact this.trans (s1 h)
  have := h8 ka K Om F k hF hC x hx (DD F x U) c0 ((forall_ym_lc_iff_lYm _).2 (LYm_iff_apply_zero_and_eqM.2 ⟨s1, eq⟩)) (DD_mul_mulSingle_of_Iw hF p) (fun A η φ d hφ => ?_) h hh
  · exact (r _ (fun i => (ξ i).2) h hh).trans (congrFun this _)
  rw [hc _ φ d c0 (au hφ)]
  apply mul_eq_zero_of_right
  by_cases h0 : φ = 0
  · exact Finset.sum_eq_zero fun ξ _ => normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by simp [h0]
  by_cases hA : CaseA F x k A η
  · exact h2 A η φ d hA hφ h0
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases e : ξ = 0
  · exact normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by simp [e, s1]
  · exact caseB hF E kt hx p hz hA (hφ.2 ξ) d e
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists

namespace PadicSections.G.FunctionFieldLanglands
open Cv B2 HeckeRootBoundMain ConverseTheoremTwists
open WhittakerUnfolding (ne_and_notMem_of_notMem_places vT)
theorem converseTheoremTwists_holds : ConverseTheoremTwists := by
  rintro ⟨m0, -, lv, -, g0, g1, -, c0, -, dv, fs, fo, wu, -, -, zt, sw, ln, cl, tw, ot, -, -, -, ir, -, -, cj, e1, e2, ue, th, r0, r3, -, -, dg, -, sc, -⟩
    ⟨iw, zm, pi, -, -, ch, gb, -, -, se, -⟩ h345 h8 h14 h12 h910 ka K Om _ _ _ _ F k hF hC w hco hw ⟨ε, c, hε, hc, afe⟩ Wh hW
  have kt : EigenformDecompositionPremises := ⟨m0, lv, c0, zt, cl, ot, ir, dg, sc, gb⟩
  have E : EnF F := ⟨⟨g0, g1, dv, fs, fo, wu, sw, ln, tw, cj, e1, e2, ue, th, r0, r3, iw, zm, pi, ch, se⟩, WhittakerUnfolding.fr_neg hF, hF.2.1, hF.2.2.2.2.2.2.2.1⟩
  have hw' := wOk_mul_chS hF hw
  obtain ⟨t, t', g₀, κ, κ', d₀, k1, k2, ag, w9⟩ := h910 ka K Om F k hF hC _ Wh ((-1) ^ k) hw' hW
  obtain ⟨ε₀, hε₀, h12⟩ := h12 ka K Om F k hF hC
  obtain ⟨j1, j2⟩ := h12 F.ch hF
  have hε' := mul_ne_zero hε₀ (Units.ne_zero (F.ch (FunctionFieldLFunctionRoots.piE F.pi ((k + 1) • F.D + Finsupp.single F.v (k + 2 : ℤ)))))
  replace j2 : ∀ x ∉ F.T, F.D x = 0 → LocalFunctionalEquationCoeffwise k F x _ := j2
  replace j1 : ∀ A η (φ : Fam ka K (k + 1) → Om), φ ≠ 0 → Dat F {F.v} A η φ → LFunctionFunctionalEquation F k F.v F.T A (chS F.pi F.ch) η _ 1 1 := j1
  clear h12
  generalize ε₀ * _ = ε' at *
  have p1 := PE_Pc_of_eigAt E hW k1 (Or.inl rfl) (h345 ka K Om F k hF hC _ Wh t κ hw' hW k1 _ (Or.inl rfl)).2.1
  have p2 := PE_Pc_of_eigAt E hW k2 (Or.inr rfl) (h345 ka K Om F k hF hC _ Wh t' κ' hw' hW k2 _ (Or.inr rfl)).2.1
  set l := c * (ε' / ε) ^ (k + 2) / F.sq ^ ((k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) with hl
  have l0 : l ≠ 0 := div_ne_zero (mul_ne_zero hc (pow_ne_zero _ (div_ne_zero hε' hε))) (zpow_ne_zero _ (WhittakerUnfolding.sq_ne hF))
  refine ⟨F.T ∪ F.D.support, t, t', κ, fun g => l * κ' g, k1, ⟨fun g => congrArg _ (k2.1 g), fun n g hn => by beta_reduce; rw [k2.2.1 n g hn]; ring,
    mul_ne_zero l0 k2.2.2.1, fun g h a b => by beta_reduce; rw [k2.2.2.2.1 g h a b]; ring, fun g hg => k2.2.2.2.2 g (right_ne_zero_of_mul hg)⟩, fun x hx ξ h hh => ?_⟩
  simp only [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hx
  obtain ⟨hx, hD⟩ := hx
  obtain ⟨g2, c₁, -, w9⟩ := w9 x hx hD
  have := (WhittakerUnfolding.frame0 hF g1 (ne_and_notMem_of_notMem_places hx).2 hD).1
  have := Fintype.ofFinite (Lo.κ x.1)
  have := vanish hF E kt hC h8 hx (p2.lin E p1 (-l)) (fun A η f d hf hne => ?_) (fun A η φ d hA hφ hne => ?_) ξ h hh
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, neg_add_eq_zero] at this
    rw [← this, WhittakerCosetSum, WhittakerCosetSum, mul_finsum]
    exact finsum_congr fun _ => by ring
  · obtain ⟨n, m, -, -, e, f1, f2⟩ := afe F.v hF.2.2.2.2.1 hF.2.2.2.2.2.1 A η f hne (dat_mono (by simp) hf)
    obtain ⟨rfl, rfl⟩ := e rfl
    have e := eps_eq E (eta_ne hf hne) (Finset.insert_eq_of_mem (vT (F := F)) ▸ f1) (j1 A η f hne hf)
    refine bridge hF E kt hx p1 p2 (eqM_sph_of_dat hf (by simpa using (ne_and_notMem_of_notMem_places hx).1)) (sph_dat (dat_mono (by simp) hf)) ?_
    rw [hl, ← e, div_self hε, one_pow, mul_one]
    exact split hF E hx hD w9 (zero_not_mem_and_card_eq_of_wOk hw' (ne_and_notMem_of_notMem_places hx).2).1 (zero_not_mem_and_card_eq_of_wOk hw' hF.2.2.2.2.1).2 hf hne f2 d
  · obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hg
    have hne' : (fun g => φ g y) ≠ 0 := fun e => hy (congrFun e g)
    obtain ⟨n, m, hn, -, -, f1, f2⟩ := afe x (ne_and_notMem_of_notMem_places hx).2 hD A η _ hne' (hφ.2 y)
    exact bridge hF E kt hx p1 p2 (LYm_iff_apply_zero_and_eqM.1 ((forall_ym_lc_iff_lYm _).1 hφ.1)).2 hφ.2 (caseA hF E hC h14 hco hx hD w9 ag g2 (j2 x hx hD) hε hε'
      (eta_ne (hφ.2 y) hne') (zero_not_mem_and_card_eq_of_wOk hw' (ne_and_notMem_of_notMem_places hx).2).1 (zero_not_mem_and_card_eq_of_wOk hw' (ne_and_notMem_of_notMem_places hx).2).2 hA hφ hn f1 f2 d)
end PadicSections.G.FunctionFieldLanglands
