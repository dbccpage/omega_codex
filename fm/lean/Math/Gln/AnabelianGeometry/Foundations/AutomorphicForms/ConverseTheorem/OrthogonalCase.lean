import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.FormSpace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {A w : Sat ka K Om} {η : Om} {U : Fam ka K (k + 2) → Fam ka K (k + 1) → Om}

theorem hecke_eigen_and_top_hecke_eq_central_translate (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) {W : Fam ka K (k + 1) → Om} {B : Multiset Om} (h : EigAt F.sq W x B) {g} (hg : IsAdelicFamily g)
    (rk : Lo.IsRightIntegralInvariant₄ x.1 fun c => W (g * Pi.mulSingle x c)) : (∀ j c, Lo.LocalHeckeOperator₄ x.1 (F.pi x) j (fun c => W (g * Pi.mulSingle x c)) c =
      (F.sq ^ x.deg) ^ (j * (k + 1 - j)) * B.esymm j * W (g * Pi.mulSingle x c)) ∧
      ∀ c, Lo.LocalHeckeOperator₄ x.1 (F.pi x) (k + 1) (fun c => W (g * Pi.mulSingle x c)) c = W (g * Pi.mulSingle x (c * Lo.pw (F.pi x) 1)) := by
  obtain ⟨a, b⟩ := kt.zt K x.1 (F.pi x) Om _ (k + 1) (E.loc x).2.choose_spec.1 _ B _ rk h.1 (WhittakerUnfolding.frame hF E.p.g1 x).1
  exact ⟨a.1 (WhittakerUnfolding.eig_loc h (E.un x) hg), b⟩

theorem theta_zero (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (hx : x ∉ F.T) (p : TwoSumInvariances F w U) (hz : ∀ h, IsAdelicFamily h → U (Pi.mulSingle x 1) h = 0)
    {φ : Fam ka K (k + 1) → Om} (h0 : Dat F {F.v} A η φ) (d : ℤ) (j : ℕ) (c : GL (Fin (k + 2)) K) (h1 : Lo.Len x.1 (F.pi x) c j)
    (h2 : Lo.Int x.1 (Lo.pw (F.pi x) 1 * c⁻¹)) : NormalisedIntegralInDegree d (φ * U (Pi.mulSingle x c)) = 0 := by
  have := E.fr.2.2.1
  have fr := (E.loc x).2.choose_spec.1
  have gf : ∀ c, HasFiniteMassInDegree d (φ * U (Pi.mulSingle x c)) := fun c => by
    rw [mul_comm]; exact hasFiniteMassInDegree_mul E kt (p.au hF E (ad_single _ _)).choose_spec (exists_isC0_of_ec (eigenCondition_of_formData h0)).choose_spec d
  have rk : ∀ h, IsAdelicFamily h → Lo.IsRightIntegralInvariant₄ x.1 fun c => U (Pi.mulSingle x c) h := fun h hh c u hu => by
    simpa using p.rx hF E hx (c := c * u) (c' := c) (m := 1) hh (by rw [up_id, mul_one, inv_mul_cancel_left]; exact hu)
  have tj := fun h hh => hecke_eigen_and_top_hecke_eq_central_translate hF E kt (p.e x hx h hh) (g := 1) (ad_K fun _ => one_mem _) (by simpa only [one_mul] using rk h hh)
  simp only [one_mul] at tj
  refine loc_zero (unV hF x) (fun g => (E.p.iw K x.1 _ Om _ _ fr g).2) (fun g => (E.p.iw K x.1 _ Om _ _ fr g).1)
    (fun c => NormalisedIntegralInDegree d (φ * U (Pi.mulSingle x c))) (fun c u hu => normalisedIntegralInDegree_congr (fun h hh => congrArg (φ h * ·) (rk h hh c u hu)) d)
    (fun u hu c => ?_) (fun m => normalisedIntegralInDegree_eq_zero E kt fun h hh _ => ?_) (fun c hc => ?_) j (finite_quotient_of_length E x j) ?_ c h1 h2
  · rw [← normalisedIntegralInDegree_mul_maximalCompact E kt (gf c) (single_K hu)]
    refine normalisedIntegralInDegree_congr (fun h hh => ?_) d
    simp only [Pi.mul_apply]
    rw [dat_K h0 (by simpa using (ne_and_notMem_of_notMem_places hx).1) hu, p.rx hF E hx (c' := bG u 0 1 * c) hh (by simp [up_eq])]
  · rw [Pi.mul_apply, ← p.rx hF E hx (c := 1) (m := m) hh (by simp [up_eq]), hz _ (ad_mul hh (ad_single _ _)), mul_zero]
  · have := (normalisedIntegralInDegree_smul E kt (gf c) ((F.sq ^ x.deg) ^ ((k + 1 + 1) * (k + 1 + 1 - (k + 1 + 1))) * (w x).esymm (k + 1 + 1))).2
    rw [hc, mul_zero] at this
    rw [← this]
    refine normalisedIntegralInDegree_congr (fun h hh => ?_) d
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← (tj h hh).2, (tj h hh).1]; ring
  · rw [Tj_II_comm E kt _ d gf]
    refine normalisedIntegralInDegree_eq_zero E kt fun h hh _ => ?_
    simp only [Pi.mul_apply]
    rw [Tj_const_mul, (tj h hh).1, hz h hh]; simp

theorem caseB1 (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (hx : x ∉ F.T) (p : TwoSumInvariances F w U) (hz : ∀ h, IsAdelicFamily h → U (Pi.mulSingle x 1) h = 0)
    {φ : Fam ka K (k + 1) → Om} (h0 : Dat F {F.v} A η φ) (hne : φ ≠ 0) (d : ℤ) {ξ} (hξ : ξ ≠ 0) (g : GL (Fin (k + 1)) K) :
    NormalisedIntegralInDegree d (U (Pi.mulSingle x (cx F x ξ)) * fun h => φ (h * Pi.mulSingle x g)) = 0 := by
  have fr := (E.loc x).2.choose_spec.1
  have hu := unV hF x
  have xv : x ∉ ({F.v} : Finset (P ka K)) := by simpa using (ne_and_notMem_of_notMem_places hx).1
  obtain ⟨hc, N, -, hN⟩ := (eigenCondition_of_formData h0).2.resolve_left hne
  have ec := eigenCondition_of_formData (dat_mono (R' := {F.v, x}) (by simp) h0)
  let Ψ : GL (Fin (k + 2)) K → GL (Fin (k + 1)) K → Om := fun c g => NormalisedIntegralInDegree d (U (Pi.mulSingle x c) * fun h => φ (h * Pi.mulSingle x g))
  have gf : ∀ c g, HasFiniteMassInDegree d (U (Pi.mulSingle x c) * fun h => φ (h * Pi.mulSingle x g)) := fun c g =>
    hasFiniteMassInDegree_mul E kt (p.au hF E (ad_single _ _)).choose_spec (exists_isC0_of_ec (E.ec_right_translate ec (onS_mulSingle_of_mem (by simp) g))).choose_spec d
  have rk : ∀ h : Fam ka K (k + 1), Lo.IsRightIntegralInvariant₄ x.1 fun c : GL (Fin (k + 1)) K => φ (h * Pi.mulSingle x c) := fun h c u hu => by
    simp only [Pi.mulSingle_mul, ← mul_assoc]; exact dat_K h0 xv hu _
  have r1 : ∀ c, Lo.IsRightIntegralInvariant₄ x.1 (Ψ c) := fun c g u hu => normalisedIntegralInDegree_congr (fun h _ => congrArg (_ * ·) (rk h g u hu)) d
  have r2 : ∀ c c' g, ∀ u ∈ Kx _ x, c'⁻¹ * up u * c ∈ Kx _ x → Ψ c' (u * g) = Ψ c g := fun c c' g u hu h => by
    refine Eq.trans ?_ (normalisedIntegralInDegree_mul_maximalCompact E kt (gf c g) (single_K hu))
    refine normalisedIntegralInDegree_congr (fun y hy => ?_) d
    simp only [Pi.mul_apply, Pi.mulSingle_mul, mul_assoc, p.rx hF E hx hy h]
  have sm : ∀ {a : K}, a ∈ x.1 → ∀ i, (Pi.single 0 a : Fin (k + 1) → K) i ∈ x.1 := fun ha i => by
    rw [Pi.single_apply]; split_ifs; exacts [ha, zero_mem _]
  have sr : ∀ a : K, (fun i => red x ((Pi.single 0 a : Fin (k + 1) → K) i)) = Pi.single 0 (red x a) := fun a => funext fun i => by
    simp only [Pi.single_apply]; split_ifs; exacts [rfl, WhittakerUnfolding.red_zero]
  have z := kt.gb K x.1 (F.pi x) Om _ k fr (Ψ (Cv.col fun i => (Pi.single 0 1 : Fin (k + 1) → K) i / F.pi x))
    (fun j => (F.sq ^ x.deg) ^ (j * (k + 1 - j)) * (A x).esymm j) (r1 _) (by
      obtain ⟨a, b⟩ := E.cusp_ne hc xv
      simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
      rw [← a, WhittakerUnfolding.esymm_card]; exact Multiset.prod_ne_zero b) (fun j g => by
      rw [Tj_II_comm E kt _ d (gf _), ← (normalisedIntegralInDegree_smul E kt (gf _ g) _).2]
      refine normalisedIntegralInDegree_congr (fun h hh => ?_) d
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [Tj_const_mul, (hecke_eigen_and_top_hecke_eq_central_translate hF E kt (hN x xv).2 hh (rk h)).1]; ring) (fun g h hh hd => by
      have ha := (mem_Kg_iff_integral_and_inv_integral.1 hh).1 0 0
      have e1 : rm x h *ᵥ Pi.single 0 1 = Pi.single 0 (red x (h.val 0 0)) := funext fun i => by
        rw [mulVec_single_one, Pi.single_apply]
        split_ifs with e
        · subst e; rfl
        · exact ((WhittakerUnfolding.red_eq hu ((mem_Kg_iff_integral_and_inv_integral.1 hh).1 i 0) (zero_mem _)).2 (by simpa [Lo.IsDivisibleByUniformizerPow] using hd i e)).trans WhittakerUnfolding.red_zero
      have hv : x.1.valuation (h.val 0 0) = 1 := by
        refine le_antisymm ((x.1.valuation_le_one_iff _).2 ha) (not_lt.mp fun e => ?_)
        rw [(WhittakerUnfolding.red_eq hu ha (zero_mem _)).2 (by simpa using (hu _).2 e), WhittakerUnfolding.red_zero, Pi.single_zero] at e1
        have := congrFun (congrArg (rm x h⁻¹ *ᵥ ·) e1) 0
        simp only [mulVec_mulVec, (WhittakerUnfolding.residueMatrix_mul_inv_and_inv_mul hh).2] at this
        simp at this
      have h0 : h.val 0 0 ≠ 0 := fun e => by simp [e] at hv
      let σ : GL (Fin (k + 1)) K := GeneralLinearGroup.mkOfDetNeZero (diagonal fun _ => h.val 0 0) (by simp [h0])
      have σ1 : σ ∈ Kx _ x := mem_maximalCompact_of_integral_of_valuation_det (fun a b => by
        change diagonal _ a b ∈ _
        rw [diagonal_apply]; split_ifs; exacts [ha, zero_mem _]) (by simp [σ, hv])
      have σ2 : ∀ y, σ * y = y * σ := fun y => Units.ext (by ext a b; simp [σ, mul_comm])
      have e2 : rm x σ *ᵥ Pi.single 0 1 = Pi.single 0 (red x (h.val 0 0)) := funext fun i => by
        rw [mulVec_single_one, Pi.single_apply]
        change red x (diagonal _ i 0) = _
        rw [diagonal_apply]
        split_ifs; exacts [rfl, WhittakerUnfolding.red_zero]
      rw [← r2 _ _ g h hh (col_K hF hh (sm (one_mem _)) (sm ha) (by rw [sr, sr, WhittakerUnfolding.red_one, e1])),
        ← r2 _ _ (h * g) σ σ1 (col_K hF σ1 (sm (one_mem _)) (sm ha) (by rw [sr, sr, WhittakerUnfolding.red_one, e2])), σ2, r1 _ _ _ σ1]) (fun a a0 a1 => by
      have s0 : 0 ≤ ∑ i, (-a) i := Finset.sum_nonneg fun i _ => by have := a1 i; simp only [Pi.neg_apply]; omega
      have i1 : ∀ b : Fin (k + 1) → ℤ, (∀ i, 0 ≤ b i) → Lo.Int x.1 (Lo.pw (F.pi x) b) := fun b hb i j => by
        rw [WhittakerUnfolding.uniformizerDiagonal_val₃, diagonal_apply]; split_ifs; exacts [(hu.zpow _).2 (hb i), zero_mem _]
      have p1 : Lo.pw (F.pi x) (1 : Fin (k + 2) → ℤ) = bG (Lo.pw (F.pi x) 1) 0 (F.pi x) := by rw [pw_eq_bG]; simp only [Pi.one_apply, zpow_one]; rfl
      have t := fun d => theta_zero hF E kt hx p hz h0 d (∑ i, (-a) i).toNat (bG (Lo.pw (F.pi x) (-a)) (Pi.single 0 1) 1)
        ⟨int_bG_iff.2 ⟨i1 _ fun i => by have := a1 i; simp only [Pi.neg_apply]; omega, sm (one_mem _), one_mem _⟩, by
          change x.1.valuation (bl _ _ _).det = _
          rw [det_blockTriangular, WhittakerUnfolding.det_pw_eq_zpow_sum, Units.val_one, one_mul, map_zpow₀, ← zpow_natCast, Int.toNat_of_nonneg s0]⟩ (by
          have := i1 (1 + a) fun i => by have := a1 i; simp only [Pi.add_apply, Pi.one_apply]; omega
          rw [bG_inv_eq, p1, bG_mul_bG, int_bG_iff, WhittakerUnfolding.pw_inv_eq_pw_neg, neg_neg, mulVec_smul, mulVec_mulVec, ← Units.val_mul, ← WhittakerUnfolding.uniformizerDiagonal_add]
          refine ⟨this, fun i => ?_, by simpa using (hu.zpow 1).2 zero_le_one⟩
          simpa using this i 0)
      have := II_mul_right_eq_zero E kt (fun d => by
        rw [mul_comm]; exact hasFiniteMassInDegree_mul E kt (p.au hF E (ad_single _ _)).choose_spec (exists_isC0_of_ec ec).choose_spec d) t (ad_single x (Lo.pw (F.pi x) a)) d
      refine Eq.trans (normalisedIntegralInDegree_congr (fun h hh => ?_) d) this
      simp only [Pi.mul_apply]
      rw [mul_comm, p.rx hF E hx hh]
      rw [mul_assoc, up_eq, bG_mul_bG, ← WhittakerUnfolding.uniformizerDiagonal_add, add_neg_cancel, WhittakerUnfolding.uniformizerDiagonal_zero₂, col_eq]
      convert (Kx (k + 2) x).one_mem using 1
      rw [inv_mul_eq_one, mul_one]; congr 1; funext i
      rw [WhittakerUnfolding.uniformizerDiagonal_val₃]
      by_cases e : i = 0
      · subst e; simp [a0]
      · simp [e])
  obtain ⟨u, u1, u2⟩ := WhittakerUnfolding.trans_col hξ 0 one_ne_zero
  have := r2 _ _ (u⁻¹ * g) u u1 (col_K hF u1 (sm (one_mem _)) (fun i => WhittakerUnfolding.lift_mem (ξ i)) (by simp only [sr, WhittakerUnfolding.red_one, u2, WhittakerUnfolding.red_lift]))
  rw [z, mul_inv_cancel_left] at this
  exact this

theorem caseB (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (hx : x ∉ F.T) (p : TwoSumInvariances F w U) (hz : ∀ h, IsAdelicFamily h → U (Pi.mulSingle x 1) h = 0)
    (hB : ¬ CaseA F x k A η) {φ : Fam ka K (k + 1) → Om} (h : Dat F {F.v, x} A η φ) (d : ℤ) {ξ} (hξ : ξ ≠ 0) :
    NormalisedIntegralInDegree d ((fun g => DD F x U g ξ) * φ) = 0 := by
  simp only [CaseA, not_forall] at hB
  obtain ⟨f, f1, f2, f3⟩ := hB
  obtain ⟨ι, s, u, rfl, u2⟩ := sph_decomp hF E kt f1 f2
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero f3
  obtain ⟨⟨A', a⟩, b⟩ := u2 j
  refine orth E kt (S := {x}) (by simpa using (ne_and_notMem_of_notMem_places hx).1.symm) (ex_off hF (ne_and_notMem_of_notMem_places hx).2) (N := lvl F x) (fun V hV => ?_)
    (au_top_of_isC0_of_adelic_cst E.cst (isC0_lvl_DD hF E kt p hx ξ)) (by rw [inv_inv]; exact scT_DD hF E p ξ) b hj (dat_simpleSupercuspidalType hF E a) (eigenCondition_of_formData h) d fun y hy => ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hV
    simp [lvl, hV.1, hV.2]
  · have e : y = Pi.mulSingle x (y x) := funext fun V => by
      by_cases e : V = x
      · subst e; simp
      · rw [Pi.mulSingle_eq_of_ne e, hy V (by simpa using e)]
    rw [e, ← caseB1 hF E kt hx p hz a hj d hξ (y x)]
    exact normalisedIntegralInDegree_congr (fun g hg => by simp only [Pi.mul_apply, DD, tr_ad hg]) d
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
