import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointPeriods.Characters
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointPeriods.Descent

noncomputable section
open scoped Matrix Classical
namespace ArtinAllFieldsProofs.BasePointCharacterPeriods
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.CrystallinePath PadicHodge

variable {p : ℕ} [Fact p.Prime]

theorem h_eq (C : Const p) (i : Fin C.N) : C.h i = (C.κ : ℤ) * ((C.b : ℤ) - (i.val : ℤ)) := rfl

theorem h_anti (C : Const p) {i j : Fin C.N} (h : i.val < j.val) : C.h j < C.h i := by
  rw [h_eq, h_eq]
  refine mul_lt_mul_of_pos_left ?_ (Int.natCast_pos.2 C.κ_pos)
  omega

theorem h_inj (C : Const p) : Function.Injective C.h := fun i j e => by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact absurd e.symm (h_anti C h).ne
  · exact Fin.ext h
  · exact absurd e (h_anti C h).ne

theorem basePointWeight_strictMono (C : Const p) (w : ℕ) (δ : Γ p) : StrictMono (wt6 C w δ) := fun i j hij => by
  have hj : j ≠ 0 := by rintro rfl; exact absurd hij (by simp)
  have := h_anti C hij
  simp only [wt6, hodge, hj, false_and, if_false, sub_zero]
  split_ifs <;> omega

theorem k_nonneg (C : Const p) : C.h (Fin.last _) < C.h 0 :=
  h_anti C (by have := C.two_le; simp; omega)

theorem kk_cast_eq_first_sub_last (C : Const p) : (kk C : ℤ) = C.h 0 - C.h (Fin.last _) :=
  Int.toNat_of_nonneg (by have := k_nonneg C; omega)

theorem characterWeight_sub_sum_smallest_weights (C : Const p) (w i : ℕ) (δ : Γ p) (h1 : 1 ≤ i) (hN : i ≤ C.N) :
    ew6 C w i δ - PeriodModule.partialWeightSum (wt6 C w δ) i = if i = C.N then 0 else (kk C : ℤ) := by
  have e : ∀ l : Fin C.N, htPsi C w (swapFirstLast C l) δ - wt6 C w δ l = C.h l - C.h (swapFirstLast C l) := fun l => by
    have : swapFirstLast C l = Fin.last _ ↔ l = 0 := by
      rw [swapFirstLast, ← Equiv.eq_symm_apply]; simp
    simp only [htPsi, wt6, hodge, this]
    ring
  rw [ew6, PeriodModule.partialWeightSum, ← Finset.sum_sub_distrib]
  by_cases hi : i = C.N
  · rw [if_pos hi, Finset.sum_congr rfl (g := fun l => C.h l - C.h (swapFirstLast C l)) fun l _ => ?_, Finset.sum_sub_distrib,
      Equiv.sum_comp (swapFirstLast C) C.h, sub_self]
    rw [if_pos (hi ▸ l.isLt), if_pos (hi ▸ l.isLt), e]
  · rw [if_neg hi, kk_cast_eq_first_sub_last, Finset.sum_eq_single (0 : Fin C.N)]
    · have h0 : ((0 : Fin C.N) : ℕ) < i := by rw [Fin.val_zero]; omega
      rw [if_pos h0, if_pos h0, e, swapFirstLast, Equiv.swap_apply_left]
    · intro l _ l0
      by_cases hl : l.val < i
      · rw [if_pos hl, if_pos hl, e, swapFirstLast, Equiv.swap_apply_of_ne_of_ne l0, sub_self]
        rintro rfl
        rw [Fin.val_last] at hl
        simp only [Const.N] at hi hN
        omega
      · rw [if_neg hl, if_neg hl, sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem norm_root (C : Const p) (K : ArtinSoluble.L.PField p) (w : ℕ) (j : Fin C.N) :
    ‖rootPsi C K w (basePointMarks C K) j‖ = (p : ℝ) ^ ((resDeg K : ℤ) * (C.h j + if j = Fin.last _ then ((w / 2 : ℕ) : ℤ) else 0)) := by
  have np : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)) p, PadicAlgCl.norm_extends, Padic.norm_p]
  have n1 : ‖(1 + (p : Qp p))‖ = 1 := by
    have hp : ‖(p : Qp p)‖ < 1 := by
      rw [np]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hp.ne'), norm_one,
      max_eq_left hp.le]
  have nz : ∀ l, ‖basePointMarks C K l‖ = 1 := fun l => by simp [basePointMarks, zs, norm_pow, n1]
  rw [rootPsi]
  by_cases hj : j = Fin.last _
  · rw [if_pos hj, if_pos hj, norm_mul, nz, mul_one, norm_zpow, np, inv_zpow', neg_neg, hj]
  · rw [if_neg hj, if_neg hj, norm_mul, nz, mul_one, norm_zpow, np, inv_zpow', neg_neg, add_zero]

theorem root_inj (C : Const p) (K : ArtinSoluble.L.PField p) {w : ℕ} (hf : 0 < resDeg K) (h2 : 2 ∣ w)
    (hw : w = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w) : Function.Injective (rootPsi C K w (basePointMarks C K)) := fun i j e => by
  have e1 := congrArg norm e
  rw [norm_root, norm_root] at e1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e2 := mul_left_cancel₀ (Int.natCast_pos.2 hf).ne' (zpow_right_injective₀ (zero_lt_one.trans p1) p1.ne' e1)
  rcases hw with rfl | hw
  · simp at e2; exact h_inj C e2
  obtain ⟨v, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left v two_pos] at e2
  have le : ∀ l : Fin C.N, C.h l ≤ C.h 0 := fun l => by
    rcases Nat.eq_zero_or_pos l.val with h | h
    · exact le_of_eq (congrArg C.h (Fin.ext h))
    · exact (h_anti C (i := 0) (by simpa using h)).le
  have := le i; have := le j
  push_cast at hw
  by_cases hi : i = Fin.last _ <;> by_cases hj : j = Fin.last _
  · rw [hi, hj]
  · rw [if_pos hi, if_neg hj, hi] at e2; omega
  · rw [if_neg hi, if_pos hj, hj] at e2; omega
  · rw [if_neg hi, if_neg hj, add_zero, add_zero] at e2; exact h_inj C e2

theorem prod_roots (C : Const p) (K : ArtinSoluble.L.PField p) (w : ℕ) (z : Fin C.N → PadicAlgCl p) :
    (∏ i, (Polynomial.X - Polynomial.C (psiRoots C K w z i))) =
      ∏ i, (Polynomial.X - Polynomial.C (rootPsi C K w z i)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (f := fun i : Fin (2 * C.b + 1) => (Polynomial.X - Polynomial.C (rootPsi C K w z i))),
    mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h : (Fin.castSucc i) ≠ Fin.last _ := (Fin.castSucc_lt_last i).ne
    simp [psiRoots, rootPsi, h]
    rfl
  · simp [psiRoots, rootPsi]

theorem k0_le {F : ArtinSoluble.L.PField p} (C : Const p) (h : UnramifiedQuadraticBase C ≤ F) {x : Qp p} (hx : x ∈ K0 p) : x ∈ F :=
  h ((ArtinAllFieldsProofs.LubinTateCrystallineCharacter.k0_eq C) ▸ hx)

theorem psi_mem (C : Const p) (E : ArtinSoluble.L.PField p) (hE : UnramifiedQuadraticBase C ≤ E) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ)
    {u : Fin C.N → Γ p → (Qp p)ˣ} (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ)
    (j : Fin C.N) {g : Γ p} (hg : g ∈ H0 p) : (twistedOrdinaryCharacter C χ u w j g : Qp p) ∈ E := by
  have he : ((DworkFamily.St.localCyclotomicCharacter g : (Qp p)ˣ) : Qp p) ∈ E := IntermediateField.algebraMap_mem E _
  simp only [twistedOrdinaryCharacter, Units.val_mul, Units.val_zpow_eq_zpow_val]
  refine mul_mem (mul_mem (zpow_mem he _) (k0_le C hE ((hu j).val g hg))) ?_
  split_ifs
  · rw [Units.val_pow_eq_pow_val]; exact pow_mem (k0_le C hE (hχ.val g hg)) _
  · exact one_mem E

def etaQ (C : Const p) (χ : Γ p → (Qp p)ˣ) (u : Fin C.N → Γ p → (Qp p)ˣ) (w i : ℕ) (g : Γ p) : (Qp p)ˣ :=
  ∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (swapFirstLast C l) g else 1

theorem exists_pow_eq_prod_rootPsi_chrB_eta (C : Const p) (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] (hK : UnramifiedQuadraticBase C ≤ K)
    {w : ℕ} (hw : 2 ∣ w) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (i : ℕ) :
    ∃ b, b ^ resDeg K = ∏ l, (if l.val < i then rootPsi C K w (basePointMarks C K) (swapFirstLast C l) else 1) ∧
      SemistableCompatibility.IsIntegralCrystallineCharacter K.fixingSubgroup (etaQ C χ u w i) b (ew6 C w i) := by
  choose b hb hB using exists_pow_eq_rootPsi_chrB_psi C K hK hw hχ hu
  refine ⟨∏ l : Fin C.N, if l.val < i then b (swapFirstLast C l) else 1, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs
    · exact hb _
    · exact one_pow _
  · have h := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_prod (Finset.univ : Finset (Fin C.N)) (fix_open K)
      (ψ := fun l => if l.val < i then twistedOrdinaryCharacter C χ u w (swapFirstLast C l) else 1)
      (b := fun l => if l.val < i then b (swapFirstLast C l) else 1)
      (e := fun l => if l.val < i then htPsi C w (swapFirstLast C l) else 0) fun l _ => by
        split_ifs
        · exact hB _
        · exact EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_one (fix_open K)
    convert h using 1
    · funext g
      simp [etaQ, Finset.prod_apply, ite_apply]
    · funext δ
      simp [ew6, Finset.sum_apply, ite_apply]

theorem lift_u {F : ArtinSoluble.L.PField p} {x : (Qp p)ˣ} (hx : (x : Qp p) ∈ F) (h1 : ‖(x : Qp p)‖ ≤ 1)
    (h2 : ‖((x⁻¹ : (Qp p)ˣ) : Qp p)‖ ≤ 1) : ∃ y : (OE F)ˣ, ((y : OE F) : Qp p) = x := by
  refine ⟨⟨⟨x, hx, h1⟩, ⟨((x⁻¹ : (Qp p)ˣ) : Qp p), ?_, h2⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩, rfl⟩
  rw [Units.val_inv_eq_inv_val]; exact inv_mem hx

theorem eta_val (C : Const p) (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] (hK : UnramifiedQuadraticBase C ≤ K)
    {F : ArtinSoluble.L.PField p} (hF : UnramifiedQuadraticBase C ≤ F) {w : ℕ} (hw : 2 ∣ w) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ)
    {u : Fin C.N → Γ p → (Qp p)ˣ} (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (i : ℕ)
    {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    ((toIntegralUnit F (etaQ C χ u w i g) : OE F) : Qp p) = etaQ C χ u w i g := by
  obtain ⟨b, -, hB⟩ := exists_pow_eq_prod_rootPsi_chrB_eta C K hK hw hχ hu i
  have hm : (etaQ C χ u w i g : Qp p) ∈ F := by
    rw [etaQ, Units.coe_prod]
    refine prod_mem fun l _ => ?_
    split_ifs
    · exact psi_mem C F hF hχ hu w _ (fix_le C hK hg)
    · exact one_mem F
  have n1 := hB.2.1 g hg 0 0
  have n2 := (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_inv hB).2.1 g hg 0 0
  simp only [SemistableCompatibility.ch1, dgL, Pi.inv_apply] at n1 n2
  have hex := lift_u hm (by simpa using n1) (by simpa using n2)
  rw [toIntegralUnit, dif_pos hex]
  exact hex.choose_spec

theorem rep_val {C : Const p} {F : ArtinSoluble.L.PField p} {H : Subgroup (Γ p)} {V : LRep p C.N} (hr : IsRepL H V)
    (hE : ∀ g ∈ H, ∀ a b, (V g).val a b ∈ F) (hn : ∀ g ∈ H, ∀ a b, ‖(V g).val a b‖ ≤ 1) {g : Γ p} (hg : g ∈ H) :
    (integralModelRepresentation C F V g).val.map Subtype.val = (V g).val := by
  have e := congrArg Units.val (PeriodModule.WedgeCloseness.toQpBarRep_integralModel hr hE hn g hg)
  have hex : ∃ Y : GL (Fin C.N) (OE F), Y.val.map Subtype.val = (V g).val :=
    ⟨PeriodModule.WedgeCloseness.lg hr hE hn g, e⟩
  rw [integralModelRepresentation, toIntegralMatrix, dif_pos hex]
  exact hex.choose_spec

theorem main (C : Const p) (𝒦 : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : ArtinSoluble.L.PField p)
    [FiniteDimensional ℚ_[p] E] (w₀ : ℕ) (V : LRep p C.N) (χ : Γ p → (Qp p)ˣ) (u : Fin C.N → Γ p → (Qp p)ˣ)
    (h𝒦 : ArtinAllFieldsProofs.CrystallinePath.Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V) (hco : ∀ g ∈ H0 p, ∀ a b, (V g).val a b ∈ K0 p) (hχ : IsChi χ)
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1)))
    (i : ℕ) (h1 : 1 ≤ i) (hN : i ≤ C.N) :
    PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (integralModelRepresentation C E V h).val) (integralPartialCharacterProduct C E χ u w₀ i)) (AlgHom.id ℤ_[p] (OE E)) (kk C) (kB6 C E i) := by
  set H := 𝒦.fixingSubgroup with hH
  have ho : IsOpen (H : Set (Γ p)) := fix_open 𝒦
  have hl : H ≤ H0 p := fix_le C h𝒦.1
  have h2 := w_even C hV.wt.1
  obtain ⟨F₀, fd₀, hB₀⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big ho
  let E' : ArtinSoluble.L.PField p := E ⊔ F₀
  have : FiniteDimensional ℚ_[p] E' := IntermediateField.finiteDimensional_sup E F₀
  have hle : E ≤ E' := le_sup_left
  have hB : PeriodModule.Big H E' := fun a ha γ => le_sup_right (a := E) (hB₀ a ha γ)
  have hE' : UnramifiedQuadraticBase C ≤ E' := hE.trans hle
  have hc := hV.crys.1
  have hr : IsRepL H V := hc.1
  have hn : ∀ g ∈ H, ∀ a b, ‖(V g).val a b‖ ≤ 1 := fun g hg a b => by
    have := hV.one g hg a b
    rw [Matrix.sub_apply] at this
    have p1 : ‖(p : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ p
    have : (V g).val a b = ((V g).val a b - (1 : Matrix _ _ (Qp p)) a b) + (1 : Matrix _ _ (Qp p)) a b := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_trans ‹_› p1) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have mF : ∀ {F : ArtinSoluble.L.PField p}, UnramifiedQuadraticBase C ≤ F → ∀ g ∈ H, ∀ a b, (V g).val a b ∈ F :=
    fun hF g hg a b => k0_le C hF (hco g (hl hg) a b)
  set ρ' := PeriodModule.WedgeCloseness.lg hr (mF hE') hn
  set η' : Γ p → (OE E')ˣ := integralPartialCharacterProduct C E' χ u w₀ i
  have eρ : ∀ g ∈ H, V g = toL ρ' g := fun g hg => (PeriodModule.WedgeCloseness.toQpBarRep_integralModel hr (mF hE') hn g hg).symm
  have eη : ∀ g ∈ H, SemistableCompatibility.ch1 (etaQ C χ u w₀ i) g = PeriodModule.chL η' g := fun g hg => by
    refine Units.ext (Matrix.ext fun a b => ?_)
    simp only [SemistableCompatibility.ch1, PeriodModule.chL, dgL]
    have := eta_val C 𝒦 h𝒦.1 hE' h2 hχ hu i hg
    show Matrix.diagonal _ a b = Matrix.diagonal _ a b
    congr 1
    funext _
    exact this.symm
  obtain ⟨bη, ebη, hη⟩ := exists_pow_eq_prod_rootPsi_chrB_eta C 𝒦 h𝒦.1 h2 hχ hu i
  have hrd := isResidueDegree_resDeg 𝒦
  obtain ⟨A₀, hA, hcp⟩ := hV.roots
  have hA' : EichlerShimuraIwahori.HasFrobeniusMatrix H V (resDeg 𝒦) A₀ := PeriodModule.WedgeCloseness.frobeniusMatrix_congr₄ (fun g hg => by
    simp only [ArtinAllFieldsProofs.CrystallinePath.toL]
    have hg' : ∀ x ∈ 𝒦, g x = x := (IntermediateField.mem_fixingSubgroup_iff 𝒦 g).1 hg
    have hd : (V g).val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero (V g)
    rw [dif_pos hg, dif_pos (isUnit_iff_ne_zero.2 hd)]
    exact Units.ext rfl) hA
  set a : Fin C.N → Qp p := fun l => rootPsi C 𝒦 w₀ (basePointMarks C 𝒦) (swapFirstLast C l)
  have hcp' : A₀.charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l)) := by
    rw [hcp, prod_roots, ← Equiv.prod_comp (swapFirstLast C)]
  have hd : ∀ δ, PhiModuleTheory.T.DBs V δ (wt6 C w₀ δ) := fun δ => by
    obtain ⟨v, hv⟩ := PhiModuleTheory.T.DeRhamEigenbasisOfInvariant.exists_dBs_of_deR (PadicHodge.W.deRham_of_crystalline hc) δ
    have e := PadicHodge.W.hasHodgeTateWeights_unique ((PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hv).has hr) (hV.crys.2 δ)
    obtain ⟨π, hπ⟩ := PeriodModule.WeightCountPermutation.perm_of v (wt6 C w₀ δ) (basePointWeight_strictMono C w₀ δ).injective e
    exact hπ ▸ PeriodModule.WeightCountPermutation.deRhamBasis_comp_equiv π hv
  have key := PeriodModule.wCrisK1_of p (PeriodModule.perTr p) (PeriodModule.phiF p) (PeriodModule.ordP p) E' H C.N (kk C) (resDeg 𝒦) i ρ' η' A₀ a
    (wt6 C w₀) (ew6 C w₀ i) (fun σ => kB6 C E i (PeriodModule.BaseCoefficientField.rs hle σ)) hB (PeriodModule.WedgeCloseness.rp_lg_val hr (mF hE') hn)
    (PeriodModule.WedgeCloseness.crys_congr eρ hc) hrd (PeriodModule.WedgeCloseness.frobeniusMatrix_congr₄ eρ hA') hcp'
    ((root_inj C 𝒦 hrd.1.1 h2 hV.wt.2.1).comp (swapFirstLast C).injective) h1 hN
    (PeriodModule.WedgeCloseness.crys_congr eη hη.1)
    (PeriodModule.WedgeCloseness.frobeniusMatrix_congr₄ eη (ebη ▸ hη.2.2.2.2 H le_rfl ho (resDeg 𝒦) hrd))
    (fun δ => ⟨(basePointWeight_strictMono C w₀ δ).monotone, PeriodModule.CoefficientInclusion.deRhamBasis_congr_of_isOpen ho eρ (hd δ)⟩)
    (fun δ => PeriodModule.CoefficientInclusion.deRhamBasis_congr_of_isOpen ho eη (hη.2.2.2.1 δ))
    (fun δ => by
      have := characterWeight_sub_sum_smallest_weights C w₀ i δ h1 hN
      split_ifs at this <;> omega)
    (fun δ σ _ => by
      have := characterWeight_sub_sum_smallest_weights C w₀ i δ h1 hN
      simp only [kB6]
      split_ifs at this ⊢ with h3 h4 <;> simp_all <;> omega)
  refine has_desc hle (V' := PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) η') (fun g hg => ?_) key
  refine (PeriodModule.WedgePeriodBaseChange.wdg_map_inc_eq hle i (integralModelRepresentation C E V) ρ' (integralPartialCharacterProduct C E χ u w₀ i) η' (fun g hg => ?_) (fun g hg => ?_) g hg).symm
  · ext a b
    have e1 := congrFun (congrFun (rep_val hr (mF hE) hn hg) a) b
    have e2 : (V g).val a b = (toL ρ' g).val a b := by rw [← eρ g hg]
    exact e2.symm.trans e1.symm
  · refine Subtype.ext ?_
    exact (eta_val C 𝒦 h𝒦.1 hE' h2 hχ hu i hg).trans (eta_val C 𝒦 h𝒦.1 hE h2 hχ hu i hg).symm

end ArtinAllFieldsProofs.BasePointCharacterPeriods
