import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.FormSpace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)
variable {R : Finset (P ka K)} {A : Sat ka K Om} {η : Om}

def pb (hF : F.IsAdmissibleAdditiveCharacterFrame) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) : AddChar (Lo.κ x.1) Om where
  toFun := residueAdditiveCharacter F x
  map_zero_eq_one' := by
    have := WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr (zero_mem _)
    rwa [WhittakerUnfolding.red_zero, zero_div, WhittakerUnfolding.ps_zero] at this
  map_add_eq_mul' a b := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective b
    rw [← map_add, ← WhittakerUnfolding.red_coe, ← WhittakerUnfolding.red_coe, ← WhittakerUnfolding.red_coe, WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr a.2, WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr b.2, WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr (a + b).2,
      ← WhittakerUnfolding.ps_add, ← add_div]; rfl

theorem char_sum {L : Type} [Field L] [Fintype L] (χ : AddChar L Om) (hχ : ∃ a, χ a ≠ 1) (z : Fin k → L) :
    ∑ ξ, χ (z ⬝ᵥ ξ) = if z = 0 then (Nat.card L : Om) ^ k else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    obtain ⟨a, ha⟩ := hχ
    let f : (Fin k → L) →+ L := ⟨⟨fun ξ => z ⬝ᵥ ξ, by simp⟩, dotProduct_add z⟩
    refine AddChar.sum_eq_zero_of_ne_one (ψ := χ.compAddMonoidHom f) (AddChar.ne_one_iff.2 ⟨Pi.single i (a / z i), ?_⟩)
    change χ (z ⬝ᵥ _) ≠ 1
    rwa [dotProduct_single, mul_div_cancel₀ _ hi]

theorem fourierTransform_fourierTransform_neg_eq_card_pow_smul (hF : F.IsAdmissibleAdditiveCharacterFrame) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) (s : ℤˣ) (φ : ResidueVectorForm Om x k) :
    Cv.FT F x s (Cv.FT F x (-s) φ) = ((Nat.card (Lo.κ x.1) : Om) ^ (k + 1)) • φ := by
  have := fr.1
  have := Fintype.ofFinite (Lo.κ x.1)
  funext g y
  have hs : (((s : ℤ) : Lo.κ x.1)) ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have e : ∀ z, ∑ ξ, residueAdditiveCharacter F x (((s : ℤ) : Lo.κ x.1) * (y ⬝ᵥ ξ)) * (residueAdditiveCharacter F x ((((-s : ℤˣ) : ℤ) : Lo.κ x.1) * (ξ ⬝ᵥ z)) * φ g z) =
      if y = z then (Nat.card (Lo.κ x.1) : Om) ^ (k + 1) * φ g z else 0 := fun z => by
    obtain ⟨a, a1, a2⟩ := fr.2.2.2.2.2
    have := char_sum (pb hF fr) ⟨red x a, (WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr a1).trans_ne a2⟩ (((s : ℤ) : Lo.κ x.1) • (y - z))
    simp only [smul_eq_zero, hs, false_or, sub_eq_zero] at this
    rw [← ite_zero_mul, ← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← mul_assoc]; congr 1
    refine ((pb hF fr).map_add_eq_mul _ _).symm.trans ?_
    congr 1; simp [dotProduct_comm ξ, mul_sub, sub_eq_add_neg, mul_add]
  simp only [Cv.FT, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]; simp [-Units.val_neg, e]

variable (F x k) in
def FourierTransformLinearMap [Fintype (Lo.κ x.1)] (s : ℤˣ) : ResidueVectorForm Om x k →ₗ[Om] ResidueVectorForm Om x k where
  toFun := Cv.FT F x s
  map_add' a b := by funext g y; simp [Cv.FT, finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by funext g y; simp [Cv.FT, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_left_comm]

theorem finsum_mem_add_distrib_of_finite {ι : Type} {p : ι → Prop} (hp : {i | p i}.Finite) (a b : ι → Om) :
    ∑ᶠ (i) (_ : p i), (a i + b i) = ∑ᶠ (i) (_ : p i), a i + ∑ᶠ (i) (_ : p i), b i := finsum_mem_add_distrib hp
variable (x k) in
def RpL (E : EnF F) (n : ℕ) : ResidueVectorForm Om x k →ₗ[Om] ResidueVectorForm Om x k where
  toFun := Cv.ResidueVectorHeckeSum F x n
  map_add' _ _ := funext fun _ => funext fun _ => finsum_mem_add_distrib_of_finite (finite_quotient_of_length E x n) _ _
  map_smul' c _ := funext fun _ => funext fun _ => (mul_finsum_mem (s := {c | Lo.Len x.1 (F.pi x) (Quotient.out c) n}) _ c).symm
variable (x k) in
def RmL (E : EnF F) (n : ℕ) : ResidueVectorForm Om x k →ₗ[Om] ResidueVectorForm Om x k where
  toFun := ResidueFormHeckeOperator F x n
  map_add' _ _ := funext fun _ => funext fun _ => finsum_mem_add_distrib_of_finite (WhittakerUnfolding.finite_cosets_length_and_inv_length E.p.zm (E.loc x).2.choose_spec.1 n).2 _ _
  map_smul' c _ := funext fun _ => funext fun _ => (mul_finsum_mem (s := {c | Lo.Len x.1 (F.pi x) (Quotient.out c)⁻¹ n}) _ c).symm
variable (Om x k) in
def argNegLinearMap : ResidueVectorForm Om x k →ₗ[Om] ResidueVectorForm Om x k := ⟨⟨fun φ g ξ => φ g (-ξ), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem rm0 {φ : ResidueVectorForm Om x k} (h : IsMulVecEquivariant φ) : ResidueFormHeckeOperator F x 0 φ = φ := by
  funext g ξ
  have e : ∀ c : GL (Fin (k + 1)) K ⧸ Kx _ x, Lo.Len x.1 (F.pi x) (Quotient.out c)⁻¹ 0 ↔ c.out ∈ Kx _ x := fun c =>
    ⟨fun h => inv_mem_iff.1 (mem_maximalCompact_of_integral_of_valuation_det h.1 (by simpa using h.2)), fun h => ⟨(mem_Kg_iff_integral_and_inv_integral.1 h).2, by rw [pow_zero]; exact WhittakerUnfolding.valuation_det_eq_one_of_mem_Kg (inv_mem h)⟩⟩
  have e2 : ∀ c : GL (Fin (k + 1)) K ⧸ Kx _ x, c.out ∈ Kx _ x ↔ c = ((1 : GL (Fin (k + 1)) K) : _ ⧸ Kx _ x) := fun c => by
    conv_rhs => rw [← c.out_eq', eq_comm]
    exact (QuotientGroup.eq.trans (by simp)).symm
  simp only [ResidueFormHeckeOperator, e, e2, finsum_cond_eq_left, lc]
  have := (e2 _).2 rfl
  rw [h g _ this, mulVec_mulVec]
  exact congrArg (φ g) ((congrArg (· *ᵥ ξ) (WhittakerUnfolding.residueMatrix_mul_inv_and_inv_mul this).1).trans (one_mulVec _))

theorem LYm_iff_apply_zero_and_eqM {φ : ResidueVectorForm Om x k} : LYm x φ ↔ (∀ g, φ g 0 = 0) ∧ IsMulVecEquivariant φ :=
  and_congr_right fun _ => ⟨fun h g u ⟨v, e⟩ ξ => by rw [← e, WhittakerUnfolding.rm_map_eq_map_residue]; exact h g v ξ, fun h g v ξ => (h g _ ⟨v, rfl⟩ ξ).trans (by rw [WhittakerUnfolding.rm_map_eq_map_residue])⟩
theorem eqM_argNegLinearMap {φ : ResidueVectorForm Om x k} (h : IsMulVecEquivariant φ) : IsMulVecEquivariant (argNegLinearMap Om k x φ) := fun g u hu ξ => (h g u hu (-ξ)).trans (by rw [mulVec_neg]; rfl)
theorem Rm_argNegLinearMap (n : ℕ) (φ : ResidueVectorForm Om x k) : ResidueFormHeckeOperator F x n (argNegLinearMap Om k x φ) = argNegLinearMap Om k x (ResidueFormHeckeOperator F x n φ) := by
  funext g ξ
  change _ = ResidueFormHeckeOperator F x n φ g (-ξ)
  simp only [ResidueFormHeckeOperator, mulVec_neg]; rfl
theorem FT_argNegLinearMap (s : ℤˣ) (φ : ResidueVectorForm Om x k) : Cv.FT F x s (argNegLinearMap Om k x φ) = argNegLinearMap Om k x (Cv.FT F x s φ) := by
  funext g y
  change _ = Cv.FT F x s φ g (-y)
  rw [Cv.FT, Cv.FT, ← finsum_comp_equiv (Equiv.neg _)]
  simp [argNegLinearMap]
theorem argNegLinearMap_pow_apply (n : ℕ) (φ : ResidueVectorForm Om x k) (g ξ) : (argNegLinearMap Om k x ^ n) φ g ξ = φ g ((-1 : Lo.κ x.1) ^ n • ξ) := by
  induction n generalizing ξ with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact (ih _).trans (by simp [pow_succ])

theorem JJ_argNegLinearMap (E : EnF F) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {φ : ResidueVectorForm Om x k} (h : LYm x φ) : ResidueVectorTransform F x (argNegLinearMap Om k x φ) = argNegLinearMap Om k x (ResidueVectorTransform F x φ) := by
  obtain ⟨h0, h1⟩ := LYm_iff_apply_zero_and_eqM.1 h
  funext g y
  have a := WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr h1 h0 g
  have b := WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr (eqM_argNegLinearMap h1) (fun g => by simpa [argNegLinearMap] using h0 g) g
  change _ = ResidueVectorTransform F x φ g (-y)
  by_cases hy : y = 0
  · rw [hy, neg_zero, a.1, b.1]
  obtain ⟨u, hu, rfl⟩ := WhittakerUnfolding.trans_row hy (Fin.last k)
  have m1 : (-1 : GL (Fin (k + 1)) K) ∈ Kx _ x := ⟨-1, Units.ext (by ext i j; simp [one_apply, apply_ite])⟩
  have m2 : rm x (-1 : GL (Fin (k + 1)) K) = -1 := by
    rw [← WhittakerUnfolding.residueMatrix_one₂]; ext i j; exact WhittakerUnfolding.red_neg ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 i j)
  have := a.2 _ (mul_mem m1 hu)
  rw [_root_.mul_inv_rev, inv_neg_one, WhittakerUnfolding.rm_mul_of_mem_Kx (inv_mem hu) m1, m2, mul_neg, mul_one, vecMul_neg, mul_assoc, neg_one_mul, ← mul_neg_one (u * _),
    Pi.mulSingle_mul, ← mul_assoc, h1 _ _ m1, m2, neg_mulVec, one_mulVec] at this
  rw [this, b.2 _ hu]; rfl

def EquivariantLinearMapJ (E : EnF F) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) (C : Submodule Om (Fam ka K (k + 1) → Om)) : ResidueVectorFormsWithValuesIn x C →ₗ[Om] ResidueVectorForm Om x k where
  toFun v := ResidueVectorTransform F x v.1
  map_add' a b := by
    funext g y
    have j := fun v : ResidueVectorFormsWithValuesIn x C => WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr (LYm_iff_apply_zero_and_eqM.1 v.2.1).2 v.2.1.1 g
    simp only [Pi.add_apply]
    by_cases hy : y = 0
    · rw [hy, (j _).1, (j _).1, (j _).1, add_zero]
    · obtain ⟨u, hu, rfl⟩ := WhittakerUnfolding.trans_row hy (Fin.last k)
      rw [(j _).2 u hu, (j _).2 u hu, (j _).2 u hu]; rfl
  map_smul' c a := by
    funext g y
    have j := fun v : ResidueVectorFormsWithValuesIn x C => WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr (LYm_iff_apply_zero_and_eqM.1 v.2.1).2 v.2.1.1 g
    simp only [Pi.smul_apply]
    by_cases hy : y = 0
    · rw [hy, (j _).1, (j _).1, smul_zero]
    · obtain ⟨u, hu, rfl⟩ := WhittakerUnfolding.trans_row hy (Fin.last k)
      rw [(j _).2 u hu, (j _).2 u hu]; rfl

theorem operator_apply_single_last (E : EnF F) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) {φ : ResidueVectorForm Om x k} (h : LYm x φ) (g) : ResidueVectorTransform F x φ g (Pi.single (Fin.last k) 1) =
    φ (g * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1) := by
  simpa [WhittakerUnfolding.residueMatrix_one₂] using (WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr (LYm_iff_apply_zero_and_eqM.1 h).2 h.1 g).2 1 (one_mem _)

variable (F) in
def Lam (g₀ : Fam ka K (k + 1)) (φ : ResidueVectorForm Om x k) (h : GL (Fin (k + 1)) K) (ξ : Fin (k + 1) → Lo.κ x.1) : Om :=
  WhittakerFunctionOfForm F.om F.ψ⁻¹ (fun g => φ g ξ) (g₀ * Pi.mulSingle x h)
theorem lam_tr (E : EnF F) (hx : x ∈ R) {φ φ' : ResidueVectorForm Om x k} {ξ ξ' u} (h : IsCuspidalEigenformOrZero F.sq R A fun g => φ g ξ) (e : ∀ g, φ (g * Pi.mulSingle x u) ξ = φ' g ξ') (g₀ c) :
    Lam F g₀ φ (c * u) ξ = Lam F g₀ φ' c ξ' := by
  rw [Lam, Lam, ← funext e, E.wf_tr h (onS_mulSingle_of_mem hx u), Pi.mulSingle_mul, ← mul_assoc]

theorem chain1 (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (fr : Lo.Fr x.1 (F.pi x) (psA F x)) (hx : x ∈ R) {φ : ResidueVectorForm Om x k} (h : LYm x φ) (h1 : ∀ ξ, IsCuspidalEigenformOrZero F.sq R A fun g => φ g ξ)
    (h2 : ∀ ξ, IsCuspidalEigenformOrZero F.sq R A fun g => ResidueVectorTransform F x φ g ξ) {g₀ : Fam ka K (k + 1)} (g1 : IsAdelicFamily g₀) (g2 : g₀ x = 1) (i : Fin k) :
    Lam F g₀ (Cv.FT F x (-1) (ResidueVectorTransform F x φ)) (Lo.pw (F.pi x) fun b => if i.succ ≤ b then 1 else 0) (Pi.single i.succ 1) =
      (Nat.card (Lo.κ x.1) : Om) ^ (k - i) * Lam F g₀ φ (Lo.pw (F.pi x) fun b => if i.castSucc ≤ b then 1 else 0) (Pi.single i.castSucc 1) := by
  have := fr.1
  have := Fintype.ofFinite (Lo.κ x.1)
  have z : ∀ f : ResidueVectorForm Om x k, (∀ g, f g 0 = 0) → ∀ c, Lam F g₀ f c 0 = 0 := fun f hf c => by
    rw [Lam, funext hf]; exact congrFun (E.WhittakerLinearMap₂ k R A).map_zero _
  obtain ⟨h0, he⟩ := LYm_iff_apply_zero_and_eqM.1 h
  rw [← (E.p.ch K x.1 (F.pi x) Om _ k (WhittakerUnfolding.fr_inv fr)).2 (pb hF fr)⁻¹ (Lam F g₀ φ) (Lam F g₀ (ResidueVectorTransform F x φ)) (fun a => ?_)
    ⟨⟨z _ h0, fun c u ξ => lam_tr E hx (h1 _) (fun g => h.2 g u ξ) _ _⟩, ⟨z _ fun g => (WhittakerUnfolding.residueVectorTransform_vecMul_residueMatrix_inv E.p.ch fr he h0 g).1, fun c u y => lam_tr E hx (h2 _)
      (fun g => by rw [← WhittakerUnfolding.rm_map_eq_map_residue]; exact WhittakerUnfolding.eqP_JJ_of_eqM E.p.ch fr he h0 g _ ⟨u, rfl⟩ y) _ _⟩,
      fun c => (lam_tr E hx (h1 _) (fun g => (operator_apply_single_last E fr h g).symm) _ _).symm⟩ (fun ξ n c hn => ?_) i]
  · have := map_sum (E.WhittakerLinearMap₂ k R A) (fun y => (pb hF fr)⁻¹ (y i.succ) • (⟨_, h2 y⟩ : E.CuspidalEigenspace k R A)) Finset.univ
    simp only [map_smul] at this
    have := congrFun this (g₀ * Pi.mulSingle x (Lo.pw (F.pi x) fun b => if i.succ ≤ b then 1 else 0))
    rw [finsum_eq_sum_of_fintype]
    simp only [Finset.sum_apply] at this
    refine Eq.trans ?_ this
    change WhittakerFunctionOfForm _ _ _ _ = WhittakerFunctionOfForm _ _ _ _
    congr 1; funext g
    simp [Cv.FT, finsum_eq_sum_of_fintype, pb]
  · rw [AddChar.inv_apply', AddChar.inv_apply', ← WhittakerUnfolding.red_coe]; exact congrArg _ (WhittakerUnfolding.residueCharacter_red_eq_div_uniformizer hF fr a.2)
  · simp only [Lam]
    rw [Pi.mulSingle_mul, ← mul_assoc, ← single_comm g2, mul_assoc, (E.wf (h1 ξ)).1.1 _ _ (WhittakerUnfolding.up_single x hn) (ad_mul g1 (ad_single _ _)),
      WhittakerUnfolding.unipotentCharacter_mulSingle, AddChar.inv_apply', AddChar.inv_apply']; rfl
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
