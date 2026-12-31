import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedCoefficientExtension.PolynomialNorm
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
open Polynomial ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]


def T (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : PadicAlgCl p) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  (IntermediateField.adjoin K {ζ}).restrictScalars ℚ_[p]

theorem mem_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ y : (PadicAlgCl p)} : y ∈ T K ζ ↔ y ∈ IntermediateField.adjoin K {ζ} :=
  IntermediateField.mem_restrictScalars _

theorem le_T (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : (PadicAlgCl p)) : K ≤ T K ζ := fun b hb =>
  mem_T.2 ((IntermediateField.adjoin K {ζ}).algebraMap_mem ⟨b, hb⟩)

theorem zeta_mem_T (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : (PadicAlgCl p)) : ζ ∈ T K ζ :=
  mem_T.2 (IntermediateField.mem_adjoin_simple_self K ζ)

theorem map_mem_T {K X : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ) (f : (PadicAlgCl p) →+* (PadicAlgCl p))
    (hK : ∀ b ∈ K, f b ∈ X) (hζ : f ζ ∈ X) {y : (PadicAlgCl p)} (hy : y ∈ T K ζ) : f y ∈ X := by
  obtain ⟨h, -, rfl⟩ := exists_poly K hint (mem_T.1 hy)
  rw [aeval_eq_sum_range, map_sum]
  refine X.sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact X.mul_mem (hK _ (h.coeff i).2) (pow_mem hζ i)

theorem map_eq_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ) (f : (PadicAlgCl p) →+* (PadicAlgCl p))
    (hK : ∀ b ∈ K, f b = b) (hζ : f ζ = ζ) {y : (PadicAlgCl p)} (hy : y ∈ T K ζ) : f y = y := by
  obtain ⟨h, -, rfl⟩ := exists_poly K hint (mem_T.1 hy)
  rw [aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hζ]
  exact congrArg (· * ζ ^ i) (hK _ (h.coeff i).2)

theorem T_le {K X : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ) (hK : K ≤ X) (hζ : ζ ∈ X) :
    T K ζ ≤ X := fun _ hy => map_mem_T hint (RingHom.id (PadicAlgCl p)) (fun _ hb => hK hb) hζ hy

theorem fd_T (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ)
    (hζ : IsIntegral ℚ_[p] ζ) : FiniteDimensional ℚ_[p] (T K ζ) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζ
  have hle : T K ζ ≤ K ⊔ IntermediateField.adjoin ℚ_[p] {ζ} :=
    T_le hint le_sup_left (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ))
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem isIntegral_root_Q {m : ℕ} (hm0 : 0 < m) {ζ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) : IsIntegral ℚ_[p] ζ := by
  have : IsIntegral ℚ_[p] (ζ ^ m) := by rw [hζ]; exact isIntegral_one
  exact IsIntegral.of_pow hm0 this

theorem fix_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hint : IsIntegral K ζ) {s : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    (hs : s ∈ K.fixingSubgroup) (hsζ : s ζ = ζ) : s ∈ (T K ζ).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hs ⊢
  intro y hy
  exact map_eq_T hint (s : (PadicAlgCl p) →+* (PadicAlgCl p)) hs hsζ hy

variable {m : ℕ}

theorem stable_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hm0 : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    {s : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hs : s ∈ K.fixingSubgroup) {y : (PadicAlgCl p)} (hy : y ∈ T K ζ) : s y ∈ T K ζ := by
  have hint : IsIntegral K ζ := isIntegral_root K hm0 hζ.pow_eq_one
  rw [IntermediateField.mem_fixingSubgroup_iff] at hs
  refine map_mem_T hint (s : (PadicAlgCl p) →+* (PadicAlgCl p)) (fun b hb => ?_) ?_ hy
  · change s b ∈ T K ζ
    rw [hs b hb]; exact le_T K ζ hb
  · have : NeZero m := ⟨hm0.ne'⟩
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (gal_root s hζ.pow_eq_one)
    change s ζ ∈ T K ζ
    rw [← hj]; exact pow_mem (zeta_mem_T K ζ) j

theorem plain_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hm0 : 0 < m) (hm : ¬ p ∣ m) (hζm : ζ ^ m = 1)
    (h : Plain K) : Plain (T K ζ) := by
  have hint : IsIntegral K ζ := isIntegral_root K hm0 hζm
  have hle : (T K ζ).fixingSubgroup ≤ K.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (le_T K ζ)
  have := h.fd
  refine ⟨fd_T K hint (isIntegral_root_Q hm0 hζm), fun s hs => h.mu s (hle hs), ?_⟩
  obtain ⟨s, hs, hdeg, hε⟩ := h.ex
  exact ⟨s, fix_T hint hs (inertia_fix hm0 hm hdeg hζm), hdeg, hε⟩

theorem fieldTower_adjoin_root {K K₁ : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : (PadicAlgCl p)} (hm0 : 0 < m) (hζm : ζ ^ m = 1)
    (h : IsGaloisTower₂ K K₁) : IsGaloisTower₂ (T K ζ) (T K₁ ζ) := by
  unfold IsGaloisTower₂ at h ⊢
  refine Relation.ReflTransGen.lift (fun K => T K ζ) ?_ K K₁ h
  intro A A' hAA'
  obtain ⟨hle, hst⟩ := hAA'
  show T A ζ ≤ T A' ζ ∧ ∀ s ∈ (T A ζ).fixingSubgroup, ∀ x ∈ T A' ζ, s x ∈ T A' ζ
  have hintA : IsIntegral A ζ := isIntegral_root A hm0 hζm
  have hintA' : IsIntegral A' ζ := isIntegral_root A' hm0 hζm
  refine ⟨T_le hintA (hle.trans (le_T A' ζ)) (zeta_mem_T A' ζ), fun s hs y hy => ?_⟩
  have hsA : s ∈ A.fixingSubgroup := IntermediateField.fixingSubgroup_antitone (le_T A ζ) hs
  have hsζ : s ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs ζ (zeta_mem_T A ζ)
  refine map_mem_T hintA' (s : (PadicAlgCl p) →+* (PadicAlgCl p)) (fun b hb => le_T A' ζ (hst s hsA b hb)) ?_ hy
  change s ζ ∈ T A' ζ
  rw [hsζ]; exact zeta_mem_T A' ζ

theorem unif_T {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ π : (PadicAlgCl p)} (hm0 : 0 < m) (hm : ¬ p ∣ m) (hζm : ζ ^ m = 1)
    (h : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL K π) : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL (T K ζ) π := by
  obtain ⟨hπ, h0, h1, hmax⟩ := h
  refine ⟨le_T K ζ hπ, h0, h1, fun y hy hy1 => ?_⟩
  have hint : IsIntegral K ζ := isIntegral_root K hm0 hζm
  obtain ⟨g, hg, rfl⟩ := exists_poly K hint (mem_T.1 hy)
  refine norm_aeval_le K (norm_root_eq_one hm0 hζm).le g (norm_nonneg _) fun i => ?_
  exact hmax _ (g.coeff i).2 ((coeff_norm_le K hm0 hm hζm g hg i).trans_lt hy1)

theorem not_dvd_pow_sub_one {f : ℕ} (hf : 0 < f) : ¬ p ∣ p ^ f - 1 := by
  have hq : p ≤ p ^ f := Nat.le_self_pow hf.ne' p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  intro hd
  have h2 : p ∣ p ^ f := dvd_pow_self p hf.ne'
  have h3 : p ∣ p ^ f - (p ^ f - 1) := Nat.dvd_sub h2 hd
  rw [Nat.sub_sub_self (by omega)] at h3
  exact hp1.ne' (Nat.dvd_one.1 h3)

def O1 : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def I1 : Ideal (O1 (p := p)) where
  carrier := {x | ‖(x : (PadicAlgCl p))‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx

theorem mem_I1 {x : O1 (p := p)} : x ∈ I1 ↔ ‖(x : (PadicAlgCl p))‖ < 1 := Iff.rfl

instance I1_prime : (I1 (p := p)).IsPrime where
  ne_top' h := by
    have : (1 : O1 (p := p)) ∈ I1 := h ▸ Submodule.mem_top
    rw [mem_I1] at this; simp at this
  mem_or_mem' {x y} hxy := by
    have hxy' : ‖(x : (PadicAlgCl p)) * (y : (PadicAlgCl p))‖ < 1 := hxy
    rw [norm_mul] at hxy'
    rw [mem_I1, mem_I1]
    by_contra hc
    push_neg at hc
    have hx : ‖(x : (PadicAlgCl p))‖ = 1 := le_antisymm x.2 hc.1
    have hy : ‖(y : (PadicAlgCl p))‖ = 1 := le_antisymm y.2 hc.2
    rw [hx, hy, one_mul] at hxy'
    exact lt_irrefl _ hxy'

theorem charP_R : CharP (O1 (p := p) ⧸ I1) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← map_natCast (Ideal.Quotient.mk I1), Ideal.Quotient.eq_zero_iff_mem, mem_I1]
  have : ((p : O1 (p := p)) : (PadicAlgCl p)) = algebraMap ℚ_[p] (PadicAlgCl p) p := by simp
  rw [this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem res_T {L : IntermediateField ℚ_[p] (PadicAlgCl p)} {f : ℕ} (hf : 0 < f) {ζ : (PadicAlgCl p)}
    (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hL : ∀ c ∈ L, ‖c‖ ≤ 1 → ‖c ^ p ^ f - c‖ < 1) {a : (PadicAlgCl p)} (ha : a ∈ T L ζ) (ha1 : ‖a‖ ≤ 1) :
    ‖a‖ < 1 ∨ ∃ j : ℕ, ‖a - ζ ^ j‖ < 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : p ≤ p ^ f := Nat.le_self_pow hf.ne' p
  have hm0 : 0 < p ^ f - 1 := by omega
  have hm : ¬ p ∣ p ^ f - 1 := by
    intro hd
    have h2 : p ∣ p ^ f := dvd_pow_self p hf.ne'
    have h3 : p ∣ p ^ f - (p ^ f - 1) := Nat.dvd_sub h2 hd
    rw [Nat.sub_sub_self (by omega)] at h3
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h3)
  have hζm : ζ ^ (p ^ f - 1) = 1 := hζ.pow_eq_one
  have hζ1 : ‖ζ‖ = 1 := norm_root_eq_one hm0 hζm
  have hζq : ζ ^ p ^ f = ζ := by
    conv_lhs => rw [show p ^ f = (p ^ f - 1) + 1 by omega, pow_succ, hζm, one_mul]
  have hint : IsIntegral L ζ := isIntegral_root L hm0 hζm
  have hfrob : ‖a ^ p ^ f - a‖ < 1 := by
    obtain ⟨g, hg, rfl⟩ := exists_poly L hint (mem_T.1 ha)
    have hc : ∀ i, ‖((g.coeff i : L) : (PadicAlgCl p))‖ ≤ 1 := fun i =>
      (coeff_norm_le L hm0 hm hζm g hg i).trans ha1
    have := charP_R (p := p)
    have : ExpChar (O1 (p := p) ⧸ I1) p := ExpChar.prime Fact.out
    let N := g.natDegree + 1
    let c : ℕ → O1 (p := p) := fun i => ⟨((g.coeff i : L) : (PadicAlgCl p)), hc i⟩
    let z : O1 (p := p) := ⟨ζ, hζ1.le⟩
    let A : O1 (p := p) := ⟨aeval ζ g, ha1⟩
    have hA : A = ∑ i ∈ Finset.range N, c i * z ^ i := by
      apply Subtype.ext
      push_cast
      show aeval ζ g = _
      rw [aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      rfl
    have h2 : z ^ p ^ f = z := Subtype.ext (by push_cast; exact hζq)
    have hmem : A ^ p ^ f - A ∈ I1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hA, map_sum, sum_pow_char_pow, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : Ideal.Quotient.mk I1 (c i ^ p ^ f) = Ideal.Quotient.mk I1 (c i) := by
        rw [Ideal.Quotient.eq, mem_I1]
        have := hL _ (g.coeff i).2 (hc i)
        push_cast
        exact this
      rw [← map_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, h2, map_mul, h1, map_mul]
    rw [mem_I1] at hmem
    push_cast at hmem
    exact hmem
  by_contra hcon
  push_neg at hcon
  obtain ⟨hA1, hAξ⟩ := hcon
  have hprod := X_pow_sub_one_eq_prod hm0 hζ
  have hev := congrArg (eval a) hprod
  rw [eval_prod] at hev
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_C] at hev
  have hqa : a ^ p ^ f - a = a * (a ^ (p ^ f - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', show p ^ f - 1 + 1 = p ^ f by omega]
  rw [hqa, hev, norm_mul, norm_prod] at hfrob
  have hall : ∀ ξ ∈ nthRootsFinset (p ^ f - 1) (1 : (PadicAlgCl p)), ‖a - ξ‖ = 1 := by
    intro ξ hξ
    have hξm : ξ ^ (p ^ f - 1) = 1 := (mem_nthRootsFinset hm0 (1 : (PadicAlgCl p))).1 hξ
    have : NeZero (p ^ f - 1) := ⟨hm0.ne'⟩
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hξm
    refine le_antisymm ((norm_sub_le_max_padicAlgCl _ _).trans (max_le ha1 (norm_root_eq_one hm0 hξm).le)) ?_
    rw [← hj]; exact hAξ j
  rw [Finset.prod_congr rfl hall, Finset.prod_const_one, mul_one] at hfrob
  exact absurd hfrob (not_lt.2 hA1)

end ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
