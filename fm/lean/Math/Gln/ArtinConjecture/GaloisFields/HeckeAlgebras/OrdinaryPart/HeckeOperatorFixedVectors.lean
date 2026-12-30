import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.DoubleCosetFiniteness
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem chi_ne (χ : x.K →*₀ ℂ) {z : x.K} (hz : z ≠ 0) : χ z ≠ 0 := (map_ne_zero χ).2 hz

theorem lev_mul_last {g h : GeneralLinearSucc x m} (hg : IsLev m g) :
    (g * h).val (LastIndex₄ m) (LastIndex₄ m) = g.val (LastIndex₄ m) (LastIndex₄ m) * h.val (LastIndex₄ m) (LastIndex₄ m) := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (LastIndex₄ m)]
  · intro b _ hb; rw [(isLev_iff.1 hg b hb).2, zero_mul]
  · simp

theorem lev_mul (hu : RamanujanSelberg.Unif x.v ϖ) {g h : GeneralLinearSucc x m} (hg : IsLev m g) (hh : IsLev m h) : IsLev m (g * h) :=
  (lev_iff_comm hu).2 (mul_mem ((lev_iff_comm hu).1 hg) ((lev_iff_comm hu).1 hh))

theorem lev_inv (hu : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} (hg : IsLev m g) : IsLev m g⁻¹ :=
  (lev_iff_comm hu).2 (inv_mem ((lev_iff_comm hu).1 hg))

variable (σ : LocalCorrespondence.Irr x (m + 1))

def TwistedFixedSubmodule (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Submodule ℂ σ.V where
  carrier := ParahoricEigenvectors σ m c ϖ χ
  zero_mem' := fun g _ => by simp
  add_mem' := fun {v w} hv hw g hg => by rw [map_add, hv g hg, hw g hg, smul_add]
  smul_mem' := fun a v hv g hg => by rw [map_smul, hv g hg, smul_comm]

variable {σ}

theorem apply_eq_character_smul_of_mem_EJ (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) :
    σ.π g v = χ (g.val (LastIndex₄ m) (LastIndex₄ m)) • v := by
  rw [← secondBlockDet_eq_last_entry]; exact hv g ((mem_parahoricCongruence_succ_iff hχ.1 hc).2 hg)

theorem apply_eq_self_of_mem_EJ_of_mem_NN (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) {u : GeneralLinearSucc x m} (hu' : u ∈ NN x m) :
    σ.π u v = v := by
  obtain ⟨y, hy, rfl⟩ := mem_integralUnipotent_succ_iff.1 hu'
  rw [apply_eq_character_smul_of_mem_EJ hχ hc hv (JM_uu_of_valuation_le_one hy), uu_apply_last_last, map_one, one_smul]

theorem star_eq_cosetSum (g : GeneralLinearSucc x m) (v : σ.V) : star σ m g v = ConjugateQuotientSum (NN x m) g (fun h => σ.π h v) := rfl

def F1 (σ : LocalCorrespondence.Irr x (m + 1)) (χ : x.K →*₀ ℂ) (v : σ.V) (p : Σ δ : GeneralLinearSucc x m ⧸ LOm x m, ConjugateSubgroupQuotient (NN x m) δ.out) : σ.V :=
  (χ (p.1.out.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • σ.π ((Quotient.out p.2 : NN x m) * p.1.out) v

variable (hχ : IsChi c ϖ χ) {j : ℕ} (hj : j ≤ m)

def LeviElementOrbit : Finset (GeneralLinearSucc x m ⧸ LOm x m) := (orb_finite hχ.1 (PP.of_lp (m := m) hχ.1 hj).1).toFinset

theorem mem_leviElementOrbit_iff {δ : GeneralLinearSucc x m ⧸ LOm x m} : δ ∈ LeviElementOrbit hχ hj ↔ MemDoubleCoset₄ (LOm x m) (lp j ϖ) δ.out := by
  rw [LeviElementOrbit, Set.Finite.mem_toFinset, mem_orb]

theorem PP_and_card_eq_pow_of_mem_Ob {δ : GeneralLinearSucc x m ⧸ LOm x m} (h : δ ∈ LeviElementOrbit hχ hj) : PP ϖ δ.out ∧ Nat.card (ConjugateSubgroupQuotient (NN x m) δ.out) = x.q ^ j :=
  positive_and_card_of_memDoubleCoset hχ.1 hj ((mem_leviElementOrbit_iff hχ hj).1 h)

theorem finite_QN_of_mem_Ob {δ : GeneralLinearSucc x m ⧸ LOm x m} (h : δ ∈ LeviElementOrbit hχ hj) : Finite (ConjugateSubgroupQuotient (NN x m) δ.out) :=
  Nat.finite_of_card_ne_zero (by rw [(PP_and_card_eq_pow_of_mem_Ob hχ hj h).2]; exact (pow_pos q_pos j).ne')

theorem heckeOperator_eq_sum_orbit (v : σ.V) : hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v =
    ∑ δ ∈ LeviElementOrbit hχ hj, (χ (δ.out.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • star σ m δ.out v := by
  rw [hkJ, finsum_mem_eq_finite_toFinset_sum _ (orb_finite hχ.1 (PP.of_lp (m := m) hχ.1 hj).1)]
  exact Finset.sum_congr rfl fun δ _ => by rw [secondBlockDet_eq_last_entry]

theorem star_add {g : GeneralLinearSucc x m} (hf : Finite (ConjugateSubgroupQuotient (NN x m) g)) (v w : σ.V) :
    star σ m g (v + w) = star σ m g v + star σ m g w := by
  rw [star_eq_cosetSum, star_eq_cosetSum, star_eq_cosetSum, ConjugateQuotientSum, ConjugateQuotientSum, ConjugateQuotientSum, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  simp

theorem star_smul {g : GeneralLinearSucc x m} (hf : Finite (ConjugateSubgroupQuotient (NN x m) g)) (a : ℂ) (v : σ.V) :
    star σ m g (a • v) = a • star σ m g v := by
  rw [star_eq_cosetSum, star_eq_cosetSum, ConjugateQuotientSum, ConjugateQuotientSum, smul_finsum]
  simp

def HeckeLinearMap : σ.V →ₗ[ℂ] σ.V where
  toFun := hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m)
  map_add' v w := by
    rw [heckeOperator_eq_sum_orbit hχ hj, heckeOperator_eq_sum_orbit hχ hj, heckeOperator_eq_sum_orbit hχ hj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun δ hδ => by rw [star_add (finite_QN_of_mem_Ob hχ hj hδ), smul_add]
  map_smul' a v := by
    rw [heckeOperator_eq_sum_orbit hχ hj, heckeOperator_eq_sum_orbit hχ hj, Finset.smul_sum]
    exact Finset.sum_congr rfl fun δ hδ => by rw [star_smul (finite_QN_of_mem_Ob hχ hj hδ), smul_comm]; rfl

theorem heckeOperator_eq_sum_pairs (v : σ.V) [∀ δ : ↥(LeviElementOrbit hχ hj), Fintype (ConjugateSubgroupQuotient (NN x m) δ.1.out)] :
    hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v = ∑ p : (Σ δ : ↥(LeviElementOrbit hχ hj), ConjugateSubgroupQuotient (NN x m) δ.1.out), F1 σ χ v ⟨p.1.1, p.2⟩ := by
  rw [heckeOperator_eq_sum_orbit hχ hj, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [star_eq_cosetSum, ConjugateQuotientSum, finsum_eq_sum_of_fintype, Finset.smul_sum]
  rfl

theorem pairs_inj (hc : 1 ≤ c) {p q : Σ δ : GeneralLinearSucc x m ⧸ LOm x m, ConjugateSubgroupQuotient (NN x m) δ.out}
    (hp : p.1 ∈ LeviElementOrbit hχ hj) (hq : q.1 ∈ LeviElementOrbit hχ hj)
    (h : HasSmallLastRow m c ϖ (((Quotient.out p.2 : NN x m) * p.1.out)⁻¹ * ((Quotient.out q.2 : NN x m) * q.1.out))) : p = q := by
  obtain ⟨δ, u⟩ := p
  obtain ⟨δ', u'⟩ := q
  set n : NN x m := (Quotient.out u)⁻¹ * Quotient.out u'
  obtain ⟨y, hy, en⟩ := mem_integralUnipotent_succ_iff.1 n.2
  have hl := (PP_and_card_eq_pow_of_mem_Ob hχ hj hp).1.1
  have hl' := lev_mul hχ.1 (lev_inv hχ.1 hl) (PP_and_card_eq_pow_of_mem_Ob hχ hj hq).1.1
  have e : ((Quotient.out u : NN x m) * δ.out)⁻¹ * ((Quotient.out u' : NN x m) * δ'.out) =
      uu (act δ.out⁻¹ y) * (δ.out⁻¹ * δ'.out) := by
    have e1 : δ.out⁻¹ * uu y = uu (act δ.out⁻¹ y) * δ.out⁻¹ := lev_conj (lev_inv hχ.1 hl) y
    rw [← mul_assoc (uu _), ← e1, ← en, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  change HasSmallLastRow m c ϖ _ at h
  rw [e] at h
  have hz : ∀ a, Valued.v (act δ.out⁻¹ y a) ≤ 1 := by
    intro a
    have h1 := h.last hχ.1 hc
    have h2 := (mem_integralGL_iff_det_unit.1 h.1).1 a.castSucc (LastIndex₄ m)
    have ent : ∀ i, (uu (act δ.out⁻¹ y) * (δ.out⁻¹ * δ'.out)).val i (LastIndex₄ m) =
        (δ.out⁻¹ * δ'.out).val i (LastIndex₄ m) + (Fin.snoc (act δ.out⁻¹ y) 0 : Fin (m + 1) → x.K) i *
          (δ.out⁻¹ * δ'.out).val (LastIndex₄ m) (LastIndex₄ m) := by
      intro i
      rw [Units.val_mul, Matrix.mul_apply]
      simp [upperUnipotent_apply₂, add_mul, Finset.sum_add_distrib]
    rw [ent] at h1 h2
    rw [Fin.snoc_castSucc, (isLev_iff.1 hl' _ (Fin.castSucc_lt_last a).ne).1, zero_add, map_mul] at h2
    rw [Fin.snoc_last, zero_mul, add_zero] at h1
    rwa [h1, mul_one] at h2
  have hk : δ.out⁻¹ * δ'.out ∈ LOm x m := by
    refine (mem_integralLevi_succ_iff hχ.1).2 ⟨hl', ?_⟩
    have := mul_mem (inv_mem (JM_uu_of_valuation_le_one (c := c) (ϖ := ϖ) hz).1) h.1
    rwa [inv_mul_cancel_left] at this
  have hd : δ = δ' := by
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq]; exact hk
  subst hd
  refine Sigma.ext rfl (heq_of_eq ?_)
  show u = u'
  rw [← QuotientGroup.out_eq' u, ← QuotientGroup.out_eq' u', QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_map_conj_iff₂]
  change δ.out⁻¹ * (n : GeneralLinearSucc x m) * δ.out ∈ NN x m
  rw [en, lev_conj (lev_inv hχ.1 hl), inv_mul_cancel_right]
  exact mem_integralUnipotent_succ_iff.2 ⟨_, hz, rfl⟩

theorem pairs_move (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g)
    {p : Σ δ : GeneralLinearSucc x m ⧸ LOm x m, ConjugateSubgroupQuotient (NN x m) δ.out} (hp : p.1 ∈ LeviElementOrbit hχ hj) :
    ∃ q : Σ δ : GeneralLinearSucc x m ⧸ LOm x m, ConjugateSubgroupQuotient (NN x m) δ.out, q.1 ∈ LeviElementOrbit hχ hj ∧
      HasSmallLastRow m c ϖ (((Quotient.out q.2 : NN x m) * q.1.out)⁻¹ * (g * ((Quotient.out p.2 : NN x m) * p.1.out))) ∧
      σ.π g (F1 σ χ v p) = χ (g.val (LastIndex₄ m) (LastIndex₄ m)) • F1 σ χ v q := by
  obtain ⟨δ, u⟩ := p
  obtain ⟨y0, hy0, eu⟩ := mem_integralUnipotent_succ_iff.1 (Quotient.out u : NN x m).2
  have hgu : HasSmallLastRow m c ϖ (g * uu y0) := hg.mul (JM_uu_of_valuation_le_one hy0)
  obtain ⟨y, r, hy, hr, l, hl, e⟩ := factor hχ.1 hc hgu
  obtain ⟨r', hr', er⟩ := (PP_and_card_eq_pow_of_mem_Ob hχ hj hp).1.2.2 c r hr
  let δ' : GeneralLinearSucc x m ⧸ LOm x m := ((l * δ.out : GeneralLinearSucc x m) : GeneralLinearSucc x m ⧸ LOm x m)
  obtain ⟨s, hs, es⟩ := out_mk (U := LOm x m) (l * δ.out)
  change δ'.out = l * δ.out * s at es
  have hδ' : δ' ∈ LeviElementOrbit hχ hj := by
    rw [mem_leviElementOrbit_iff, es, doubleCoset_mul_right_iff hs, doubleCoset_mul_left_iff hl]; exact (mem_leviElementOrbit_iff hχ hj).1 hp
  let n : NN x m := ⟨uu y, mem_integralUnipotent_succ_iff.2 ⟨y, hy, rfl⟩⟩
  obtain ⟨w, hw, ew⟩ := exists_out_conjugateSubgroupQuotient (NN x m) δ'.out n
  obtain ⟨w0, hw0, rfl⟩ := mem_integralUnipotent_succ_iff.1 hw
  change δ.out⁻¹ * ll r * δ.out = ll r' at er
  have en : (n : GeneralLinearSucc x m) = uu y := rfl
  have hκ : HasSmallLastRow m c ϖ ((uu w0)⁻¹ * s⁻¹ * ll r') :=
    ((JM_uu_of_valuation_le_one hw0).inv hχ.1 hc).mul (hasSmallLastRow_of_mem_integralLevi hχ.1 (inv_mem hs)) |>.mul (JM_ll_of_valuation_le (fun a => (hr' a).trans (Unif.pow_le hχ.1)) hr')
  have key : g * ((Quotient.out u : NN x m) * δ.out) =
      (Quotient.out (n : ConjugateSubgroupQuotient (NN x m) δ'.out) : NN x m) * δ'.out * ((uu w0)⁻¹ * s⁻¹ * ll r') := by
    rw [eu, ← mul_assoc, e, ew, es, ← er, en]
    simp only [mul_assoc, _root_.mul_inv_rev, inv_mul_cancel_left, mul_inv_cancel_left]
  refine ⟨⟨δ', (n : ConjugateSubgroupQuotient (NN x m) δ'.out)⟩, hδ', ?_, ?_⟩
  · show HasSmallLastRow m c ϖ (((Quotient.out (n : ConjugateSubgroupQuotient (NN x m) δ'.out) : NN x m) * δ'.out)⁻¹ * (g * ((Quotient.out u : NN x m) * δ.out)))
    rw [key, inv_mul_cancel_left]; exact hκ
  · show σ.π g ((χ (δ.out.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • σ.π ((Quotient.out u : NN x m) * δ.out) v) = _ • ((χ (δ'.out.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ • _)
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, key, map_mul, Module.End.mul_apply, apply_eq_character_smul_of_mem_EJ hχ hc hv hκ, map_smul,
      smul_smul, smul_smul]
    congr 1
    have c1 : χ (g.val (LastIndex₄ m) (LastIndex₄ m)) = χ (l.val (LastIndex₄ m) (LastIndex₄ m)) := by
      have e1 := congrArg (fun z : GeneralLinearSucc x m => χ (z.val (LastIndex₄ m) (LastIndex₄ m))) e
      have hlJ : HasSmallLastRow m c ϖ l := hasSmallLastRow_of_mem_integralLevi hχ.1 hl
      rw [chi_mul hχ hc hg (JM_uu_of_valuation_le_one hy0), chi_mul hχ hc ((JM_uu_of_valuation_le_one hy).mul hlJ)
        (JM_ll_of_valuation_le (fun a => (hr a).trans (Unif.pow_le hχ.1)) hr), chi_mul hχ hc (JM_uu_of_valuation_le_one hy) hlJ] at e1
      simpa [uu_apply_last_last, ll_apply_last_last] using e1
    have c2 : χ (((uu w0)⁻¹ * s⁻¹ * ll r').val (LastIndex₄ m) (LastIndex₄ m)) = (χ (s.val (LastIndex₄ m) (LastIndex₄ m)))⁻¹ := by
      rw [← upperUnipotent_neg₃, chi_mul hχ hc ((JM_uu_of_valuation_le_one (fun a => by rw [Pi.neg_apply, Valuation.map_neg]; exact hw0 a)).mul (hasSmallLastRow_of_mem_integralLevi hχ.1 (inv_mem hs)))
        (JM_ll_of_valuation_le (fun a => (hr' a).trans (Unif.pow_le hχ.1)) hr'),
        chi_mul hχ hc (JM_uu_of_valuation_le_one (fun a => by rw [Pi.neg_apply, Valuation.map_neg]; exact hw0 a)) (hasSmallLastRow_of_mem_integralLevi hχ.1 (inv_mem hs))]
      have := chi_mul hχ hc (hasSmallLastRow_of_mem_integralLevi hχ.1 hs) (hasSmallLastRow_of_mem_integralLevi hχ.1 (inv_mem hs))
      simp only [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, map_one] at this
      simp only [uu_apply_last_last, ll_apply_last_last, map_one, one_mul, mul_one]
      exact eq_inv_of_mul_eq_one_right this.symm
    have hlev : IsLev m l := ((mem_integralLevi_succ_iff hχ.1).1 hl).1
    have hh : IsLev m δ.out := (PP_and_card_eq_pow_of_mem_Ob hχ hj hp).1.1
    rw [c1, c2, es, lev_mul_last (lev_mul hχ.1 hlev hh), lev_mul_last hlev, map_mul, map_mul, mul_inv, mul_inv,
      ← mul_assoc (χ (l.val (LastIndex₄ m) (LastIndex₄ m))), ← mul_assoc (χ (l.val (LastIndex₄ m) (LastIndex₄ m))),
      mul_inv_cancel₀ (chi_ne χ (lev_last_ne hlev)), one_mul]

include hχ hj in
theorem heckeOperator_leviElement_mem_eigenspace (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ m c ϖ χ) : hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v ∈ ParahoricEigenvectors σ m c ϖ χ := by
  intro g hg
  rw [secondBlockDet_eq_last_entry]
  have hg' := (mem_parahoricCongruence_succ_iff hχ.1 hc).1 hg
  letI : ∀ δ : ↥(LeviElementOrbit hχ hj), Fintype (ConjugateSubgroupQuotient (NN x m) δ.1.out) := fun δ => by
    haveI := finite_QN_of_mem_Ob hχ hj δ.2; exact Fintype.ofFinite _
  rw [heckeOperator_eq_sum_pairs hχ hj, map_sum, Finset.smul_sum]
  choose q hq1 hq2 hq3 using fun p : (Σ δ : ↥(LeviElementOrbit hχ hj), ConjugateSubgroupQuotient (NN x m) δ.1.out) =>
    pairs_move (p := ⟨p.1.1, p.2⟩) hχ hj hc hv hg' p.1.2
  let f : (Σ δ : ↥(LeviElementOrbit hχ hj), ConjugateSubgroupQuotient (NN x m) δ.1.out) → (Σ δ : ↥(LeviElementOrbit hχ hj), ConjugateSubgroupQuotient (NN x m) δ.1.out) :=
    fun p => ⟨⟨(q p).1, hq1 p⟩, (q p).2⟩
  have hf : Function.Injective f := fun p p' e => by
    have e' : q p = q p' := congrArg
      (fun z : (Σ δ : ↥(LeviElementOrbit hχ hj), ConjugateSubgroupQuotient (NN x m) δ.1.out) => (⟨z.1.1, z.2⟩ : Σ δ : GeneralLinearSucc x m ⧸ LOm x m, ConjugateSubgroupQuotient (NN x m) δ.out)) e
    have h2 := hq2 p'
    rw [← e'] at h2
    have h3 := ((hq2 p).inv hχ.1 hc).mul h2
    have := pairs_inj (p := ⟨p.1.1, p.2⟩) (q := ⟨p'.1.1, p'.2⟩) hχ hj hc p.1.2 p'.1.2 (by convert h3 using 1; group)
    obtain ⟨⟨a, ha⟩, u⟩ := p
    obtain ⟨⟨b, hb⟩, u'⟩ := p'
    cases this
    rfl
  refine Fintype.sum_bijective f (Finite.injective_iff_bijective.1 hf) _ _ fun p => ?_
  exact hq3 p
end ArtinGaloisProofs.f42
