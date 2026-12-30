import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnipotentSums
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_parahoricCongruence_of_integralUnipotent {i c : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (h : g ∈ NO i) : g ∈ ParahoricCongruenceSubgroup i c ϖ := by
  obtain ⟨u, hu, rfl⟩ := mem_integralUnipotent_iff_exists.1 h; exact blockUnipotent_mem_parahoricCongruence hu

theorem nFix_of_mem_EJ {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) :
    IsFixedByIntegralUnipotent σ i v := fun g hg => by
  rw [hv g (mem_parahoricCongruence_of_integralUnipotent hg)]
  obtain ⟨u, -, rfl⟩ := mem_integralUnipotent_iff_exists.1 hg
  have := secondBlockDet_blockUnipotent_mul (i := i) u 1
  rw [mul_one, secondBlockDet_one] at this
  rw [this, map_one, one_smul]

theorem uni_mul_block {i : ℕ} (z : RamanujanSelberg.Blk n i → x.K) {m : GL (Fin n) x.K} (hm : IsLev i m) {a b : Fin n}
    (hab : a.val < i ↔ b.val < i) : (RamanujanSelberg.uni z * m).val a b = m.val a b := by
  rw [Units.val_mul, uni_val, add_mul, one_mul, Matrix.add_apply, add_eq_left, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : a.val < i ∧ i ≤ k.val
  · rw [hm k b (by omega), mul_zero]
  · simp [RamanujanSelberg.blk, h]

theorem integral_of_unipotent_mul_levi_mem {i c : ℕ} {ϖ : x.Kˣ} {z : RamanujanSelberg.Blk n i → x.K} {m : GL (Fin n) x.K} (hm : IsLev i m)
    (h : RamanujanSelberg.uni z * m ∈ ParahoricCongruenceSubgroup i c ϖ) : m ∈ IntegralLeviSubgroup i ∧ ∀ p, Valued.v (z p) ≤ 1 := by
  have key : ∀ (w : RamanujanSelberg.Blk n i → x.K) (k : GL (Fin n) x.K), IsLev i k → RamanujanSelberg.uni w * k ∈ RamanujanSelberg.KO x.v n →
      HasIntegralEntries₃ k.val := fun w k hk hK a b => by
    by_cases hab : a.val < i ↔ b.val < i
    · rw [← uni_mul_block w hk hab]; exact (mem_integralGL_iff_hasIntegralEntries.1 hK).1 a b
    · rw [hk a b (by tauto), map_zero]; exact zero_le
  have hmi : IsLev i m⁻¹ := (TwoBlockLeviSubgroup i).inv_mem hm
  have hK := (mem_parahoricCongruence_iff.1 h).1
  have hK' : RamanujanSelberg.uni (cj m⁻¹ (-z)) * m⁻¹ ∈ RamanujanSelberg.KO x.v n := by
    rw [← conj_uni hmi, uni_neg, show m⁻¹ * (RamanujanSelberg.uni z)⁻¹ * m⁻¹⁻¹ * m⁻¹ = (RamanujanSelberg.uni z * m)⁻¹ by group]
    exact inv_mem hK
  have hL : m ∈ IntegralLeviSubgroup i := mem_integralLevi_iff.2 ⟨hm, mem_integralGL_iff_hasIntegralEntries.2 ⟨key z m hm hK, key _ _ hmi hK'⟩⟩
  refine ⟨hL, fun p => ?_⟩
  have : RamanujanSelberg.uni z ∈ RamanujanSelberg.KO x.v n := by
    have := mul_mem hK (inv_mem (mem_integralLevi_iff.1 hL).2); rwa [mul_inv_cancel_right] at this
  rw [← uni_apply z p]; exact (mem_integralGL_iff_hasIntegralEntries.1 this).1 _ _

abbrev Orb (i : ℕ) (ϖ : x.Kˣ) (p : Fin n → Prop) : Set (GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) :=
  MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (dg ϖ p : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i)

theorem orb_out {i : ℕ} {ϖ : x.Kˣ} {p : Fin n → Prop} {h : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i}
    (hh : h ∈ Orb i ϖ p) : ∃ k ∈ IntegralLeviSubgroup i, ∃ k' ∈ IntegralLeviSubgroup (x := x) (n := n) i, Quotient.out h = k * dg ϖ p * k' := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := hh
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (k * dg ϖ p)
  exact ⟨k, hk, m.1, m.2, hm⟩

theorem orb_finite {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop) : (Orb i ϖ p).Finite := by
  let κ := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)
  have : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero x.v.ne_bot⟩)
  let red : ↥(IntegralLeviSubgroup (x := x) (n := n) i) → (Fin n → Fin n → κ) := fun g a b =>
    IsLocalRing.residue _ ⟨g.1.val a b, (mem_integralGL_iff_hasIntegralEntries.1 (mem_integralLevi_iff.1 g.2).2).1 a b⟩
  have key : ∀ g g' : ↥(IntegralLeviSubgroup (x := x) (n := n) i), red g = red g' →
      g • (dg ϖ p : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) = g' • (dg ϖ p : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) := by
    intro g g' e
    show ((g.1 * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) = ((g'.1 * dg ϖ p : GL (Fin n) x.K) : _)
    refine QuotientGroup.eq.2 ?_
    obtain ⟨hl, hk⟩ := mem_integralLevi_iff.1 g.2
    obtain ⟨hl', hk'⟩ := mem_integralLevi_iff.1 g'.2
    have hd : ∀ a b, Valued.v ((g'.1.val - g.1.val) a b) < 1 := fun a b => by
      have := sub_eq_zero.2 (congrFun (congrFun e a) b).symm
      rw [← map_sub, AutomorphyLiftingStatement.nonunit_iff] at this
      exact this
    have aux : ∀ g g' : GL (Fin n) x.K, g ∈ RamanujanSelberg.KO x.v n → (∀ a b, Valued.v ((g'.val - g.val) a b) < 1) →
        HasIntegralEntries₃ ((dg ϖ p)⁻¹ * (g⁻¹ * g') * dg ϖ p).val := fun g g' hg hd a b => by
      have e1 : (g⁻¹ * g').val = 1 + (g⁻¹).val * (g'.val - g.val) := by
        rw [Units.val_mul, mul_sub, Units.inv_mul, add_sub_cancel]
      rw [Units.val_mul, Units.val_mul, e1, mul_add, add_mul, mul_one, Units.inv_mul, Matrix.add_apply, inv_dg_mul_mul_dg_apply]
      refine Valuation.map_add_le _ (HasIntegralEntries₃.one a b) ?_
      have hb := (valuation_mul_entry_le (fun a b => lt_one_le_exp (hd a b)) (mem_integralGL_iff_hasIntegralEntries.1 hg).2 a b).2
      rw [map_mul, map_mul, map_inv₀]
      have h1 : WithZero.exp (-1 : ℤ) ≤ Valued.v (dv ϖ p a) := by
        rw [dv]; split_ifs
        · exact le_of_eq (Eq.symm hu)
        · rw [map_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)
      have h2 : Valued.v (dv ϖ p b) ≤ 1 := by
        rw [dv]; split_ifs
        · exact (v_unif hu).le
        · simp
      refine le_trans (mul_le_of_le_one_right' h2) ?_
      exact inv_mul_le_one_of_le₀ (le_trans hb h1) zero_le
    refine mem_integralLevi_iff.2 ⟨(TwoBlockLeviSubgroup i).mul_mem ((TwoBlockLeviSubgroup i).inv_mem ((TwoBlockLeviSubgroup i).mul_mem hl (isLev_dg i ϖ p)))
      ((TwoBlockLeviSubgroup i).mul_mem hl' (isLev_dg i ϖ p)), mem_integralGL_iff_hasIntegralEntries.2 ⟨?_, ?_⟩⟩
    · rw [show (g.1 * dg ϖ p)⁻¹ * (g'.1 * dg ϖ p) = (dg ϖ p)⁻¹ * (g.1⁻¹ * g'.1) * dg ϖ p by group]
      exact aux _ _ hk hd
    · rw [show ((g.1 * dg ϖ p)⁻¹ * (g'.1 * dg ϖ p))⁻¹ = (dg ϖ p)⁻¹ * (g'.1⁻¹ * g.1) * dg ϖ p by group]
      refine aux _ _ hk' fun a b => ?_
      rw [Matrix.sub_apply, Valuation.map_sub_swap, ← Matrix.sub_apply]; exact hd a b
  let f : Set.range red → GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i := fun r => r.2.choose • (dg ϖ p : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨red g, g, rfl⟩, key _ _ (Set.mem_range.1 ⟨g, rfl⟩ : ∃ y, red y = red g).choose_spec⟩

theorem heckeOperator_diagonal_mem_eigenspace {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) :
    hkJ σ i χ (dg ϖ p) v ∈ ParahoricEigenvectors σ i c ϖ χ := by
  let J := ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ
  let O : Set (GL (Fin n) x.K ⧸ J) := MulAction.orbit J (dg ϖ p : GL (Fin n) x.K ⧸ J)
  let f : O → σ.V := fun m => (χ (secondBlockDet i (Quotient.out m.1)))⁻¹ • σ.π (Quotient.out m.1) v
  have hne : ∀ a ∈ J, χ (secondBlockDet i a) ≠ 0 := fun a ha => chi_ne fun e => by
    have := valuation_secondBlockDet_eq_one hχ.1 hc ha; simp [e] at this
  have hf : ∀ (m : O) (g a b : GL (Fin n) x.K), a ∈ J → b ∈ J → g = a * dg ϖ p * b → m.1 = (g : GL (Fin n) x.K ⧸ J) →
      f m = (χ (secondBlockDet i g))⁻¹ • σ.π g v := by
    intro m g a b ha hb eg em
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul J g
    simp only [f]
    rw [em, hy, map_mul, Module.End.mul_apply, hv _ y.2, map_smul, smul_smul, eg,
      mul_assoc (a * dg ϖ p) b, character_secondBlockDet_doubleCoset_mul hχ hc hp ha (mul_mem hb y.2), character_secondBlockDet_doubleCoset_mul hχ hc hp ha hb, chi_mul hχ hc hb y.2]
    congr 1
    have := hne _ y.2
    field_simp
  have hfo : Fintype (Orb i ϖ p) := (orb_finite hχ.1 p).fintype
  have hfin : ∀ h : Orb i ϖ p, Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i (Quotient.out h.1)) := fun h => by
    obtain ⟨k, hk, k', hk', e⟩ := orb_out h.2
    refine fin_of_idx ?_
    rw [e, unipotentIndex_integralLevi_mul hk hk']; exact unipotentIndex_uniformizerDiagonal_ne_zero hχ.1 hp
  let S := Σ h : Orb i ϖ p, ↥(NO (x := x) (n := n) i) ⧸ Sub i (Quotient.out h.1)
  have hΦmem : ∀ s : S, ((((Quotient.out s.2).1 * Quotient.out s.1.1 : GL (Fin n) x.K)) : GL (Fin n) x.K ⧸ J) ∈ O := fun s => by
    obtain ⟨k, hk, k', hk', e⟩ := orb_out s.1.2
    refine ⟨⟨(Quotient.out s.2).1 * k, mul_mem (mem_parahoricCongruence_of_integralUnipotent (Quotient.out s.2).2) (mem_parahoricCongruence_of_integralLevi hk)⟩, ?_⟩
    show (((Quotient.out s.2).1 * k * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J) = _
    refine QuotientGroup.eq.2 ?_
    have aux : ∀ q g : GL (Fin n) x.K, g = k * dg ϖ p * k' → (q * k * dg ϖ p)⁻¹ * (q * g) = k' := by
      rintro q _ rfl; group
    rw [aux _ _ e]
    exact mem_parahoricCongruence_of_integralLevi hk'
  let Φ : S → O := fun s => ⟨_, hΦmem s⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h, hh⟩, q⟩ ⟨⟨h', hh'⟩, q'⟩ e
      have e' := QuotientGroup.eq.1 (congrArg Subtype.val e)
      obtain ⟨k, hk, k1, hk1, eg⟩ := orb_out hh
      obtain ⟨k2, hk2, k3, hk3, eg'⟩ := orb_out hh'
      have hg : IsLev i (Quotient.out h) := eg ▸ (positive_integralLevi_mul hk hk1 (positive_uniformizerDiagonal hχ.1 hp)).1
      have hg' : IsLev i (Quotient.out h') := eg' ▸ (positive_integralLevi_mul hk2 hk3 (positive_uniformizerDiagonal hχ.1 hp)).1
      obtain ⟨w, hw, ew⟩ := mem_integralUnipotent_iff_exists.1 (mul_mem (inv_mem (Quotient.out q).2) (Quotient.out q').2)
      simp only at e'
      rw [show ((Quotient.out q).1 * Quotient.out h)⁻¹ * ((Quotient.out q').1 * Quotient.out h') =
        (Quotient.out h)⁻¹ * ((Quotient.out q).1⁻¹ * (Quotient.out q').1) * (Quotient.out h)⁻¹⁻¹ *
          ((Quotient.out h)⁻¹ * Quotient.out h') by group, ew, conj_uni ((TwoBlockLeviSubgroup i).inv_mem hg)] at e'
      obtain ⟨hm, hz⟩ := integral_of_unipotent_mul_levi_mem ((TwoBlockLeviSubgroup i).mul_mem ((TwoBlockLeviSubgroup i).inv_mem hg) hg') e'
      have h1 : h = h' := by
        rw [← Quotient.out_eq h, ← Quotient.out_eq h']; exact QuotientGroup.eq.2 hm
      subst h1
      congr 1
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      refine QuotientGroup.eq.2 (mem_Sub.2 ?_)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ew,
        show (Quotient.out h)⁻¹ * RamanujanSelberg.uni w * Quotient.out h = (Quotient.out h)⁻¹ * RamanujanSelberg.uni w * (Quotient.out h)⁻¹⁻¹ by rw [inv_inv],
        conj_uni ((TwoBlockLeviSubgroup i).inv_mem hg)]
      exact mem_integralUnipotent_iff_exists.2 ⟨_, hz, rfl⟩
    · rintro ⟨_, ⟨y, hy⟩, rfl⟩
      obtain ⟨u, k, L, hu, hk, hL, rfl⟩ := factor hχ.1 hc hy
      let h : Orb i ϖ p := ⟨_, ⟨⟨k, hk⟩, rfl⟩⟩
      obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (k * dg ϖ p)
      obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (Sub i (Quotient.out h.1))
        (⟨RamanujanSelberg.uni u, mem_integralUnipotent_iff_exists.2 ⟨u, hu, rfl⟩⟩ : ↥(NO (x := x) (n := n) i))
      refine ⟨⟨h, QuotientGroup.mk ⟨RamanujanSelberg.uni u, mem_integralUnipotent_iff_exists.2 ⟨u, hu, rfl⟩⟩⟩, Subtype.ext ?_⟩
      show _ = ((RamanujanSelberg.uni u * k * L * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J)
      refine QuotientGroup.eq.2 ?_
      have hh : Quotient.out h.1 = k * dg ϖ p * k'.1 := hk'
      have h3 := mem_parahoricCongruence_of_integralUnipotent (c := c) (ϖ := ϖ) (mem_Sub.1 s.2)
      have aux : ∀ w g : GL (Fin n) x.K, g = k * dg ϖ p * k'.1 → (RamanujanSelberg.uni u * w * g)⁻¹ * (RamanujanSelberg.uni u * k * L * dg ϖ p) =
        (g⁻¹ * w * g)⁻¹ * k'.1⁻¹ * ((dg ϖ p)⁻¹ * L * dg ϖ p) := by
        rintro w _ rfl; group
      simp only [hs, Subgroup.coe_mul]
      rw [aux _ _ hh]
      exact mul_mem (mul_mem (inv_mem h3) (inv_mem (mem_parahoricCongruence_of_integralLevi k'.2))) (mem_parahoricCongruence_of_lower hχ.1 (lower_conj_uniformizerDiagonal hχ.1 hp hL))
  have : Finite O := Finite.of_surjective Φ hΦ.2
  have := Fintype.ofFinite O
  have : ∀ h : Orb i ϖ p, Fintype (↥(NO (x := x) (n := n) i) ⧸ Sub i (Quotient.out h.1)) := fun h => Fintype.ofFinite _
  have hsum : hkJ σ i χ (dg ϖ p) v = ∑ m : O, f m := by
    rw [← Fintype.sum_bijective Φ hΦ (fun s => f (Φ s)) f (fun s => rfl)]
    rw [Fintype.sum_sigma]
    unfold hkJ
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold ArtinGalois.ParahoricJacquetModule.star
    rw [finsum_eq_sum_of_fintype, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨k, hk, k', hk', e⟩ := orb_out h.2
    rw [hf (Φ ⟨h, q⟩) ((Quotient.out q).1 * Quotient.out h.1) ((Quotient.out q).1 * k) k'
      (mul_mem (mem_parahoricCongruence_of_integralUnipotent (Quotient.out q).2) (mem_parahoricCongruence_of_integralLevi hk)) (mem_parahoricCongruence_of_integralLevi hk') (by
        have aux : ∀ q g : GL (Fin n) x.K, g = k * dg ϖ p * k' → q * g = q * k * dg ϖ p * k' := by
          rintro q _ rfl; group
        exact aux _ _ e) rfl]
    obtain ⟨u, -, eu⟩ := mem_integralUnipotent_iff_exists.1 (Quotient.out q).2
    rw [eu, secondBlockDet_blockUnipotent_mul]
  intro y hy
  rw [hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun m _ => (⟨y, hy⟩ : J) • m) (fun m _ => Finset.mem_univ _)
    (fun a _ b _ e => (MulAction.injective (⟨y, hy⟩ : J)) e)
    (fun b _ => ⟨(⟨y, hy⟩ : J)⁻¹ • b, Finset.mem_univ _, smul_inv_smul _ b⟩) fun m _ => ?_
  obtain ⟨a, ha⟩ := m.2
  rw [hf m (a.1 * dg ϖ p) a.1 1 a.2 (one_mem _) (by rw [mul_one]) ha.symm,
    hf ((⟨y, hy⟩ : J) • m) (y * a.1 * dg ϖ p) (y * a.1) 1 (mul_mem hy a.2) (one_mem _) (by rw [mul_one])
      (by rw [MulAction.orbit.coe_smul, ← ha]; exact congrArg QuotientGroup.mk (mul_assoc y a.1 (dg ϖ p)).symm)]
  have e1 := character_secondBlockDet_doubleCoset_mul hχ hc hp (mul_mem hy a.2) (one_mem J)
  have e2 := character_secondBlockDet_doubleCoset_mul hχ hc hp a.2 (one_mem J)
  rw [mul_one, secondBlockDet_one, map_one, mul_one] at e1 e2
  rw [e1, e2, chi_mul hχ hc hy a.2, map_smul, smul_smul, ← Module.End.mul_apply, ← map_mul σ.π, mul_assoc y]
  congr 1
  have := hne _ hy
  field_simp
