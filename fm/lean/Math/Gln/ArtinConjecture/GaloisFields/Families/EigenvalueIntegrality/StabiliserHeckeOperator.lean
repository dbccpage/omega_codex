import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Main
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ}

set_option maxHeartbeats 800000 in
theorem heckeOperator_eq_finsum_orbit₂ {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) :
    hkJ σ i χ (dg ϖ p) v = ∑ᶠ m ∈ MulAction.orbit (ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ) (dg ϖ p : GL (Fin n) x.K ⧸ ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ),
      (χ (secondBlockDet i (Quotient.out m)))⁻¹ • σ.π (Quotient.out m) v := by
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
  rw [hsum, ← finsum_eq_sum_of_fintype, ← finsum_set_coe_eq_finsum_mem]

def VectorStabiliserInLevel (σ : LocalCorrespondence.Irr x n) (i c : ℕ) (ϖ : x.Kˣ) (v : σ.V) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | g ∈ ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ ∧ σ.π g v = v}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [map_mul, Module.End.mul_apply, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have h : σ.π a⁻¹ (σ.π a v) = v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rwa [ha.2] at h⟩

theorem character_det_eq_one_of_mem_Ufix {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) (hv0 : v ≠ 0)
    {g : GL (Fin n) x.K} (hg : g ∈ VectorStabiliserInLevel σ i c ϖ v) : χ (secondBlockDet i g) = 1 := by
  have h := hv g hg.1
  rw [hg.2] at h
  by_contra hne
  refine smul_ne_zero (sub_ne_zero.2 hne) hv0 ?_
  rw [sub_smul, one_smul, ← h, sub_self]

theorem apply_eq_self_of_mem_Ufix_of_mem_EJ {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {v w : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) (hv0 : v ≠ 0)
    (hw : w ∈ ParahoricEigenvectors σ i c ϖ χ) : ∀ g ∈ VectorStabiliserInLevel σ i c ϖ v, σ.π g w = w := fun g hg => by
  rw [hw g hg.1, character_det_eq_one_of_mem_Ufix hv hv0 hg, one_smul]

theorem exists_integralLevi_lowerBlockDet {i c : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {p : Fin n → Prop} (hi : i < n)
    {y : GL (Fin n) x.K} (hy : y ∈ ParahoricCongruenceSubgroup i c ϖ) :
    ∃ d ∈ IntegralLeviSubgroup (x := x) (n := n) i, d * dg ϖ p = dg ϖ p * d ∧ secondBlockDet i d = secondBlockDet i y := by
  have hv := valuation_secondBlockDet_eq_one hu hc hy
  have h0 : secondBlockDet i y ≠ 0 := fun h => by simp [h] at hv
  let d : GL (Fin n) x.K := diagonalGL₂ fun a => if a.val = i then Units.mk0 _ h0 else 1
  have hd : d.val = Matrix.diagonal fun a : Fin n => if a.val = i then secondBlockDet i y else 1 := by
    show Matrix.diagonal _ = _
    congr 1; funext a
    by_cases ha : a.val = i <;> simp [ha]
  have hd' : (d⁻¹).val = Matrix.diagonal fun a : Fin n => if a.val = i then (secondBlockDet i y)⁻¹ else 1 := by
    show Matrix.diagonal _ = _
    congr 1; funext a
    by_cases ha : a.val = i <;> simp [ha]
  refine ⟨d, mem_integralLevi_iff.2 ⟨fun a b h => ?_, mem_integralGL_iff_hasIntegralEntries.2 ⟨fun a b => ?_, fun a b => ?_⟩⟩, ?_, ?_⟩
  · rw [hd, Matrix.diagonal_apply_ne _ (fun e => by subst e; exact iff_not_self h)]
  · rw [hd, Matrix.diagonal_apply]; split_ifs <;> simp [hv]
  · rw [hd', Matrix.diagonal_apply]; split_ifs <;> simp [hv]
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hd, uniformizerDiagonal_val₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; exact mul_comm _ _
  · rw [secondBlockDet, hd, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal,
      Finset.prod_eq_single (⟨⟨i, hi⟩, le_refl i⟩ : {a : Fin n // i ≤ a.val})]
    · simp [secondBlockDet]
    · intro b _ hb
      simp only [Function.comp_apply]
      rw [if_neg]
      exact fun e => hb (Subtype.ext (Fin.ext e))
    · simp

theorem heckeOperator_eq_stabiliser_sum {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hi : i < n)
    {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) (hq : ∀ a : Fin n, i ≤ a.val → ¬ p a) {v w : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) (hv0 : v ≠ 0)
    (hw : w ∈ ParahoricEigenvectors σ i c ϖ χ) :
    hkJ σ i χ (dg ϖ p) w = ∑ᶠ m ∈ MulAction.orbit (VectorStabiliserInLevel σ i c ϖ v) (dg ϖ p : GL (Fin n) x.K ⧸ VectorStabiliserInLevel σ i c ϖ v),
      σ.π (Quotient.out m) w := by
  rw [heckeOperator_eq_finsum_orbit₂ hχ hc hp hw]
  have hdet1 : χ (secondBlockDet i (dg ϖ p)) = 1 := by
    rw [secondBlockDet, uniformizerDiagonal_val₂, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal,
      Finset.prod_eq_one (fun a _ => by simp [dv, hq a.1 a.2]), map_one]
  let J := ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ
  let U := VectorStabiliserInLevel σ i c ϖ v
  have hUJ : U ≤ J := fun g hg => hg.1
  let F : GL (Fin n) x.K ⧸ U → GL (Fin n) x.K ⧸ J := Quotient.map' id fun a b h =>
    QuotientGroup.leftRel_apply.2 (hUJ (QuotientGroup.leftRel_apply.1 h))
  have hF : ∀ g : GL (Fin n) x.K, F (g : GL (Fin n) x.K ⧸ U) = (g : GL (Fin n) x.K ⧸ J) := fun g => rfl
  have hout : ∀ y ∈ U, ∀ z ∈ J, (χ (secondBlockDet i (y * dg ϖ p * z)))⁻¹ • σ.π (y * dg ϖ p * z) w =
      (χ (secondBlockDet i (dg ϖ p)))⁻¹ • σ.π (y * dg ϖ p) w := fun y hy z hz => by
    have hne : χ (secondBlockDet i z) ≠ 0 := chi_ne fun e => by have := valuation_secondBlockDet_eq_one hχ.1 hc hz; simp [e] at this
    rw [map_mul σ.π, Module.End.mul_apply, hw z hz, map_smul, smul_smul, character_secondBlockDet_doubleCoset_mul hχ hc hp (hUJ hy) hz, character_det_eq_one_of_mem_Ufix hv hv0 hy]
    congr 1
    field_simp
  symm
  refine finsum_mem_eq_of_bijOn F ⟨?_, ?_, ?_⟩ ?_
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact ⟨⟨y, hUJ hy⟩, rfl⟩
  · rintro _ ⟨⟨y, hy⟩, rfl⟩ _ ⟨⟨y', hy'⟩, rfl⟩ e
    show ((y * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U) = ((y' * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U)
    have e' : (y * dg ϖ p)⁻¹ * (y' * dg ϖ p) ∈ J := QuotientGroup.eq.1 e
    refine QuotientGroup.eq.2 ⟨e', ?_⟩
    have h1 := character_secondBlockDet_doubleCoset_mul hχ hc hp (hUJ hy) e'
    rw [mul_inv_cancel_left, character_det_eq_one_of_mem_Ufix hv hv0 hy] at h1
    have h2 := character_secondBlockDet_doubleCoset_mul hχ hc hp (hUJ hy') (one_mem J)
    rw [mul_one, character_det_eq_one_of_mem_Ufix hv hv0 hy', secondBlockDet_one, map_one] at h2
    have hd : χ (secondBlockDet i (dg ϖ p)) ≠ 0 := by rw [hdet1]; exact one_ne_zero
    have h3 : χ (secondBlockDet i ((y * dg ϖ p)⁻¹ * (y' * dg ϖ p))) = 1 := by
      rw [h1] at h2
      exact mul_left_cancel₀ hd (by simpa using h2)
    rw [hv _ e', h3, one_smul]
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨d, hd, hcomm, hdet⟩ := exists_integralLevi_lowerBlockDet (p := p) hχ.1 hc hi hy
    have hdJ : d ∈ J := mem_parahoricCongruence_of_integralLevi hd
    have hu : y * d⁻¹ ∈ U := by
      refine ⟨mul_mem hy (inv_mem hdJ), ?_⟩
      have h1 := chi_mul hχ hc (mul_mem hy (inv_mem hdJ)) hdJ
      rw [inv_mul_cancel_right] at h1
      have hne : χ (secondBlockDet i y) ≠ 0 := chi_ne fun e => by have := valuation_secondBlockDet_eq_one hχ.1 hc hy; simp [e] at this
      have h2 : χ (secondBlockDet i (y * d⁻¹)) = 1 := by
        rw [hdet] at h1
        exact (mul_eq_right₀ hne).1 h1.symm
      rw [hv _ (mul_mem hy (inv_mem hdJ)), h2, one_smul]
    refine ⟨_, ⟨⟨_, hu⟩, rfl⟩, ?_⟩
    show ((y * d⁻¹ * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J) = ((y * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J)
    refine QuotientGroup.eq.2 ?_
    rw [show (y * d⁻¹ * dg ϖ p)⁻¹ * (y * dg ϖ p) = (dg ϖ p)⁻¹ * d * dg ϖ p by group, mul_assoc, hcomm, inv_mul_cancel_left]
    exact hdJ
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    show σ.π (Quotient.out ((y * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U)) w =
      (χ (secondBlockDet i (Quotient.out ((y * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J))))⁻¹ •
        σ.π (Quotient.out ((y * dg ϖ p : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J)) w
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul U (y * dg ϖ p)
    obtain ⟨z', hz'⟩ := QuotientGroup.mk_out_eq_mul J (y * dg ϖ p)
    rw [hz, hz', hout y hy z'.1 z'.2, map_mul σ.π _ z.1, Module.End.mul_apply, apply_eq_self_of_mem_Ufix_of_mem_EJ hv hv0 hw z.1 z.2, hdet1, inv_one, one_smul]

end ArtinGaloisProofs.EigenvalueIntegrality
