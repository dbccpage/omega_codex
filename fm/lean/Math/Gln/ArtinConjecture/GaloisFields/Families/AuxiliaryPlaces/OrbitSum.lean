import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Indices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem hsum {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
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
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  show _ = ∑ m : O, f m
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

theorem character_lowerBlockDet_diagonal {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (p : Fin n → Prop) :
    χ (secondBlockDet i (dg ϖ p)) = 1 := by
  rw [secondBlockDet, uniformizerDiagonal_val₂, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal, map_prod]
  refine Finset.prod_eq_one fun a _ => ?_
  simp only [Function.comp, dv]
  split_ifs
  exacts [hχ.2.1, map_one _]

theorem orbit_U {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hin : i < n)
    {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) {v : σ.V} (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ)
    (U : Subgroup (GL (Fin n) x.K)) (hU : ∀ g, g ∈ U ↔ g ∈ ParahoricCongruenceSubgroup i c ϖ ∧ χ (secondBlockDet i g) = 1) :
    ∑ᶠ h ∈ MulAction.orbit U (dg ϖ p : GL (Fin n) x.K ⧸ U), σ.π (Quotient.out h) v = hkJ σ i χ (dg ϖ p) v := by
  rw [hsum hχ hc hp hv]
  have hle : U ≤ ParahoricCongruenceSubgroup i c ϖ := fun g hg => ((hU g).1 hg).1
  let J := ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ
  let t := dg ϖ p
  refine finsum_mem_eq_of_bijOn (Subgroup.quotientMapOfLE hle) ⟨?_, ?_, ?_⟩ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨⟨u.1, hle u.2⟩, rfl⟩
  · rintro _ ⟨u1, rfl⟩ _ ⟨u2, rfl⟩ e
    change ((u1.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J) = ((u2.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J) at e
    show ((u1.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U) = ((u2.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U)
    rw [QuotientGroup.eq] at e ⊢
    refine (hU _).2 ⟨e, ?_⟩
    have e2 : (u1.1⁻¹ * u2.1) * dg ϖ p * 1 = 1 * dg ϖ p * ((u1.1 * t)⁻¹ * (u2.1 * t)) := by
      simp only [t]; group
    have e3 := congrArg (fun g => χ (secondBlockDet i g)) e2
    beta_reduce at e3
    rw [character_secondBlockDet_doubleCoset_mul hχ hc hp (hle (mul_mem (inv_mem u1.2) u2.2)) (one_mem _), character_secondBlockDet_doubleCoset_mul hχ hc hp (one_mem _) e,
      secondBlockDet_one, map_one, character_lowerBlockDet_diagonal hχ, ((hU _).1 (mul_mem (inv_mem u1.2) u2.2)).2, one_mul, one_mul, one_mul] at e3
    exact e3.symm
  · rintro _ ⟨a, rfl⟩
    have hva : Valued.v (secondBlockDet i a.1) = 1 := valuation_secondBlockDet_eq_one hχ.1 hc a.2
    have hz : secondBlockDet i a.1 ≠ 0 := fun e => by simp [e] at hva
    let z : x.Kˣ := Units.mk0 _ hz
    let last : Fin n := ⟨n - 1, by omega⟩
    let d : GL (Fin n) x.K := diagonalGL₂ fun b => if b = last then z else 1
    have hd : d.val = Matrix.diagonal fun b => if b = last then secondBlockDet i a.1 else 1 := by
      refine congrArg Matrix.diagonal (funext fun b => ?_)
      by_cases h : b = last <;> simp [h, z]
    have hdi : (d⁻¹).val = Matrix.diagonal fun b => if b = last then (secondBlockDet i a.1)⁻¹ else 1 := by
      refine congrArg Matrix.diagonal (funext fun b => ?_)
      by_cases h : b = last <;> simp [h, z]
    have hdJ : d ∈ J := mem_parahoricCongruence_of_integralLevi (mem_integralLevi_iff.2 ⟨fun b b' h => by
        rw [hd, Matrix.diagonal_apply_ne _ (fun e => by subst e; tauto)], mem_integralGL_iff_hasIntegralEntries.2 ⟨fun b b' => by
          rw [hd, Matrix.diagonal_apply]; split_ifs <;> simp [hva], fun b b' => by
          rw [hdi, Matrix.diagonal_apply]; split_ifs <;> simp [hva]⟩⟩)
    have hdd : secondBlockDet i d = secondBlockDet i a.1 := by
      show (d.val.submatrix _ _).det = _
      rw [hd, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal,
        Finset.prod_eq_single (⟨last, by show i ≤ n - 1; omega⟩ : {b : Fin n // i ≤ b.val})]
      · simp [Function.comp]
      · intro b _ hb
        exact if_neg fun e => hb (Subtype.ext e)
      · simp
    have hu : a.1 * d⁻¹ ∈ U := (hU _).2 ⟨mul_mem a.2 (inv_mem hdJ), by
      have h1 := chi_mul hχ hc (mul_mem a.2 (inv_mem hdJ)) hdJ
      rw [inv_mul_cancel_right, hdd] at h1
      exact mul_right_cancel₀ (chi_ne hz) ((one_mul _).trans h1).symm⟩
    refine ⟨_, ⟨⟨_, hu⟩, rfl⟩, ?_⟩
    show ((a.1 * d⁻¹ * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J) = ((a.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J)
    refine QuotientGroup.eq.2 ?_
    have hcm : d * t = t * d := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hd, uniformizerDiagonal_val₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp [mul_comm])
    rw [show (a.1 * d⁻¹ * t)⁻¹ * (a.1 * t) = t⁻¹ * (d * t) by group, hcm, inv_mul_cancel_left]
    exact hdJ
  · rintro _ ⟨u, rfl⟩
    obtain ⟨u', hu'⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul J (u.1 * t)
    show σ.π (Quotient.out ((u.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U)) v =
      (χ (secondBlockDet i (Quotient.out ((u.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J))))⁻¹ •
        σ.π (Quotient.out ((u.1 * t : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ J)) v
    rw [hu', hy, character_secondBlockDet_doubleCoset_mul hχ hc hp (hle u.2) y.2, ((hU _).1 u.2).2, character_lowerBlockDet_diagonal hχ, one_mul, one_mul,
      map_mul σ.π _ u'.1, map_mul σ.π _ y.1, Module.End.mul_apply, Module.End.mul_apply, hv _ y.2,
      hv _ (hle u'.2), ((hU _).1 u'.2).2, one_smul, map_smul, smul_smul, inv_mul_cancel₀, one_smul]
    exact chi_ne fun e => by have := valuation_secondBlockDet_eq_one hχ.1 hc y.2; simp [e] at this

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
