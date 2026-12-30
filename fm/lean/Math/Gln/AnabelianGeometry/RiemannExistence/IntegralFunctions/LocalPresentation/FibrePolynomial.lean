import Gln.AnabelianGeometry.RiemannExistence.LocalPresentationStatement
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.RootsCovering
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem mem_localizationAwayFunctions_iff {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {c : NonvanishingLocus₃ h → ℂ} :
    c ∈ LocalizationAwayFunctions h ↔ ∃ (a : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ w : NonvanishingLocus₃ h,
      c w = eval (w : Fin n → ℂ) a / eval (w : Fin n → ℂ) h ^ N := Iff.rfl

def LocalisedFunctionSubring {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : Subring (NonvanishingLocus₃ h → ℂ) where
  carrier := LocalizationAwayFunctions h
  mul_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', M, ha'⟩
    refine mem_localizationAwayFunctions_iff.2 ⟨a * a', N + M, fun w => ?_⟩
    simp only [Pi.mul_apply, ha, ha', map_mul, pow_add, div_mul_div_comm]
  one_mem' := mem_localizationAwayFunctions_iff.2 ⟨1, 0, fun w => by simp⟩
  add_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', M, ha'⟩
    refine mem_localizationAwayFunctions_iff.2 ⟨a * h ^ M + a' * h ^ N, N + M, fun w => ?_⟩
    have hw : eval (w : Fin n → ℂ) h ≠ 0 := w.2
    simp only [Pi.add_apply, ha, ha', map_add, map_mul, map_pow, pow_add]
    rw [div_add_div _ _ (pow_ne_zero _ hw) (pow_ne_zero _ hw)]
    ring
  zero_mem' := mem_localizationAwayFunctions_iff.2 ⟨0, 0, fun w => by simp⟩
  neg_mem' := by
    rintro c ⟨a, N, ha⟩
    refine mem_localizationAwayFunctions_iff.2 ⟨-a, N, fun w => ?_⟩
    simp only [Pi.neg_apply, ha, map_neg, neg_div]

def fibrePolynomial₂ {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (w : NonvanishingLocus₃ h) : Polynomial ℂ :=
  ((hfin w).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod

theorem fibrePolynomial_eq {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (w : NonvanishingLocus₃ h) :
    fibrePolynomial₂ p hfin f w = (((hfin w).toFinset.val.map f).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  rw [fibrePolynomial₂, Multiset.map_map]; rfl

theorem fibrePolynomial_monic {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (w : NonvanishingLocus₃ h) : (fibrePolynomial₂ p hfin f w).Monic := by
  rw [fibrePolynomial_eq]
  exact Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a

theorem fibrePolynomial_roots {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (w : NonvanishingLocus₃ h) :
    (fibrePolynomial₂ p hfin f w).roots = (hfin w).toFinset.val.map f := by
  rw [fibrePolynomial_eq, Polynomial.roots_multiset_prod_X_sub_C]

theorem fibrePolynomial_natDegree {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (w : NonvanishingLocus₃ h) :
    (fibrePolynomial₂ p hfin f w).natDegree = Nat.card (p ⁻¹' {w}) := by
  rw [fibrePolynomial_eq, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
    Nat.card_eq_card_finite_toFinset (hfin w)]
  rfl

theorem discr_ne_zero_of_nodup (P : Polynomial ℂ) (hP : P.Monic) (hpos : 0 < P.degree)
    (hn : P.roots.Nodup) : P.discr ≠ 0 := by
  intro h0
  have hres := Polynomial.resultant_deriv hpos
  rw [h0, mul_zero, Polynomial.resultant_eq_prod_eval P _ _ (Polynomial.natDegree_derivative_le P)
    (IsAlgClosed.splits P), hP.leadingCoeff, one_pow, one_mul] at hres
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hres)
  have hroot : P.IsRoot r := (Polynomial.mem_roots hP.ne_zero).1 hr
  have h1 : 1 < P.rootMultiplicity r :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP.ne_zero).2 ⟨hroot, hr0⟩
  rw [← Polynomial.count_roots] at h1
  exact absurd (Multiset.nodup_iff_count_le_one.1 hn r) (not_le.2 h1)

theorem fibrePolynomial_discr_mem {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (d : ℕ) (hd : ∀ x, Nat.card (p ⁻¹' {x}) = d)
    (hpos : 0 < d) (hA : ∀ k : ℕ, (fun w => (fibrePolynomial₂ p hfin f w).coeff k) ∈ LocalizationAwayFunctions h) :
    (fun w => (fibrePolynomial₂ p hfin f w).discr) ∈ LocalizationAwayFunctions h := by
  let S := LocalisedFunctionSubring h
  let c : ℕ → S := fun k => ⟨fun w => (fibrePolynomial₂ p hfin f w).coeff k, hA k⟩
  let Q : Polynomial S := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k
  let D' : S := (-1) ^ (d * (d - 1) / 2) * Q.resultant (Polynomial.derivative Q) d (d - 1)
  have key : ∀ w : NonvanishingLocus₃ h, (fibrePolynomial₂ p hfin f w).discr = (D' : NonvanishingLocus₃ h → ℂ) w := by
    intro w
    let φ : S →+* ℂ := (Pi.evalRingHom (fun _ : NonvanishingLocus₃ h => ℂ) w).comp S.subtype
    have hdeg : (fibrePolynomial₂ p hfin f w).natDegree = d := (fibrePolynomial_natDegree p hfin f w).trans (hd w)
    have hmap : Q.map φ = fibrePolynomial₂ p hfin f w := by
      conv_rhs => rw [(fibrePolynomial₂ p hfin f w).as_sum_range_C_mul_X_pow, hdeg]
      simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      rfl
    have hr := Polynomial.resultant_map_map Q (Polynomial.derivative Q) d (d - 1) φ
    rw [← Polynomial.derivative_map, hmap] at hr
    have hdpos : 0 < (fibrePolynomial₂ p hfin f w).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [hdeg]; exact hpos)
    have hrd := Polynomial.resultant_deriv hdpos
    rw [hdeg, (fibrePolynomial_monic p hfin f w).leadingCoeff, mul_one] at hrd
    rw [hrd] at hr
    have hval : (D' : NonvanishingLocus₃ h → ℂ) w =
        (-1) ^ (d * (d - 1) / 2) * φ (Q.resultant (Polynomial.derivative Q) d (d - 1)) := rfl
    rw [hval, ← hr, ← mul_assoc, ← mul_pow]
    norm_num
  have hmem : ((D' : S) : NonvanishingLocus₃ h → ℂ) ∈ LocalizationAwayFunctions h := D'.2
  convert hmem using 1
  funext w
  exact key w

theorem open_onto_image {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y]
    (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (b : Y → ℂ)
    (hbc : Continuous b) (P : Y → Prop) (hinj : ∀ y, P y → ∀ y', p y = p y' → b y = b y' → y = y') :
    IsOpenMap (Set.rangeFactorization (fun y : {y : Y // P y} => ((p y.1 : Fin n → ℂ), b y.1))) := by
  have hUh : IsOpen (NonvanishingLocus₃ h) := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  refine IsOpenMap.of_nhds_le fun y0 s hs => ?_
  have hny : nhds y0 = Filter.comap Subtype.val (nhds y0.1) := nhds_induced Subtype.val y0
  rw [Filter.mem_map, hny, Filter.mem_comap] at hs
  obtain ⟨Wt, hWt, hWsub⟩ := hs
  obtain ⟨_, U, hU0, hUo, -, H, hH⟩ := hp (p y0.1)
  have hpσ : ∀ (u : U) (i : p ⁻¹' {p y0.1}), p (H.symm (u, i)).1 = u := fun u i => by
    have := hH (H.symm (u, i)); rw [H.apply_symm_apply] at this; exact this.symm
  let z0 : p ⁻¹' U := ⟨y0.1, hU0⟩
  obtain ⟨⟨u0, i0⟩, hz0⟩ : ∃ q, H z0 = q := ⟨_, rfl⟩
  have hs0 : (H.symm (u0, i0)).1 = y0.1 := by rw [← hz0, H.symm_apply_apply]
  have hu0 : ((u0 : NonvanishingLocus₃ h) : Fin n → ℂ) = (p y0.1 : Fin n → ℂ) := by
    have := hH z0; rw [hz0] at this; exact congrArg Subtype.val this
  have : Finite (p ⁻¹' {p y0.1}) := (hfin _).to_subtype
  have := Fintype.ofFinite (p ⁻¹' {p y0.1})
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i : p ⁻¹' {p y0.1}, (H.symm (u0, i)).1 ≠ y0.1 →
      ε ≤ dist (b (H.symm (u0, i)).1) (b y0.1) := by
    let T := (Finset.univ.filter fun i : p ⁻¹' {p y0.1} => (H.symm (u0, i)).1 ≠ y0.1).image
      fun i => dist (b (H.symm (u0, i)).1) (b y0.1)
    refine ⟨(insert 1 T).min' (Finset.insert_nonempty _ _), ?_, fun i hi =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact one_pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      refine dist_pos.2 fun hbb => (Finset.mem_filter.1 hi).2 ?_
      refine (hinj y0.1 y0.2 _ ?_ hbb.symm).symm
      rw [hpσ, ← hs0, hpσ]
  have hev : ∀ᶠ u in nhds u0, (H.symm (u, i0)).1 ∈ Wt ∧ ∀ i : p ⁻¹' {p y0.1},
      (H.symm (u0, i)).1 ≠ y0.1 → dist (b (H.symm (u, i)).1) (b (H.symm (u0, i)).1) < ε / 2 := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun i => ?_)
    · have hc : Continuous fun u : U => (H.symm (u, i0)).1 :=
        continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
      have hW0 : Wt ∈ nhds (H.symm (u0, i0)).1 := by rw [hs0]; exact hWt
      exact hc.continuousAt hW0
    · have hc : Continuous fun u : U => b (H.symm (u, i)).1 := hbc.comp
        (continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const)))
      exact Filter.mem_of_superset (hc.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)))
        fun u hu _ => Metric.mem_ball.1 hu
  have hemb : Topology.IsOpenEmbedding (fun u : U => ((u : NonvanishingLocus₃ h) : Fin n → ℂ)) :=
    hUh.isOpenEmbedding_subtypeVal.comp hUo.isOpenEmbedding_subtypeVal
  have hO1 := hemb.isOpenMap.image_mem_nhds hev
  rw [hu0] at hO1
  refine (mem_nhds_subtype _ _ _).2 ⟨_ ×ˢ Metric.ball (b y0.1) (ε / 2),
    prod_mem_nhds hO1 (Metric.ball_mem_nhds _ (half_pos hε)), fun q hq => ?_⟩
  obtain ⟨y, hy⟩ := q.2
  have hq1 := (Set.mem_prod.1 hq).1
  have hq2 := (Set.mem_prod.1 hq).2
  rw [← hy] at hq1 hq2
  have hq2' : dist (b y.1) (b y0.1) < ε / 2 := Metric.mem_ball.1 hq2
  obtain ⟨u, hQ, hu⟩ := hq1
  have huv : (u : NonvanishingLocus₃ h) = p y.1 := Subtype.ext hu
  have hyU : p y.1 ∈ U := by rw [← huv]; exact u.2
  obtain ⟨⟨u1, i⟩, hz⟩ : ∃ r, H ⟨y.1, hyU⟩ = r := ⟨_, rfl⟩
  have hu1 : u1 = u := by
    have := hH ⟨y.1, hyU⟩; rw [hz] at this
    exact Subtype.ext (this.trans huv.symm)
  rw [hu1] at hz
  have hyσ : (H.symm (u, i)).1 = y.1 := by rw [← hz, H.symm_apply_apply]
  have hyW : y.1 ∈ Wt := by
    by_cases hi : (H.symm (u0, i)).1 = y0.1
    · have hii : i = i0 := by
        have h1 : H.symm (u0, i) = z0 := Subtype.ext hi
        have h2 := congrArg H h1
        rw [H.apply_symm_apply, hz0] at h2
        exact congrArg Prod.snd h2
      rw [← hyσ, hii]; exact hQ.1
    · exfalso
      have h1 := hQ.2 i hi
      rw [hyσ] at h1
      have h2 := hεle i hi
      have h3 := dist_triangle (b (H.symm (u0, i)).1) (b y.1) (b y0.1)
      have h4 := dist_comm (b (H.symm (u0, i)).1) (b y.1)
      linarith
  have hys := hWsub hyW
  have hqy : Set.rangeFactorization (fun y : {y : Y // P y} => ((p y.1 : Fin n → ℂ), b y.1)) y = q :=
    Subtype.ext hy
  rw [← hqy]; exact hys

end NonPolarizableAndCovers

end
