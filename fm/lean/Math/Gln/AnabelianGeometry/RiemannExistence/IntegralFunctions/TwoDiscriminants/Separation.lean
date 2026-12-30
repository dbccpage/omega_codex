import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.TwoDiscriminants.FibreDiscriminant
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.TwoDiscriminants.Line
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.TwoDiscriminants.Part01

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical

theorem discrete_of_cover_pt {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] [Subsingleton X]
    (p : Y → X) (hp : IsCoveringMap p) : DiscreteTopology Y := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  obtain ⟨e, hy, -⟩ := hp.isLocalHomeomorph y
  have hs : e.source = {y} := by
    ext y'
    constructor
    · intro hy'
      exact e.injOn hy' hy (Subsingleton.elim _ _)
    · rintro rfl
      exact hy
  rw [← hs]
  exact e.open_source

theorem integral_natCast {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {T : Type} (q : T → Fin n → ℂ) (d : ℕ)
    (f : T → ℂ) (hf : ∀ t, ∃ j : ℕ, j < d ∧ f t = j) : IntegralOverLocalizationAway h q f := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℂ, P = ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℂ)) :=
    ⟨_, rfl⟩
  have hPm : P.Monic := by
    rw [hP]; exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hPd : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  refine ⟨d, 0, fun i => MvPolynomial.C (P.coeff i), fun t => ?_⟩
  obtain ⟨j, hj, hfj⟩ := hf t
  have hroot : P.eval (f t) = 0 := by
    rw [hP, hfj, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
  rw [hPm.as_sum, hPd] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at hroot
  simp only [MvPolynomial.eval_C, pow_zero, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * f t ^ i) d]
  exact hroot

theorem hasDisc_eval_ne {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (D : MvPolynomial (Fin n) ℂ) (hD : HasDisc p hfin f D)
    (x : NonvanishingLocus₃ h) (hx : FibreDiscriminant p hfin f x ≠ 0) : MvPolynomial.eval (x : Fin n → ℂ) D ≠ 0 := by
  obtain ⟨N, hN⟩ := hD
  intro h0
  apply hx
  rw [hN x, h0, zero_div]

theorem fibre_nonempty {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hY : Nonempty Y) (x : NonvanishingLocus₃ h) :
    (p ⁻¹' {x}).Nonempty := by
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  obtain ⟨y⟩ := hY
  have h1 : 0 < Nat.card (p ⁻¹' {p y}) := Nat.card_pos_iff.2 ⟨⟨⟨y, rfl⟩⟩, (hfin (p y)).to_subtype⟩
  rw [hd (p y), ← hd x] at h1
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.1 h1).1

theorem exists_eval_ne {m : ℕ} (g : MvPolynomial (Fin m) ℂ) (hg : g ≠ 0) :
    ∃ x, MvPolynomial.eval x g ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hg (MvPolynomial.funext fun x => by simp [hc x])

theorem exists_line_param {m : ℕ} (g : MvPolynomial (Fin m) ℂ) (x v : Fin m → ℂ)
    (hx : MvPolynomial.eval x g ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ MvPolynomial.eval (fun i => x i + z * v i) g ≠ 0 := by
  have h0 : (lineMap x v g).eval 0 ≠ 0 := by rw [eval_lineMap]; simpa using hx
  have hL : lineMap x v g ≠ 0 := fun h => h0 (by rw [h, Polynomial.eval_zero])
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (lineMap x v g).roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hL] at hz
  refine ⟨z, hz.1, ?_⟩
  rw [← eval_lineMap]
  exact hz.2

theorem exists_relPrimeAway_discriminants_zero (h : MvPolynomial (Fin 0) ℂ) {Y : Type} [TopologicalSpace Y]
    (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hY : Nonempty Y) :
    ∃ f ∈ IntegralContinuousFunctions h p, ∃ f' ∈ IntegralContinuousFunctions h p, ∃ D D' : MvPolynomial (Fin 0) ℂ,
      HasDisc p hfin f D ∧ HasDisc p hfin f' D' ∧ D ≠ 0 ∧ D' ≠ 0 ∧ RelPrimeAway h D D' := by
  obtain ⟨y0⟩ := hY
  have hsub : ∀ y, p y = p y0 := fun y => Subsingleton.elim _ _
  have : DiscreteTopology Y := discrete_of_cover_pt p hp
  have hYfin : Finite Y := by
    have := (hfin (p y0)).to_subtype
    exact Finite.of_surjective (fun z : p ⁻¹' {p y0} => (z : Y)) (fun y => ⟨⟨y, hsub y⟩, rfl⟩)
  let ι := Finite.equivFin Y
  let f : Y → ℂ := fun y => ((ι y : ℕ) : ℂ)
  have hf : f ∈ IntegralContinuousFunctions h p :=
    ⟨continuous_of_discreteTopology, integral_natCast h _ (Nat.card Y) f (fun y => ⟨ι y, (ι y).2, rfl⟩)⟩
  have hinj : ∀ y y', f y = f y' → y = y' :=
    fun y y' e => ι.injective (Fin.ext (Nat.cast_injective e))
  have hc : FibreDiscriminant p hfin f (p y0) ≠ 0 :=
    fibreDiscriminant_ne_zero p hfin f (p y0) ⟨y0, rfl⟩ (fun y y' _ _ e => hinj y y' e)
  have hD : HasDisc p hfin f (MvPolynomial.C (FibreDiscriminant p hfin f (p y0))) := by
    refine ⟨0, fun x => ?_⟩
    rw [show x = p y0 from Subsingleton.elim _ _]
    simp
  have hC0 : (MvPolynomial.C (FibreDiscriminant p hfin f (p y0)) : MvPolynomial (Fin 0) ℂ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; exact hc
  refine ⟨f, hf, f, hf, _, _, hD, hD, hC0, hC0, fun q hq hqD _ => ?_⟩
  exact (hq.not_isUnit (isUnit_of_dvd_unit hqD (hc.isUnit.map MvPolynomial.C))).elim

theorem gen_sep (h5 : A5P) (h4 : A4P) {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℂ) (hh : h ≠ 0)
    {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hY : Nonempty Y) (x : NonvanishingLocus₃ h)
    (Q : Finset (MvPolynomial (Fin (m + 1)) ℂ))
    (hQi : ∀ q ∈ Q, Irreducible q) (hQx : ∀ q ∈ Q, MvPolynomial.eval (x : Fin (m + 1) → ℂ) q ≠ 0)
    (hQh : ∀ q ∈ Q, ¬ q ∣ h) :
    ∃ f ∈ IntegralContinuousFunctions h p, ∃ D : MvPolynomial (Fin (m + 1)) ℂ, HasDisc p hfin f D ∧ D ≠ 0 ∧ ∀ q ∈ Q, ¬ q ∣ D := by
  have hne := fibre_nonempty h p hp hfin hY
  let F : Set ℂ := Set.range (x : Fin (m + 1) → ℂ) ∪ ↑h.coeffs ∪ ⋃ q ∈ Q, ↑q.coeffs
  have hF : F.Finite := ((Set.finite_range _).union h.coeffs.finite_toSet).union
    (Q.finite_toSet.biUnion fun q _ => q.coeffs.finite_toSet)
  obtain ⟨k, hFk, s, hs, hs'⟩ := exists_generic m F hF
  have hxk : ∀ i, (x : Fin (m + 1) → ℂ) i ∈ k := fun i => hFk (Or.inl (Or.inl ⟨i, rfl⟩))
  have hcoef : ∀ g : MvPolynomial (Fin (m + 1)) ℂ, (↑g.coeffs ⊆ F) → ∀ μ, g.coeff μ ∈ k := by
    intro g hg μ
    by_cases h0 : g.coeff μ = 0
    · rw [h0]; exact k.zero_mem
    · exact hFk (hg (MvPolynomial.coeff_mem_coeffs μ h0))
  have hhF : ↑h.coeffs ⊆ F := fun c hc => Or.inl (Or.inr hc)
  have hqF : ∀ q ∈ Q, ↑q.coeffs ⊆ F := fun q hq c hc => Or.inr (Set.mem_biUnion hq hc)
  have lift : ∀ g : MvPolynomial (Fin (m + 1)) ℂ, (∀ μ, g.coeff μ ∈ k) →
      ∃ gk, MvPolynomial.map k.subtype gk = g := by
    intro g hg
    have hsub : ↑g.coeffs ⊆ Set.range k.subtype := by
      intro c hc
      obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hg μ⟩, rfl⟩
    exact MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
  let xk : Fin (m + 1) → k := fun i => ⟨_, hxk i⟩
  obtain ⟨hk, hhk⟩ := lift h (hcoef h hhF)
  have hroot : ∀ q ∈ Q, ∃ z : ℂ, z ≠ 0 ∧
      MvPolynomial.eval (fun i => (x : Fin (m + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (m + 1) → ℂ) i) q = 0 ∧
      MvPolynomial.eval (fun i => (x : Fin (m + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (m + 1) → ℂ) i) h ≠ 0 := by
    intro q hq
    obtain ⟨qk, hqk⟩ := lift q (hcoef q (hqF q hq))
    have hpx : MvPolynomial.eval (fun i => (xk i : ℂ)) (MvPolynomial.map k.subtype qk) ≠ 0 := by
      rw [hqk]; exact hQx q hq
    have hirr : Irreducible (MvPolynomial.map k.subtype qk) := by rw [hqk]; exact hQi q hq
    obtain ⟨z, hz0, hzq⟩ := line_exists_root hs xk qk hirr hpx
    have hzq' := hzq
    rw [evU_eq, hqk] at hzq'
    refine ⟨z, hz0, hzq', fun hzh => ?_⟩
    have hpr : Prime (MvPolynomial.map k.subtype qk) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hpg : ¬ MvPolynomial.map k.subtype qk ∣ MvPolynomial.map k.subtype hk := by
      rw [hqk, hhk]; exact hQh q hq
    have hg : evU xk s z hk = 0 := by rw [evU_eq, hhk]; exact hzh
    exact line_no_common_root hs xk qk hk hpr hpg hpx z hz0 hzq hg
  choose! zq hzq0 hzqq hzqh using hroot
  obtain ⟨zs, hzs0, hzsh⟩ := exists_line_param h (x : Fin (m + 1) → ℂ) (Fin.cons 1 s) x.2
  let Z : Finset ℂ := insert zs (Q.image zq)
  have hZ0 : (0 : ℂ) ∉ Z := by
    intro hz
    rcases Finset.mem_insert.mp hz with h0 | h0
    · exact hzs0 h0.symm
    · obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
      exact hzq0 q hq hq0
  have hZU : ∀ z ∈ Z,
      (fun i => (x : Fin (m + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (m + 1) → ℂ) i) ∈ NonvanishingLocus₃ h := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h0
    · exact hzsh
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h0
      exact hzqh q hq
  obtain ⟨b, hb, hsep⟩ := h5 h hh p hp hfin x k hxk (hcoef h hhF) s hs hs' Z hZ0 hZU
  obtain ⟨D, hD⟩ := exists_hasDisc h4 h hh p hp hfin hY b hb
  have hval : ∀ z ∈ Z,
      MvPolynomial.eval (fun i => (x : Fin (m + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (m + 1) → ℂ) i) D ≠ 0 := by
    intro z hz
    let u : NonvanishingLocus₃ h := ⟨_, hZU z hz⟩
    have hd : FibreDiscriminant p hfin b u ≠ 0 := fibreDiscriminant_ne_zero p hfin b u (hne u)
      (fun y y' hy hy' e => hsep z hz y y' (congrArg Subtype.val hy) (congrArg Subtype.val hy') e)
    exact hasDisc_eval_ne p hfin b D hD u hd
  refine ⟨b, hb, D, hD, fun hD0 => hval zs (Finset.mem_insert_self _ _) (by rw [hD0, map_zero]),
    fun q hq hqD => ?_⟩
  apply hval (zq q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
  obtain ⟨t, rfl⟩ := hqD
  rw [map_mul, hzqq q hq, zero_mul]

theorem exists_relPrimeAway_discriminants_succ (h4 : A4P) (h5 : A5P) {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℂ) (hh : h ≠ 0)
    {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hY : Nonempty Y) :
    ∃ f ∈ IntegralContinuousFunctions h p, ∃ f' ∈ IntegralContinuousFunctions h p, ∃ D D' : MvPolynomial (Fin (m + 1)) ℂ,
      HasDisc p hfin f D ∧ HasDisc p hfin f' D' ∧ D ≠ 0 ∧ D' ≠ 0 ∧ RelPrimeAway h D D' := by
  obtain ⟨x0, hx0⟩ := exists_eval_ne h hh
  obtain ⟨f, hf, D, hD, hD0, -⟩ :=
    gen_sep h5 h4 h hh p hp hfin hY ⟨x0, hx0⟩ ∅ (by simp) (by simp) (by simp)
  obtain ⟨x1, hx1⟩ := exists_eval_ne (h * D) (mul_ne_zero hh hD0)
  rw [map_mul] at hx1
  have hx1h : MvPolynomial.eval x1 h ≠ 0 := left_ne_zero_of_mul hx1
  have hx1D : MvPolynomial.eval x1 D ≠ 0 := right_ne_zero_of_mul hx1
  let P := (UniqueFactorizationMonoid.factors D).toFinset.filter (fun q => ¬ q ∣ h)
  have hPi : ∀ q ∈ P, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
  have hPD : ∀ q ∈ P, q ∣ D := fun q hq =>
    UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
  have hPx : ∀ q ∈ P, MvPolynomial.eval x1 q ≠ 0 := by
    intro q hq h0
    obtain ⟨t, ht⟩ := hPD q hq
    apply hx1D
    rw [ht, map_mul, h0, zero_mul]
  have hPh : ∀ q ∈ P, ¬ q ∣ h := fun q hq => (Finset.mem_filter.mp hq).2
  obtain ⟨f', hf', D', hD', hD'0, hnd⟩ := gen_sep h5 h4 h hh p hp hfin hY ⟨x1, hx1h⟩ P hPi hPx hPh
  refine ⟨f, hf, f', hf', D, D', hD, hD', hD0, hD'0, fun q hq hqD hqD' => ?_⟩
  by_contra hqh
  obtain ⟨q', hq'm, hass⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hD0 hq hqD
  have hq'P : q' ∈ P := Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hq'm, fun h' => hqh ((hass.dvd_iff_dvd_left).mpr h')⟩
  exact hnd q' hq'P ((hass.dvd_iff_dvd_left).mp hqD')

end NonPolarizableAndCovers

end
