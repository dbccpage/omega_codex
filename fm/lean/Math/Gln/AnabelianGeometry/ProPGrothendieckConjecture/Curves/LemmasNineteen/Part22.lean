import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
def spO (p : ℕ) [Fact p.Prime] : Subring (Qb p) where
  carrier := {c | ‖c‖ ≤ 1}
  mul_mem' := fun {a b} x y => (norm_mul_le a b).trans (mul_le_one₀ x (norm_nonneg b) y)
  one_mem' := norm_one.le
  add_mem' := fun {a b} x y => (IsUltrametricDist.norm_add_le_max a b).trans (max_le x y)
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' := fun {a} x => (norm_neg a).trans_le x
theorem exists_algEquiv_lift_residue_automorphism {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (κ : spO p →+* k) (hs : Function.Surjective κ) (hk : ∀ c : spO p, ‖c.1‖ < 1 → κ c = 0) (σ : k ≃+* k) :
    ∃ (g : Qb p ≃ₐ[ℚ_[p]] Qb p) (G : spO p →+* spO p), (∀ c, (G c).1 = g c) ∧ ∀ c, κ (G c) = σ (κ c) := by
  have : IsGalois ℚ_[p] (Qb p) := ⟨⟩
  have : IsInvariantSubring (Qb p ≃ₐ[ℚ_[p]] Qb p) (spO p) := ⟨fun g x hx => (spectralNorm_eq_of_equiv g x).symm.trans_le hx⟩
  let _ : TopologicalSpace (spO p) := ⊥
  have : DiscreteTopology (spO p) := ⟨rfl⟩
  have : ContinuousSMul (Qb p ≃ₐ[ℚ_[p]] Qb p) (spO p) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (x : Qb p)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let F := FixedPoints.subring (spO p) (Qb p ≃ₐ[ℚ_[p]] Qb p)
  have : Algebra.IsInvariant F (spO p) (Qb p ≃ₐ[ℚ_[p]] Qb p) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := MarkedExtensions₂.M.exists_smul_lifting_residue_automorphism (A := F) (G := Qb p ≃ₐ[ℚ_[p]] Qb p) κ hs σ (by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (b : Qb p)).2 fun g => congrArg Subtype.val (hb g)
    have a1 : ‖a‖ ≤ 1 := by rw [← norm_algebraMap' (Qb p), ha]; exact b.2
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 (PadicInt.denseRange_natCast (p := p)) ⟨a, a1⟩ 1 one_pos
    have h1 : ‖a - n‖ < 1 := by rw [← dist_eq_norm]; exact hn
    have h2 := hk (b - n) (by rw [← norm_algebraMap' (Qb p), map_sub, ha, map_natCast] at h1; exact h1)
    rw [map_sub, map_natCast, sub_eq_zero] at h2
    change σ (κ b) = κ b
    rw [h2, map_natCast])
  exact ⟨g, MulSemiringAction.toRingHom _ _ g, fun _ => rfl, hg⟩
theorem exists_aeval_reduction_eq_aeval {R C K k E ι : Type} [CommRing R] [Field C] [Field K] [Algebra C K] [Field k] [Field E] [Algebra k E] (A : Subring K) (r : A →+* E) (s : R →+* C) (j : R →+* A) (κ : R →+* k)
    (hj : ∀ c, (j c).1 = algebraMap _ _ (s c)) (hκ : ∀ c, r (j c) = algebraMap _ _ (κ c)) (m : ι → A) (P : MvPolynomial ι R) :
    ∃ a : A, a.1 = MvPolynomial.aeval (fun i => (m i).1) (P.map s) ∧ r a = MvPolynomial.aeval (fun i => r (m i)) (P.map κ) := by
  refine ⟨MvPolynomial.eval₂Hom j m P, ?_, ?_⟩ <;> induction P using MvPolynomial.induction_on <;> simp_all
theorem finsum_quotient_comap_smul_eq {G F E : Type} [Group G] [Group F] [AddCommMonoid E] [MulAction F E] (f : G →* F) (hf : Function.Surjective f) (U : Subgroup F) (P : E) (hP : ∀ γ ∈ U, γ • P = P) :
    ∑ᶠ q : G ⧸ U.comap f, f q.out • P = ∑ᶠ q : F ⧸ U, q.out • P := by
  refine finsum_eq_of_bijective (fun q => (f q.out : F ⧸ U)) ⟨fun a b h => ?_, fun q => ?_⟩ fun q => ?_
  · rw [← a.out_eq', ← b.out_eq']
    exact QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 h)
  · obtain ⟨g, e⟩ := hf q.out
    obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul (U.comap f) g
    refine ⟨g, ?_⟩
    simp only [k, map_mul, e]
    rw [QuotientGroup.mk_mul_of_mem _ (show f h ∈ U from h.2), QuotientGroup.out_eq']
  · obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul U (f q.out)
    rw [k, mul_smul, hP _ h.2]
theorem sub_sum_lt_one_of_pow_prime_pow {F ι : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {p : ℕ} [hp : Fact p.Prime] (h : v p < 1) (n : ℕ) (s : Finset ι) (f g : ι → F) (z : F) (hf : ∀ i, v (f i) ≤ 1) (hz : v z ≤ 1)
    (e : ∀ i, v (f i ^ p ^ n - g i) < 1) (w : v (z ^ p ^ n - ∑ i ∈ s, g i) < 1) : v (z - ∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.sum_empty, sub_zero] at w ⊢
    rwa [map_pow, pow_lt_one_iff_of_nonneg (v.nonneg z) (pow_ne_zero _ hp.out.ne_zero)] at w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at w ⊢
    have z1 := abv_sub_le_of_le hv hz (hf a)
    have := et_frob hv h n z1 (hf a)
    rw [sub_add_cancel] at this
    rw [← sub_sub]
    refine ih _ z1 ?_
    convert abv_sub_lt_of_lt hv (abv_sub_lt_of_lt hv w this) (e a) using 2
    ring
theorem neg_mem_forms {p : ℕ} (X : CharPTower p) (U : Subgroup X.F) {m : X.E} (h : m ∈ X.M U) : -m ∈ X.M U := by
  obtain ⟨⟨f, f1, rfl⟩, h⟩ := h
  refine ⟨⟨f⁻¹, fun γ g => by rw [smul_inv'', f1 γ g], ?_⟩, fun W s a => by rw [neg_div]; exact neg_mem (h W s a)⟩
  rw [X.d.leibniz_inv, smul_eq_mul]
  by_cases o : f = 0
  · simp [o]
  · field_simp
theorem exists_eq_sum_prod_of_mem_Sy {p : ℕ} (X : CharPTower p) (U : Subgroup X.F) {n : ℕ} (o : Odd n) {P : X.E} (h : P ∈ X.DegreeAddSubgroup U n) : ∃ (N : ℕ) (m : Fin N → Fin n → X.E), (∀ i j, m i j ∈ X.M U) ∧ P = ∑ i, ∏ j, m i j := by
  induction h using AddSubgroup.closure_induction with
  | mem a h =>
    obtain ⟨m, h, rfl⟩ := h
    exact ⟨1, fun _ => m, fun _ => h, by simp⟩
  | zero => exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
  | add a b _ _ h k =>
    obtain ⟨N, m, h, rfl⟩ := h
    obtain ⟨N', m', k, rfl⟩ := k
    refine ⟨N + N', Fin.append m m', fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i, by simp [Fin.sum_univ_add]⟩
    · simpa using h i
    · simpa using k i
  | neg a _ h =>
    obtain ⟨N, m, h, rfl⟩ := h
    exact ⟨N, fun i j => -m i j, fun i j => neg_mem_forms X U (h i j), by simp [Finset.prod_neg, o.neg_one_pow]⟩
theorem constantFormsAreLeadingTerms_of (fr : TowerFrameLemma) (p0 : P0) (p6 : P6) (p7 : P7) (gv : MeansOverUnramifiedLayer) : ConstantFormsAreLeadingTerms := by
  intro p hp Y T v D x auxiliaryFullCondition na vc xf dx oy ζ t hζ rt ker c y ⟨c1, O, hO, hc⟩ hy
  obtain ⟨va, fo, -⟩ := fr p Y T v D x auxiliaryFullCondition na vc xf dx oy
  obtain ⟨X, A, r, ρ, ok, mA, r0, ρc, ρs, ρk, ra, rk, rM⟩ := p0 p Y T v D x auxiliaryFullCondition na vc xf dx oy
  have it : ∀ d, t d = 1 ↔ d ∈ AuxiliaryGroupSubset T v := fun d => Set.ext_iff.1 ker d
  have ir : ∀ d, ρ d = 1 ↔ d ∈ AuxiliaryGroupSubset T v := fun d => Set.ext_iff.1 ρk d
  have lg : ∀ (O : OpenSubgroup Y.Q) y, AuxiliaryGroupSubset T v ⊆ O → y ^ p ∈ fx (Qb p) T.af O → p * D y / y ∈ fx (Qb p) T.af O ∧ p * D y / y ∈ A := fun O y h k => by
    by_cases o : y = 0
    · rw [o, div_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    have e : p * D y / y = D (y ^ p) / y ^ p := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.out.ne_zero y]
      field_simp
    obtain ⟨d1, d2⟩ := (fo O h).1.1.1.2.2.2.2 _ k
    have f := div_mem d1 k
    rw [e, mA]
    refine ⟨f, ?_, fun d i => (tower_mem_fixedField_iff T _ _).1 f d (h i)⟩
    rw [map_div₀, div_le_one (v.pos (pow_ne_zero _ o))]
    rwa [dx, map_one, mul_one] at d2
  let j : spO p →+* A := ((algebraMap _ T.KK).comp (spO p).subtype).codRestrict A fun c => (mA _).2 ⟨(vc _).trans_le c.2, fun d _ => T.lin.1 d _⟩
  choose κ' hκ using fun c => (rk (r (j c))).2 ⟨j c, c.1, rfl, rfl⟩
  have ij := (algebraMap X.k X.E).injective
  let κ : spO p →+* X.k := ⟨⟨⟨κ', ij (by simp only [← hκ, map_one])⟩, fun a b => ij (by simp only [map_mul, ← hκ])⟩, ij (by simp only [← hκ, map_zero]), fun a b => ij (by simp only [map_add, ← hκ])⟩
  replace hκ : ∀ c, r (j c) = algebraMap _ _ (κ c) := hκ
  have κ0 : ∀ c : spO p, ‖c.1‖ < 1 → κ c = 0 := fun c h => ij (by rw [← hκ, map_zero, r0]; exact (vc _).trans_lt h)
  have κs : Function.Surjective κ := fun b => by
    obtain ⟨a, c, e, f⟩ := (rk _).1 ⟨b, rfl⟩
    exact ⟨⟨c, (vc c).symm.trans_le (e ▸ ((mA _).1 a.2).1)⟩, ij (by rw [← hκ, ← f]; exact congrArg r (Subtype.ext e.symm))⟩
  have eO : (O.toSubgroup.map ρ).comap ρ = O.toSubgroup := Subgroup.comap_map_eq_self fun d h => hO ((ir d).1 h)
  let V : OpenSubgroup X.F := ⟨O.toSubgroup.map ρ, (ρc.isClosedMap.isQuotientMap ρc ρs).isOpen_preimage.1 (by
    change IsOpen (((O.toSubgroup.map ρ).comap ρ : Subgroup Y.Q) : Set Y.Q)
    rw [eO]
    exact O.isOpen)⟩
  have fc : ∀ σ, X.ConstantAutomorphismCondition V σ → σ (κ ⟨c, c1⟩) = κ ⟨c, c1⟩ := fun σ si => by
    obtain ⟨g, G, g1, g2⟩ := exists_algEquiv_lift_residue_automorphism κ κs κ0 σ
    rw [← g2, ← sub_eq_zero, ← map_sub]
    refine κ0 _ ((congrArg (‖· - c‖) (g1 ⟨c, c1⟩)).trans_lt (hc g ?_))
    rintro n y P e _ hy rfl ho co lt
    obtain ⟨P, rfl⟩ : ∃ Q, MvPolynomial.map (spO p).subtype Q = P := MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a h => by
      obtain ⟨i, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 h
      exact ⟨⟨_, co i⟩, rfl⟩
    let m : Fin n → A := fun i => ⟨_, (lg O _ hO (hy i)).2⟩
    obtain ⟨a, a1, a2⟩ := exists_aeval_reduction_eq_aeval A r _ j κ (fun _ => rfl) hκ m P
    obtain ⟨b, b1, b2⟩ := exists_aeval_reduction_eq_aeval A r _ j κ (fun _ => rfl) hκ m (P.map G)
    have := si n (fun i => r (m i)) (P.map κ) e (fun i => (rM V _).2 ⟨m i, y i, eO.symm ▸ hy i, rfl, rfl⟩) ((ho.of_map (spO p).subtype_injective).map κ) (a2.symm.trans ((r0 a).2 (a1 ▸ lt)))
    rw [MvPolynomial.map_map, show σ.toRingHom.comp κ = κ.comp G from RingHom.ext fun c => (g2 c).symm, ← MvPolynomial.map_map, ← b2, r0, b1, MvPolynomial.map_map] at this
    rwa [MvPolynomial.map_map, show g.toRingEquiv.toRingHom.comp (spO p).subtype = (spO p).subtype.comp G from RingHom.ext fun c => (g1 c).symm]
  obtain ⟨U₀, -, h6⟩ := p6 p X V hp.out ok
  obtain ⟨U, hU, h7⟩ := p7 p X U₀ hp.out ok
  obtain ⟨m1, m2⟩ := lg ⊤ y (Set.subset_univ _) hy
  let m : A := ⟨_, m2⟩
  obtain ⟨a, h6⟩ := h6 _ hU _ fc (r m) ((rM _ _).2 ⟨m, y, (tower_mem_fixedField_iff T _ _).2 fun d _ => (tower_mem_fixedField_top_iff T _).1 hy d, rfl, rfl⟩)
  obtain ⟨b, P, hP, h7⟩ := h7 _ (pow_ne_zero _ hp.out.ne_zero) _ h6 fun γ _ => by
    obtain ⟨d, rfl⟩ := ρs γ
    rw [smul_pow', smul_comm, ← ra d m m ((tower_mem_fixedField_top_iff T _).1 m1 d).symm]
  rw [← pow_mul, ← pow_add] at h7
  rw [← pow_add] at hP
  obtain ⟨n, w, hw, rfl⟩ := exists_eq_sum_prod_of_mem_Sy X _ (hp.out.odd_of_ne_two Y.odd).pow hP
  choose u z z1 z2 z3 using fun i j => (rM U.toOpenSubgroup _).1 (hw i j)
  let O' := U.toOpenSubgroup.comap ρ ρc
  have iO : AuxiliaryGroupSubset T v ⊆ O' := fun d h => show ρ d ∈ U.toSubgroup from (ir d).2 h ▸ one_mem _
  obtain ⟨μ, U', e, e1, e2, e3⟩ := gv p Y T v D ζ t x na vc hζ rt va it oy.1.1 dx O' (a + b) n z (fun d h => iO ((it d).1 h)) z1
  let Q : A := ∑ i, ∏ j, u i j
  have Q1 : Q.1 = ∑ i, ∏ j, p * D (z i j) / z i j := by simp only [Q, ← z2]; push_cast; rfl
  have Q2 : r Q = ∑ i, ∏ j, w i j := by simp only [Q, map_sum, map_prod, z3]
  have Q3 : Q.1 ∈ fx (Qb p) T.af O' := Q1 ▸ sum_mem fun i _ => prod_mem fun j _ => (lg O' _ iO (z1 i j)).1
  rw [← Q1] at e3
  have vμ : v μ ≤ 1 := by
    have := et_int na ((v.map_sub _ _).trans_lt e3) ((mA _).1 Q.2).1
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg μ) (pow_ne_zero _ hp.out.ne_zero)] at this
  let f := ρ.comp t.range.subtype
  have fs : Function.Surjective f := fun γ => by
    obtain ⟨d, rfl⟩ := ρs γ
    have := (ir _).2 ((it (d⁻¹ * t d)).1 (by simp [rt.2.1]))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact ⟨t.rangeRestrict d, this.symm⟩
  have oH : IsOpen (U.toSubgroup.comap f : Set t.range) := O'.isOpen.preimage continuous_subtype_val
  have xt := gm_head.2.2 p Y T v D ζ t x na vc hζ rt va it oy.1.1 dx (U.toSubgroup.comap f) U' e μ inferInstance oH (fun d h => e1 ⟨d.2, h⟩) vμ e2
  refine ((gm_head.2.1 p Y T v D ζ t x na vc hζ rt va it oy.1.1 dx).2 _ xt).1 _ ?_
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range rt.1)
  have := Subgroup.quotient_finite_of_isOpen _ oH
  have := Fintype.ofFinite (t.range ⧸ U.toSubgroup.comap f)
  rw [← Q2, ← finsum_quotient_comap_smul_eq f fs _ _ fun γ h => by
    obtain ⟨d, rfl⟩ := ρs γ
    exact (ra d Q Q ((tower_mem_fixedField_iff T _ _).1 Q3 d h).symm).symm, finsum_eq_sum_of_fintype] at h7
  let B : Y.Q → A := fun d => ⟨T.af d Q, (mA _).2 ⟨(va _ _).trans_le ((mA _).1 Q.2).1, fun i h => by
    have := ((mA _).1 Q.2).2 (d⁻¹ * i * d) ((it _).1 (by simp [(it i).2 h]))
    conv_rhs => rw [← this]
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]⟩⟩
  have vp : v (p : T.KK) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) T.KK), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  rw [finsum_eq_sum_of_fintype, Algebra.smul_def]
  refine sub_sum_lt_one_of_pow_prime_pow na vp (a + b) _ _ (fun q => T.af q.out Q) _ (fun q => (va _ _).trans_le vμ) ((mA _).1 (j ⟨c, c1⟩ * m).2).1 (fun q => by rw [← map_pow, ← map_sub, va]; exact e3) ?_
  have := (r0 ((j ⟨c, c1⟩ * m) ^ p ^ (a + b) - ∑ q : t.range ⧸ U.toSubgroup.comap f, B q.out)).1 (by
    rw [map_sub, map_pow, map_mul, hκ, ← Algebra.smul_def, h7, sub_eq_zero]
    refine Eq.trans ?_ (map_sum r _ _).symm
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (ra q.out.1 Q (B q.out.1) rfl).symm)
  push_cast at this
  exact this
end ProPGrothendieck.CurveTowers.S
