import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace ArtinGaloisProofs.KisinCrystallineQuotient
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

def oE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev zE (E : Cf p) : ℤ_[p] →+* E := (algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p])

theorem coe_zE_eq_algebraMap (z : ℤ_[p]) : ((zE E z : E) : Ql p) = algebraMap ℤ_[p] (Ql p) z := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p)]; rfl

theorem isIntegral_padicInt_of_norm_le_one {β : Ql p} (h : ‖β‖ ≤ 1) : IsIntegral ℤ_[p] β := by
  have hi : IsIntegral ℚ_[p] β := Algebra.IsIntegral.isIntegral β
  have h1 := (spectralValue_le_one_iff (minpoly.monic hi)).1 h
  have h2 : ∀ k, ∃ z : ℤ_[p], (z : ℚ_[p]) = (minpoly ℚ_[p] β).coeff k := fun k =>
    ⟨⟨_, h1 k⟩, rfl⟩
  choose c hc using h2
  have lifts : (minpoly ℚ_[p] β) ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun k => ⟨c k, hc k⟩
  obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic lifts (minpoly.monic hi)
  refine ⟨q, hm, ?_⟩
  rw [← aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hq, minpoly.aeval]

section
variable {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A]

theorem nil_of (a : A) (h : ∀ φ : A →ₐ[E] Ql p, φ a = 0) : IsNilpotent a := by
  rw [nilpotent_iff_mem_prime]
  intro Q hQ
  by_contra ha
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  have := hQ
  have : Q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime Q
  let _ : Field (A ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.IsAlgebraic E (A ⧸ Q) := Algebra.IsAlgebraic.of_finite E _
  let ψ : (A ⧸ Q) →ₐ[E] Ql p := IsAlgClosed.lift
  have h0 := h (ψ.comp (Ideal.Quotient.mkₐ E Q))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_eq_zero_iff ψ ψ.toRingHom.injective,
    Ideal.Quotient.eq_zero_iff_mem] at h0
  exact ha h0

@[reducible] def padicIntAlgebraOfCoeffAlgebra (E : Cf p) (A : Type) [CommRing A] [Algebra E A] : Algebra ℤ_[p] A :=
  ((algebraMap E A).comp (zE E)).toAlgebra

theorem int_of (y : A) (h : ∀ φ : A →ₐ[E] Ql p, ‖φ y‖ ≤ 1) : @IsIntegral ℤ_[p] A _ _ (padicIntAlgebraOfCoeffAlgebra E A) y := by
  let _ := padicIntAlgebraOfCoeffAlgebra E A
  have : Fintype (A →ₐ[E] Ql p) := Fintype.ofFinite _
  choose P hP using fun φ : A →ₐ[E] Ql p => isIntegral_padicInt_of_norm_le_one (h φ)
  let Q := ∏ φ, P φ
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun φ _ => (hP φ).1
  have key : ∀ φ : A →ₐ[E] Ql p, φ (aeval y Q) = 0 := fun φ => by
    let φZ : A →ₐ[ℤ_[p]] Ql p :=
      { φ.toRingHom with commutes' := fun z => (φ.commutes (zE E z)).trans (coe_zE_eq_algebraMap (E := E) z) }
    have : φ (aeval y Q) = aeval (φ y) Q := (Polynomial.aeval_algHom_apply φZ y Q).symm
    rw [this, aeval_def, eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ φ) ((hP φ).2)
  obtain ⟨t, ht⟩ := nil_of _ key
  exact ⟨Q ^ t, hQ.pow t, by rw [← aeval_def, map_pow, ht]⟩

theorem alg_val (φ : A →ₐ[E] Ql p) (e : E) : φ (algebraMap E A e) = (e : Ql p) := φ.commutes e

def zO (E : Cf p) : ℤ_[p] →+* OE E :=
  (algebraMap ℤ_[p] (Ql p)).codRestrict (OE E) fun z => ⟨by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p)]; exact E.algebraMap_mem _, by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p)]
    exact (PadicAlgCl.norm_extends p _).le.trans z.2⟩

theorem oE_zO_eq_zE (z : ℤ_[p]) : oE E (zO E z) = zE E z := Subtype.ext (coe_zE_eq_algebraMap (E := E) z).symm

def ptF {R : CompleteNoetherianLocalAlgebra E} (F : R.R →+* A) (hF : ∀ o : OE E, F (algebraMap _ R.R o) = algebraMap E A (oE E o))
    (φ : A →ₐ[E] Ql p) : R.R →ₐ[OE E] Ql p :=
  ⟨φ.toRingHom.comp F, fun o => by
    change φ (F _) = _
    rw [hF, alg_val]; rfl⟩

theorem small {ι : Type} [Finite ι] (c : ι → ℝ) (h0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i < 1) (ε : ℝ)
    (he : 0 < ε) : ∃ K : ℕ, ∀ i, c i ^ K ≤ ε :=
  ((Filter.eventually_all (ι := ι)).2 fun i =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 i) (hc i)).eventually (ge_mem_nhds he)).exists

theorem small' {ι : Type} [Finite ι] (c : ι → ℝ) (q : ℝ) (h0 : 0 ≤ q) (hq : q < 1) :
    ∃ K : ℕ, ∀ i, q ^ K * c i ≤ 1 := by
  have := (Filter.eventually_all (ι := ι)).2 fun i =>
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).mul_const (c i)).eventually
      (ge_mem_nhds (show (0 : ℝ) * c i < 1 by simp))
  exact this.exists

open IsLocalRing in
theorem fin_img (fd : FiniteDimensional ℚ_[p] E) {R : CompleteNoetherianLocalAlgebra E} (F : R.R →+* A)
    (hF : ∀ o : OE E, F (algebraMap _ R.R o) = algebraMap E A (oE E o)) :
    ∃ (C : Subring A) (d : ℕ) (v : Fin d → A), (∀ i, v i ∈ C) ∧
      (∀ c ∈ C, ∃ z : Fin d → ℤ_[p], c = ∑ i, algebraMap E A (zE E (z i)) * v i) ∧
      (∀ r, F r ∈ C) ∧ (∀ a : A, ∃ k : ℕ, (p : A) ^ k * a ∈ C) ∧
      ∀ r ∈ maximalIdeal R.R, ∃ m : ℕ, ∃ c ∈ C, F r ^ m = (p : A) * c := by
  classical
  let _ := padicIntAlgebraOfCoeffAlgebra E A
  have p0 : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have pn : ‖(p : Ql p)‖ < 1 := LocalLiftingRing.norm_l
  obtain ⟨G, hG⟩ : (maximalIdeal R.R).FG := IsNoetherian.noetherian _
  have hK : ∀ g : G, ∃ K : ℕ, ∀ φ : A →ₐ[E] Ql p, ‖φ (F g)‖ ^ K ≤ ‖(p : Ql p)‖ := fun g =>
    small _ (fun _ => norm_nonneg _) (fun φ => LocalLiftingRing.pt_lt (ptF F hF φ) (hG ▸ Ideal.subset_span g.2))
      _ (norm_pos_iff.2 p0)
  choose K hK using hK
  let u : A := algebraMap E A (p : E)⁻¹
  have pu : (p : A) * u = 1 := by
    rw [← map_natCast (algebraMap E A), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), map_one]
  let w : G → A := fun g => F g ^ K g * u
  have hw : ∀ g : G, F g ^ K g = (p : A) * w g := fun g => by
    simp only [w]; rw [mul_left_comm, pu, mul_one]
  let Bs := Module.finBasis E A
  obtain ⟨k0, hk0⟩ := small' (fun x : (A →ₐ[E] Ql p) × Fin (Module.finrank E A) => ‖x.1 (Bs x.2)‖)
    ‖(p : Ql p)‖ (norm_nonneg _) pn
  let B' : Fin (Module.finrank E A) → A := fun t => (p : A) ^ k0 * Bs t
  have := (BreuilKisin.PointClosedness.ffO fd).1
  obtain ⟨f, ov, hov⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := PadicHodge.OE E)
  let ovA : Fin f → A := fun l => algebraMap E A ⟨(ov l : Ql p), (ov l).2.1⟩
  let X : Set A := Set.range ovA ∪ Set.range (fun g : G => F g) ∪ Set.range w ∪ Set.range B'
  have Xfin : X.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)
  have pinv : (((p : E)⁻¹ : E) : Ql p) = (p : Ql p)⁻¹ := by simp
  have Xint : ∀ x ∈ X, IsIntegral ℤ_[p] x := by
    rintro x (((⟨l, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨t, rfl⟩) <;> refine int_of _ fun φ => ?_
    · rw [alg_val]; exact (ov l).2.2
    · exact LocalLiftingRing.pt_le R (ptF F hF φ) g
    · simp only [w, u, map_mul, map_pow, alg_val, pinv, norm_mul, norm_pow, norm_inv]
      exact (mul_le_mul_of_nonneg_right (hK g φ) (inv_nonneg.2 (norm_nonneg _))).trans
        (le_of_eq (mul_inv_cancel₀ (norm_ne_zero_iff.2 p0)))
    · simp only [B', map_mul, map_pow, map_natCast, norm_mul, norm_pow]
      exact hk0 (φ, t)
  let C0 := Algebra.adjoin ℤ_[p] X
  obtain ⟨d, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (fg_adjoin_of_finite Xfin Xint)
  have memX : ∀ x ∈ X, x ∈ C0 := fun x hx => Algebra.subset_adjoin hx
  have spanC0 : ∀ c, c ∈ C0 ↔ c ∈ Submodule.span ℤ_[p] (Set.range v) := fun c => by
    rw [hv]; rfl
  have vC : ∀ i, v i ∈ C0 := fun i => (spanC0 _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have zC : ∀ c ∈ C0, ∃ z : Fin d → ℤ_[p], c = ∑ i, algebraMap E A (zE E (z i)) * v i := fun c hc => by
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((spanC0 c).1 hc)
    exact ⟨z, hz.symm.trans (Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)⟩
  have ιC : ∀ z, algebraMap E A (zE E z) ∈ C0 := fun z => C0.algebraMap_mem z
  have OC : ∀ o : OE E, algebraMap E A (oE E o) ∈ C0 := fun o => by
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1
      (hov.symm ▸ Submodule.mem_top (x := (⟨o, o.2.1, LocalLiftingRing.nle o⟩ : PadicHodge.OE E)))
    have e : oE E o = ∑ l, zE E (z l) * ⟨(ov l : Ql p), (ov l).2.1⟩ := by
      apply Subtype.ext
      have := congrArg (fun x : PadicHodge.OE E => (x : Ql p)) hz
      simp only [Algebra.smul_def] at this
      push_cast at this
      rw [IntermediateField.coe_sum]
      simp only [IntermediateField.coe_mul, coe_zE_eq_algebraMap]
      exact this.symm
    rw [e, map_sum]
    exact Subalgebra.sum_mem _ fun l _ => by
      rw [map_mul]; exact C0.mul_mem (ιC _) (memX _ (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  let J := maximalIdeal R.R
  have Fo : ∀ o : OE E, F (algebraMap _ R.R o) ∈ C0 := fun o => (hF o).symm ▸ OC o
  have FGm : ∀ g : G, F g ∈ C0 := fun g => memX _ (Or.inl (Or.inl (Or.inr ⟨g, rfl⟩)))
  have wm : ∀ g : G, w g ∈ C0 := fun g => memX _ (Or.inl (Or.inr ⟨g, rfl⟩))
  have Bm : ∀ t, B' t ∈ C0 := fun t => memX _ (Or.inr ⟨t, rfl⟩)
  have JG : J = Ideal.span (G : Set R.R) := hG.symm
  have GJ : ∀ g ∈ G, g ∈ J := fun g hg => by rw [JG]; exact Ideal.subset_span hg
  have lin : ∀ z ∈ J, ∃ z₀, F z₀ ∈ C0 ∧ z₀ ∈ J ∧ z - z₀ ∈ J ^ 2 := fun z hz => by
    rw [JG] at hz
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hz
    choose o ho using fun g => R.res (c g)
    refine ⟨∑ g ∈ G, algebraMap _ R.R (o g) * g, ?_, ?_, ?_⟩
    · rw [map_sum]
      exact Subalgebra.sum_mem _ fun g hg => by rw [map_mul]; exact C0.mul_mem (Fo _) (FGm ⟨g, hg⟩)
    · exact sum_mem fun g hg => J.mul_mem_left _ (GJ g hg)
    · rw [← hc, ← Finset.sum_sub_distrib]
      exact sum_mem fun g hg => by
        rw [smul_eq_mul, ← sub_mul, pow_two]; exact Ideal.mul_mem_mul (ho g) (GJ g hg)
  have step : ∀ N : ℕ, ∀ x ∈ J ^ N, ∃ a, F a ∈ C0 ∧ a ∈ J ^ N ∧ x - a ∈ J ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      intro x _
      obtain ⟨o, ho⟩ := R.res x
      exact ⟨_, Fo o, by simp, by rw [zero_add, pow_one]; exact ho⟩
    | succ N ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
      · obtain ⟨a, ha, ha', hya⟩ := ih y hy
        obtain ⟨z₀, hz₀, hz₀', hzz⟩ := lin z hz
        refine ⟨a * z₀, by rw [map_mul]; exact C0.mul_mem ha hz₀, by
          rw [pow_succ]; exact Ideal.mul_mem_mul ha' hz₀', ?_⟩
        have e : y * z - a * z₀ = (y - a) * z + a * (z - z₀) := by ring
        rw [e]
        refine add_mem ?_ ?_
        · rw [pow_succ]; exact Ideal.mul_mem_mul hya hz
        · rw [show N + 1 + 1 = N + 2 by ring, pow_add]; exact Ideal.mul_mem_mul ha' hzz
      · obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
        obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
        refine ⟨a₁ + a₂, by rw [map_add]; exact C0.add_mem b₁ b₂, add_mem c₁ c₂, ?_⟩
        rw [add_sub_add_comm]; exact add_mem d₁ d₂
  have apx : ∀ (N : ℕ) (r : R.R), ∃ a, F a ∈ C0 ∧ r - a ∈ J ^ N := by
    intro N
    induction N with
    | zero => intro r; exact ⟨0, by simp [C0.zero_mem], by simp⟩
    | succ N ih =>
      intro r
      obtain ⟨a, ha, hra⟩ := ih r
      obtain ⟨a', ha', -, h'⟩ := step N _ hra
      exact ⟨a + a', by rw [map_add]; exact C0.add_mem ha ha', by rw [← sub_sub]; exact h'⟩
  let 𝔟 : Ideal R.R := Ideal.span (Set.range fun g : G => (g : R.R) ^ K g)
  obtain ⟨N0, hN0⟩ : ∃ N : ℕ, J ^ N ≤ 𝔟 := Ideal.exists_pow_le_of_le_radical_of_fg
    (by rw [JG]; exact Ideal.span_le.2 fun g hg => ⟨K ⟨g, hg⟩, Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩⟩)
    (by rw [JG]; exact ⟨G, rfl⟩)
  have bF : ∀ m ∈ 𝔟, ∃ c : G → R.R, F m = (p : A) * ∑ g, F (c g) * w g := fun m hm => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R.R).1 hm
    refine ⟨c, ?_⟩
    simp only [smul_eq_mul, map_sum, map_mul, map_pow, hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  let _ : Algebra R.R A := F.toAlgebra
  let T : Submodule R.R A := Submodule.span R.R (Set.range v)
  have sm : ∀ (r : R.R) (a : A), r • a = F r * a := fun _ _ => rfl
  have ιT : ∀ (z : ℤ_[p]) (t : A), t ∈ T → algebraMap E A (zE E z) * t ∈ T := fun z t ht => by
    have : algebraMap E A (zE E z) * t = (algebraMap _ R.R (zO E z)) • t := by rw [sm, hF, oE_zO_eq_zE]
    rw [this]; exact T.smul_mem _ ht
  have C0T : ∀ c ∈ C0, c ∈ T := fun c hc => by
    obtain ⟨z, rfl⟩ := zC c hc
    exact sum_mem fun i _ => ιT _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have c1 : ∀ r i, ∃ c ∈ C0, ∃ t ∈ T, F r * v i = c + (p : A) * t := fun r i => by
    obtain ⟨a, ha, hra⟩ := apx N0 r
    obtain ⟨c, hc⟩ := bF _ (hN0 hra)
    refine ⟨F a * v i, C0.mul_mem ha (vC i), ∑ g, c g • (w g * v i),
      sum_mem fun g _ => T.smul_mem _ (C0T _ (C0.mul_mem (wm g) (vC i))), ?_⟩
    have e : F r = F a + F (r - a) := by rw [map_sub]; ring
    rw [e, hc]
    simp only [sm, Finset.mul_sum, Finset.sum_mul, add_mul]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by ring
  have c2 : ∀ x ∈ T, ∃ c ∈ C0, ∃ t ∈ T, x = c + (p : A) * t := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨v i, vC i, 0, T.zero_mem, by simp⟩
    | zero => exact ⟨0, C0.zero_mem, 0, T.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, t, ht, rfl⟩ := hx
      obtain ⟨c', hc', t', ht', rfl⟩ := hy
      exact ⟨c + c', C0.add_mem hc hc', t + t', T.add_mem ht ht', by ring⟩
    | smul s x _ hx =>
      obtain ⟨c, hc, t, ht, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := zC c hc
      choose c' hc' t' ht' e using fun i => c1 s i
      refine ⟨∑ i, algebraMap E A (zE E (z i)) * c' i,
        Subalgebra.sum_mem _ fun i _ => C0.mul_mem (ιC _) (hc' i),
        ∑ i, algebraMap E A (zE E (z i)) * t' i + s • t,
        T.add_mem (sum_mem fun i _ => ιT _ _ (ht' i)) (T.smul_mem _ ht), ?_⟩
      have e' : ∀ i, F s * (algebraMap E A (zE E (z i)) * v i) =
          algebraMap E A (zE E (z i)) * c' i + (p : A) * (algebraMap E A (zE E (z i)) * t' i) :=
        fun i => by rw [mul_left_comm, e i]; ring
      rw [sm, sm, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun i _ => e' i, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
  have pJ : (p : R.R) ∈ J := by
    have := R.lam (p : OE E) (by simpa using LocalLiftingRing.norm_l (l := p))
    rwa [map_natCast] at this
  have c3 : ∀ x ∈ T, x ∈ C0 := fun x hx => by
    have c2' : ∀ y : T, ∃ (z : Fin d → ℤ_[p]) (t : T),
        (y : A) = ∑ i, algebraMap E A (zE E (z i)) * v i + (p : A) * t := fun y => by
      obtain ⟨c, hc, t, ht, e⟩ := c2 y y.2
      obtain ⟨z, rfl⟩ := zC c hc
      exact ⟨z, ⟨t, ht⟩, e⟩
    choose zz tt htt using c2'
    let sq : ℕ → T := fun k => Nat.rec ⟨x, hx⟩ (fun _ y => tt y) k
    let S : ℕ → Fin d → ℤ_[p] := fun k i => ∑ j ∈ Finset.range k, (p : ℤ_[p]) ^ j * zz (sq j) i
    have hS : ∀ k, x = ∑ i, algebraMap E A (zE E (S k i)) * v i + (p : A) ^ k * (sq k).1 := by
      intro k
      induction k with
      | zero => simp [S, sq]
      | succ k ih =>
        rw [ih, htt (sq k)]
        have e1 : sq (k + 1) = tt (sq k) := rfl
        rw [e1]
        simp only [S, Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast, add_mul,
          Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        ring
    have cau : ∀ i, ∀ m n, m ≤ n → S m i - S n i ∈ (IsLocalRing.maximalIdeal ℤ_[p]) ^ m := by
      intro i m n hmn
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
      refine ⟨-∑ j ∈ Finset.range l, (p : ℤ_[p]) ^ j * zz (sq (m + j)) i, ?_⟩
      simp only [S, Finset.sum_range_add, pow_add]
      rw [mul_neg, Finset.mul_sum]
      simp only [← mul_assoc]
      ring
    choose L hL using fun i => LocalLiftingRing.prec_ex (I := IsLocalRing.maximalIdeal ℤ_[p]) (fun k => S k i) (cau i)
    have hL' : ∀ k i, ∃ μ : ℤ_[p], S k i - L i = (p : ℤ_[p]) ^ k * μ := fun k i => by
      have := hL i k
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      exact this
    let σ := ∑ i, algebraMap E A (zE E (L i)) * v i
    have σC : σ ∈ C0 := Subalgebra.sum_mem _ fun i _ => C0.mul_mem (ιC _) (vC i)
    have key : ∀ k : ℕ, ∃ y ∈ T, x - σ = (p : A) ^ k * y := fun k => by
      choose μ hμ using hL' k
      refine ⟨∑ i, algebraMap E A (zE E (μ i)) * v i + sq k,
        T.add_mem (sum_mem fun i _ => ιT _ _ (Submodule.subset_span ⟨i, rfl⟩)) (sq k).2, ?_⟩
      have e : ∀ i, S k i = L i + (p : ℤ_[p]) ^ k * μ i := fun i => by rw [← hμ]; ring
      conv_lhs => rw [hS k]
      simp only [σ, e, map_add, map_mul, map_pow, map_natCast, add_mul, Finset.sum_add_distrib, mul_add,
        Finset.mul_sum]
      ring
    have : Module.Finite R.R T := Module.Finite.span_of_finite R.R (Set.finite_range v)
    have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := R.R) (M := T) J
      (IsLocalRing.maximalIdeal.isMaximal R.R).ne_top
    have mem : (⟨x - σ, T.sub_mem hx (C0T _ σC)⟩ : T) ∈ (⨅ i : ℕ, J ^ i • ⊤ : Submodule R.R T) := by
      refine Submodule.mem_iInf _ |>.2 fun k => ?_
      obtain ⟨y, hy, e⟩ := key k
      have : (⟨x - σ, T.sub_mem hx (C0T _ σC)⟩ : T) = ((p : R.R) ^ k) • (⟨y, hy⟩ : T) :=
        Subtype.ext (by change x - σ = (p : R.R) ^ k • y; rw [e, sm, map_pow, map_natCast])
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow pJ k) Submodule.mem_top
    rw [hb, Submodule.mem_bot] at mem
    have := congrArg Subtype.val mem
    simp only [ZeroMemClass.coe_zero, sub_eq_zero] at this
    rw [this]; exact σC
  have FR : ∀ r, F r ∈ C0 := fun r => c3 _ (by
    rw [show F r = r • (1 : A) by rw [sm, mul_one]]
    exact T.smul_mem _ (C0T 1 C0.one_mem))
  refine ⟨C0.toSubring, d, v, vC, zC, FR, fun a => ?_, fun r hr => ?_⟩
  · obtain ⟨k1, hk1⟩ := small' (fun t => ‖((Bs.repr a t : E) : Ql p)‖) ‖(p : Ql p)‖ (norm_nonneg _) pn
    have om : ∀ t, (p : Ql p) ^ k1 * ((Bs.repr a t : E) : Ql p) ∈ OE E := fun t =>
      LocalLiftingRing.mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E p) _) (Bs.repr a t).2, by
        rw [norm_mul, norm_pow]; exact hk1 t⟩
    refine ⟨k0 + k1, ?_⟩
    have e : (p : A) ^ (k0 + k1) * a = ∑ t, algebraMap E A (oE E ⟨_, om t⟩) * B' t := by
      conv_lhs => rw [← Bs.sum_repr a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : oE E ⟨_, om t⟩ = (p : E) ^ k1 * Bs.repr a t := Subtype.ext (by simp [oE])
      rw [this, Algebra.smul_def, map_mul, map_pow, map_natCast]
      simp only [B']
      ring
    rw [e]
    exact Subalgebra.sum_mem _ fun t _ => C0.mul_mem (OC _) (Bm t)
  · obtain ⟨c, hc⟩ := bF _ (hN0 (Ideal.pow_mem_pow hr N0))
    refine ⟨N0, ∑ g, F (c g) * w g, Subalgebra.sum_mem _ fun g _ => C0.mul_mem (FR _) (wm g), ?_⟩
    rw [← hc, map_pow]
end
end ArtinGaloisProofs.KisinCrystallineQuotient
