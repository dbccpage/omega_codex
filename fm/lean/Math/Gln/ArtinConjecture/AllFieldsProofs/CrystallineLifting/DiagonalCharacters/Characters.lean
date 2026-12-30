import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DiagonalCharacters.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalFamilyCharacters
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem exists_inertia (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    ∃ g : 𝒦.fixingSubgroup, HasDeg g.1 0 ∧ ∀ n : ℕ, n ≠ 0 → epsL g.1 ^ n ≠ 1 := by
  have hlt := Padic.norm_p_lt_one (p := p)
  have h1 : ‖(1 + (p : ℚ_[p]))‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'), norm_one]
    exact max_eq_left hlt.le
  have ne : (1 + (p : ℚ_[p])) ≠ 0 := fun e => by simp [e] at h1
  let u : (𝒦)ˣ := Units.mk0 (algebraMap ℚ_[p] 𝒦 (1 + p)) ((map_ne_zero _).2 ne)
  have hu : ‖(u : 𝒦)‖ = 1 := by rw [Units.val_mk0, norm_algebraMap', h1]
  refine ⟨art 𝒦 u, hasDeg_artinMap (n := 0) (by rw [hu, one_pow, pow_zero]), fun n hn e => ?_⟩
  have c := cyclotomicCharacter_artinMap (K := 𝒦) u
  rw [Units.val_mk0, Algebra.norm_algebraMap] at c
  have v : ((1 + (p : ℚ_[p])) ^ Module.finrank ℚ_[p] 𝒦).valuation = 0 := by
    have v1 : (1 + (p : ℚ_[p])).valuation = 0 := by
      have := Padic.norm_eq_zpow_neg_valuation ne
      rw [h1, eq_comm, zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast (Fact.out (p := p.Prime)).ne_one)] at this
      omega
    rw [Padic.valuation_pow, v1, mul_zero]
  rw [v, neg_zero, zpow_zero, mul_one] at c
  change (((epsL (art 𝒦 u).1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = _ at c
  have := congrArg (fun x : ℤ_[p]ˣ => ((x : ℤ_[p]) : ℚ_[p])) e
  simp only [Units.val_pow_eq_pow_val, PadicInt.coe_pow, c, ← pow_mul, Units.val_one, PadicInt.coe_one] at this
  have nat : (((1 + p) ^ (Module.finrank ℚ_[p] 𝒦 * n) : ℕ) : ℚ_[p]) = ((1 : ℕ) : ℚ_[p]) := by push_cast; exact this
  exact (Nat.one_lt_pow (Nat.mul_ne_zero Module.finrank_pos.ne' hn)
    (Nat.lt_add_of_pos_right (Fact.out (p := p.Prime)).pos)).ne' (Nat.cast_injective nat)

theorem diag_mul {m : ℕ} {R : Type} [CommRing R] (A B : Matrix (Fin m) (Fin m) R) (ha : ∀ i j, j < i → A i j = 0)
    (hb : ∀ i j, j < i → B i j = 0) (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  rcases lt_or_gt_of_ne hj with h | h
  · rw [ha i j h, zero_mul]
  · rw [hb j i h, mul_zero]

variable {E : PField p} {ϖ : IntegerSubring₂ E}

theorem map_one_of_mul (h : IsUniformiserCubeDvd ϖ) {G : Type} [Group G] {χ : G → IntegerSubring₂ E} (hm : ∀ g k, χ (g * k) = χ g * χ k)
    (h1 : ∀ g, ϖ ∣ χ g - 1) : χ 1 = 1 := by
  have e : χ 1 * 1 = χ 1 * χ 1 := by rw [mul_one, ← hm, mul_one]
  exact ((isUnit_of_dvd_sub_one h (h1 1)).mul_left_cancel e).symm

theorem exists_char (h : IsUniformiserCubeDvd ϖ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]
    (χ₀ χ₁ : 𝒦.fixingSubgroup → IntegerSubring₂ E) (a b : 𝒦.fixingSubgroup → IntegerSubring₂ E) (z z' d : IntegerSubring₂ E)
    (hd : ϖ * d = z' - z) (hz : ϖ ^ 3 ∣ z - 1) (hz' : ϖ ^ 3 ∣ z' - 1)
    (m0 : ∀ g k, χ₀ (g * k) = χ₀ g * χ₀ k) (m1 : ∀ g k, χ₁ (g * k) = χ₁ g * χ₁ k)
    (c0 : LC ϖ χ₀) (c1 : LC ϖ χ₁) (u0 : ∀ g, ϖ ^ 3 ∣ χ₀ g - 1) (u1 : ∀ g, ϖ ^ 3 ∣ χ₁ g - 1)
    (d0 : ∀ s, (HasDeg s.1 0 → χ₀ s = a s) ∧ (HasDeg s.1 (resDeg 𝒦) → χ₀ s = b s * z))
    (d1 : ∀ s, (HasDeg s.1 0 → χ₁ s = a s) ∧ (HasDeg s.1 (resDeg 𝒦) → χ₁ s = b s * z')) :
    ∃ ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ, IsCont (IntegralPowerSeries₄ E) (fun s => (ψ s : IntegralPowerSeries₄ E)) ∧
      (∀ s, (ψ s : IntegralPowerSeries₄ E) - 1 ∈ piR ϖ) ∧ (∀ s, HasDeg s.1 0 → (ψ s : IntegralPowerSeries₄ E) = cX (a s)) ∧
      (∀ s, HasDeg s.1 (resDeg 𝒦) → (ψ s : IntegralPowerSeries₄ E) = cX (b s) * (cX z + cX d * xX)) ∧
      ∀ s, AtX 0 (ψ s : IntegralPowerSeries₄ E) (χ₀ s) ∧ AtX ϖ (ψ s : IntegralPowerSeries₄ E) (χ₁ s) := by
  have ne := unif_ne_zero h
  obtain ⟨zu, rfl⟩ := isUnit_of_dvd_sub_one h ((dvd_pow_self ϖ three_ne_zero).trans hz)
  let r : IntegerSubring₂ E := ↑zu⁻¹ * d
  have hzr : (zu : IntegerSubring₂ E) * r = d := Units.mul_inv_cancel_left zu d
  have hr : ϖ ^ 2 ∣ r := by
    refine dvd_mul_of_dvd_right ((mul_dvd_mul_iff_left ne).1 ?_) _
    rw [hd, ← pow_succ']; simpa using dvd_sub hz' hz
  obtain ⟨ν, νc, νm, ν0, ν1, hdense⟩ := exists_degMap 𝒦
  have one0 : χ₀ 1 = 1 := map_one_of_mul h m0 fun g => (dvd_pow_self ϖ three_ne_zero).trans (u0 g)
  have one1 : χ₁ 1 = 1 := map_one_of_mul h m1 fun g => (dvd_pow_self ϖ three_ne_zero).trans (u1 g)
  have νone : ν 1 = 0 := by simpa using νm 1 1
  let F : 𝒦.fixingSubgroup →* IntegralPowerSeries₄ E :=
    { toFun := fun s => cX (χ₀ s) * bin r (ν s)
      map_one' := by simp [one0, νone, bin_zero, cX]
      map_mul' := fun g k => by simp only [m0, νm, bin_add, cX, map_mul]; ring }
  have co (s : 𝒦.fixingSubgroup) (m : ℕ) :
      PowerSeries.coeff m (F s) = χ₀ s * (r ^ m * phi E (Ring.choose (ν s) m)) := by
    show PowerSeries.coeff m (cX (χ₀ s) * bin r (ν s)) = _
    rw [cX, PowerSeries.coeff_C_mul, coeff_bin]
  have hcoe (s : 𝒦.fixingSubgroup) : ((F.toHomUnits s : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) = F s := rfl
  have lcF (m : ℕ) : LC ϖ fun s => PowerSeries.coeff m (F s) := by
    simp only [co]
    exact c0.mul ((lc_const _).mul (lc_phi h ((PadicInt.continuous_choose m).comp νc)))
  have eF0 (s) (hs : HasDeg s.1 0) : F s = cX (a s) := by
    show cX (χ₀ s) * bin r (ν s) = _
    rw [(d0 s).1 hs, ν0 s hs, bin_zero, mul_one]
  have eF1 (s) (hs : HasDeg s.1 (resDeg 𝒦)) : F s = cX (b s) * (cX (zu : IntegerSubring₂ E) + cX d * xX) := by
    show cX (χ₀ s) * bin r (ν s) = _
    rw [(d0 s).2 hs, ν1 s hs, bin_one, ← hzr]
    simp only [cX, map_mul]; ring
  refine ⟨F.toHomUnits, ?_, fun s => ?_, fun s hs => eF0 s hs, fun s hs => eF1 s hs, fun s => ⟨?_, ?_⟩⟩
  · simp only [hcoe]; exact isCont_powerSeries_of_coeff h lcF
  · rw [hcoe]
    obtain ⟨q, hq⟩ : cX (ϖ ^ 2) ∣ F s - 1 := C_dvd fun m => by
      rw [map_sub, co]
      cases m with
      | zero => simpa using (pow_dvd_pow ϖ (show 2 ≤ 3 by omega)).trans (u0 s)
      | succ m => simpa using ((hr.trans (dvd_pow_self r m.succ_ne_zero)).mul_right _).mul_left _
    rw [hq, cX, map_pow, sq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp [cX])))
  · rw [hcoe, AtX, Ideal.mem_span_singleton, cX, cX, map_zero, sub_zero, xX, PowerSeries.X_dvd_iff]
    have := co s 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at this
    simp [this]
  · rw [hcoe, AtX]
    let q := Ideal.Quotient.mk (Ideal.span {xX - cX (E := E) ϖ})
    let H : Subgroup 𝒦.fixingSubgroup :=
      { carrier := {s | q (F s) = q (cX (χ₁ s))}
        one_mem' := by simp [one1, cX]
        mul_mem' := fun {g k} hg hk => by
          show q (F (g * k)) = q (cX (χ₁ (g * k)))
          rw [map_mul F, map_mul q, show q (F g) = _ from hg, show q (F k) = _ from hk, m1, ← map_mul q]
          congr 1
          simp [cX]
        inv_mem' := fun {g} hg => by
          show q (F g⁻¹) = q (cX (χ₁ g⁻¹))
          have u : IsUnit (q (F g)) := (F.toHomUnits g).isUnit.map q
          refine u.mul_left_cancel ?_
          have e : cX (χ₁ g) * cX (χ₁ g⁻¹) = (1 : IntegralPowerSeries₄ E) := by
            simp only [cX, ← map_mul, ← m1, mul_inv_cancel, one1, map_one]
          rw [← map_mul q, ← map_mul F, mul_inv_cancel, map_one F, show q (F g) = _ from hg, ← map_mul q, e] }
    have h0 : ∀ s, HasDeg s.1 0 → s ∈ H := fun s hs => by
      show q (F s) = _
      rw [eF0 s hs, (d1 s).1 hs]
    have hf : ∀ s, HasDeg s.1 (resDeg 𝒦) → s ∈ H := fun s hs => by
      show q (F s) = _
      rw [eF1 s hs, (d1 s).2 hs, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
      refine ⟨cX (b s) * cX d, ?_⟩
      rw [show z' = (zu : IntegerSubring₂ E) + ϖ * d by linear_combination -hd]
      simp only [cX, map_mul, map_add]; ring
    refine (mem_span_iff ne _).2 fun k => ?_
    have cl : IsClosed {t | ϖ ^ (k + 1) ∣ psum ϖ k (F t - cX (χ₁ t))} := by
      refine LC.isClosed ?_ _
      refine LC.sum _ fun m _ => LC.mul ?_ (lc_const _)
      simp only [map_sub]
      refine (lcF m).sub ?_
      simp only [cX, PowerSeries.coeff_C]
      split_ifs
      · exact c1
      · exact lc_const _
    refine cl.closure_subset_iff.2 (fun t ht => ?_) (hdense H h0 hf s)
    exact (mem_span_iff ne _).1 ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ht) k

theorem l8chars_core (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (Vinf : PadicHodge.LRep p C.N)
    {I : Type} (V₀ : MatrixFunctionTuple C 𝒦 I) (z₀ : I → Fin C.N → PadicAlgCl p) (h : IsUniformiserCubeDvd ϖ) (D : TriangularIntegralData C 𝒦 Vinf V₀ z₀ ϖ) :
    ∃ ψ : I → Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ, ∀ u,
      (∀ i, IsCont (IntegralPowerSeries₄ E) fun s => (ψ u i s : IntegralPowerSeries₄ E)) ∧ (∀ i s, (ψ u i s : IntegralPowerSeries₄ E) - 1 ∈ piR ϖ) ∧
      (∀ i s, HasDeg s.1 0 → (ψ u i s : IntegralPowerSeries₄ E) = cX ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) ∧
      (∀ i s, HasDeg s.1 (resDeg 𝒦) → (ψ u i s : IntegralPowerSeries₄ E) = cX ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * interpolatedMarks D u i) ∧
      (∀ i s, AtX 0 (ψ u i s : IntegralPowerSeries₄ E) (D.vi s i i) ∧ AtX ϖ (ψ u i s : IntegralPowerSeries₄ E) (D.v0 u s i i)) := by
  have dv {A : Mat (2 * C.b) (IntegerSubring₂ E)} (hA : ∀ i j, (A - 1) i j ∈ Ideal.span {ϖ ^ 3}) (i : Fin C.N) : ϖ ^ 3 ∣ A i i - 1 := by
    simpa [Ideal.mem_span_singleton] using hA i i
  have key : ∀ u (i : Fin C.N), _ := fun u i => exists_char h 𝒦 (fun s => D.vi s i i) (fun s => D.v0 u s i i)
    (fun s => ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) (fun s => ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E))
    (D.zi i) (D.z0 u i) (D.d u i) (D.hd u i) (Ideal.mem_span_singleton.1 (D.mzi i))
    (Ideal.mem_span_singleton.1 (D.mz0 u i))
    (fun g k => by rw [D.rep_map_mul]; exact diag_mul _ _ (D.rep_upperTriangular g) (D.rep_upperTriangular k) i)
    (fun g k => by rw [D.mul0]; exact diag_mul _ _ (D.tri0 u g) (D.tri0 u k) i)
    (lc_entry h D.conti i i) (lc_entry h (D.cont0 u) i i) (fun g => dv (D.mi g) i) (fun g => dv (D.m0 u g) i)
    (fun s => D.rep_diag_eq s i) (fun s => D.deg0 u s i)
  choose ψ hψ using key
  exact ⟨ψ, fun u => ⟨fun i => (hψ u i).1, fun i s => (hψ u i).2.1 s, fun i s => (hψ u i).2.2.1 s,
    fun i s => (hψ u i).2.2.2.1 s, fun i s => (hψ u i).2.2.2.2 s⟩⟩

theorem ratio_at (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]
    (e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ) (he : ∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1))
    (ψ : Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (hψ : ∀ i s, HasDeg s.1 0 → (ψ i s : IntegralPowerSeries₄ E) = cX ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) (i j : Fin C.N) (hij : i < j) :
    ∃ (g : 𝒦.fixingSubgroup) (c : IntegerSubring₂ E), c ≠ 0 ∧ ((ψ i / ψ j) g : IntegralPowerSeries₄ E) = cX ((e g : IntegerSubring₂ E) * (1 + c)) := by
  obtain ⟨g, hg, inf⟩ := exists_inertia 𝒦
  let M : ℤ := C.h i - C.h j
  let U : (IntegerSubring₂ E)ˣ := e g ^ (M - 1)
  refine ⟨g, (U : IntegerSubring₂ E) - 1, fun hc => ?_, ?_⟩
  · have hU : U = 1 := Units.ext (sub_eq_zero.1 hc)
    have hM : M - 1 ≠ 0 := by
      have h1 : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by have := Fin.lt_def.1 hij; omega
      have h2 : (2 : ℤ) ≤ C.κ := by
        have hp := (Fact.out (p := p.Prime)).two_le
        have h3 : 4 ≤ p ^ 2 := by nlinarith
        have h4 := Nat.le_of_dvd C.κ_pos C.dvd_κ
        omega
      have : M = (C.κ : ℤ) * ((j.val : ℤ) - i.val) := by simp only [M, Const.h]; ring
      nlinarith
    obtain ⟨n, hn0, hn⟩ : ∃ n : ℕ, 0 < n ∧ e g ^ n = 1 :=
      isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hM, hU⟩)
    refine inf n hn0.ne' (Units.ext (PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_)))
    have := congrArg (fun x : (IntegerSubring₂ E)ˣ => ((x : IntegerSubring₂ E) : PadicAlgCl p)) hn
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, he, toQ, Units.val_one, OneMemClass.coe_one] at this
    simpa using this
  · have eu (l : Fin C.N) : ψ l g = Units.map (PowerSeries.C (R := IntegerSubring₂ E)).toMonoidHom (e g ^ C.h l) :=
      Units.ext (hψ l g hg)
    show ((ψ i g / ψ j g : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) = _
    rw [eu, eu, ← map_div, div_eq_mul_inv, ← zpow_sub, add_sub_cancel, ← Units.val_mul, ← zpow_one_add, add_sub_cancel]
    rfl

end ArtinAllFieldsProofs.DiagonalFamilyCharacters
