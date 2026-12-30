import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Flatness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
namespace AndreFlatness

theorem Model.smul_mem_span {A P ι κ : Type} [CommRing A] [CommRing P] [Algebra A P] [Fintype ι] [Fintype κ]
    {ℓ m : ℕ} {ϖ : A} (hϖ : ∀ a, ϖ * a = 0 → a = 0) (hP : IsPreperfectoid ℓ (algebraMap A P ϖ))
    (M : Model ℓ ϖ P) (c : ι → M.C) (r : κ → ι → A) {G : M.C}
    (hG : ∀ k, IsNilpotent (G * ∑ i, algebraMap A M.C (r k i) * c i)) {γ : P} (hγ : M.π G ∣ γ ^ m) (N : ℕ) :
    (fun i => γ * M.π (c i)) ∈
      Submodule.span P ((algebraMap A P ∘ ·) '' {a | ∀ k, ϖ ^ N ∣ ∑ i, r k i * a i}) := by
  obtain ⟨y, hy⟩ := M.surjective.exists.1 (hγ.trans (pow_dvd_pow γ m.le_succ))
  obtain ⟨M₁, φ₁, e₁, w, hw⟩ := M.exists_roots (b := fun _ : Unit => γ)
    (fun _ => Polynomial.monic_X_pow_sub_C (G * y) m.succ_ne_zero) (by simp [hy])
  have h₁ : w () ^ (m + 1) = φ₁ G * φ₁ y := by simpa [sub_eq_zero] using (hw ()).2
  have : ∀ k, ∀ᶠ n : ℕ in .atTop, (w () * φ₁ (∑ i, algebraMap A M.C (r k i) * c i)) ^ n = 0 := fun k => by
    obtain ⟨n, hn⟩ := (hG k).map φ₁
    refine Filter.eventually_atTop.2 ⟨(m + 1) * n, fun _ h => pow_eq_zero_of_le h ?_⟩
    rw [pow_mul, mul_pow, h₁, ← zero_dvd_iff, ← hn, map_mul]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul (dvd_mul_right _ _) (dvd_pow_self _ m.succ_ne_zero)) _
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 this).exists
  obtain ⟨M₂, φ₂, e₂, h₂⟩ := M₁.exists_dvd_of_pow_eq_zero hϖ hP n N
  have hc := M₂.isFlatMod.mem_span (Ideal.mem_span_singleton_self (ϖ ^ N)) r
    (c := fun i => φ₂ (w () * φ₁ (c i))) fun k => by
      simpa [Finset.mul_sum, mul_left_comm] using h₂ _ (hn k)
  obtain ⟨j, u, a, e⟩ := Submodule.mem_span_set'.1 hc
  choose b hb hab using fun i => (a i).2
  refine Submodule.mem_span_set'.2 ⟨j, M₂.π ∘ u,
    fun i => ⟨_, b i, fun k => Ideal.mem_span_singleton.1 (hb i k), rfl⟩, funext fun i => ?_⟩
  simpa [← hab, e₂, e₁, (hw ()).1] using congrArg (fun f => M₂.π (f i)) e

open AddMonoidAlgebra in
theorem Model.nonempty_mvPolynomial {O P σ : Type} [CommRing O] [CommRing P] [Algebra (MvPolynomial σ O) P]
    {ℓ : ℕ} {ϖ : O} (h : IsPreperfectoid ℓ ϖ)
    (hX : ∀ i, ∃ F : Multiplicative ℚ≥0 →* P, F (.ofAdd 1) = algebraMap (MvPolynomial σ O) P (.X i))
    (hP : ∀ b : P, b ∈ Subring.closure (Set.range fun F : Multiplicative ℚ≥0 →* P => F (.ofAdd 1))) :
    Nonempty (Model ℓ (MvPolynomial.C ϖ : MvPolynomial σ O) P) := by
  choose F hF using hX
  let A := MvPolynomial σ O
  let R := O[σ →₀ ℚ≥0]
  let j : (σ →₀ ℕ) →+ σ →₀ ℚ≥0 := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ≥0)
  let χ : A →ₐ[O] R := mapDomainAlgHom O O j
  let _ : Algebra A R := χ.toRingHom.toAlgebra
  have : IsScalarTower O A R := .of_algHom χ
  have hχ : ∀ α c, algebraMap A R (MvPolynomial.monomial α c) = single (j α) c := fun α c => mapDomain_single
  have : Module.Free A R := by
    let K := {α : σ →₀ ℚ≥0 // ∀ i, α i < 1}
    have floor : ∀ (k : K) (α : σ →₀ ℕ) i, ⌊(j α + k.1) i⌋₊ = α i := fun k α i =>
      (Nat.floor_eq_iff zero_le).2 (by simp [j, k.2 i])
    have bij : Function.Bijective fun a : Σ _ : K, σ →₀ ℕ => j a.2 + a.1.1 := by
      refine ⟨?_, fun α => ?_⟩
      · rintro ⟨k, α⟩ ⟨k', α'⟩ (e : j α + k.1 = j α' + k'.1)
        obtain rfl : α = α' := Finsupp.ext fun i => by rw [← floor k, e, floor]
        rw [Subtype.ext (add_left_cancel e)]
      · refine ⟨⟨⟨α.mapRange (fun a => a - ⌊a⌋₊) (by simp), fun i => ?_⟩, α.mapRange (⌊·⌋₊) (by simp)⟩,
          Finsupp.ext fun i => add_tsub_cancel_of_le (Nat.floor_le zero_le)⟩
        exact (tsub_lt_iff_left (Nat.floor_le zero_le)).2 (Nat.lt_floor_add_one _)
    let L : (K →₀ A) →ₗ[A] R := Finsupp.linearCombination A fun k => single k.1 1
    let b := Finsupp.basis fun _ : K => MvPolynomial.basisMonomials σ O
    let E := b.equiv (AddMonoidAlgebra.basis _ O) (.ofBijective _ bij)
    have e : L.restrictScalars O = E.toLinearMap := b.ext fun a => by
      rw [LinearEquiv.coe_coe, b.equiv_apply]
      simp only [b, L, Finsupp.coe_basis, LinearMap.restrictScalars_apply, Finsupp.linearCombination_single,
        Algebra.smul_def, MvPolynomial.coe_basisMonomials, hχ]
      exact (single_mul_single _ _ _ _).trans (by rw [one_mul]; rfl)
    exact .of_equiv (.ofBijective L (show Function.Bijective (L.restrictScalars O) from e ▸ E.bijective))
  let π : R →+* P := liftNCRingHom ((algebraMap A P).comp MvPolynomial.C) (monomials F) fun _ _ => .all _ _
  have hπ : ∀ α c, π (algebraMap A R (MvPolynomial.monomial α c)) =
      algebraMap A P (.C c) * monomials F (.ofAdd (j α)) := fun α c => by
    rw [hχ]; exact liftNCRingHom_single _ _ _ _ _
  refine Model.nonempty (R := R) ?_ ⟨π, RingHom.congr_fun (f := π.comp (algebraMap A R))
    (MvPolynomial.ringHom_ext (fun c => (hπ 0 c).trans (by simp; rfl))
      fun i => (hπ _ 1).trans (by simp [j, hF]))⟩ hP
  rw [show algebraMap A R (.C ϖ) = algebraMap O R ϖ from χ.commutes ϖ]
  exact h.addMonoidAlgebra

section cone
open MvPolynomial
variable {O σ D : Type} [CommRing O] [CommRing D] (q : ℕ)

def conePoint (χ : MvPolynomial σ O →+* D) (u : D) : MvPolynomial (Option σ) O →+* D :=
  eval₂Hom (χ.comp C) fun o => o.elim u fun i => u ^ q * χ (X i)

variable {q}

theorem exists_homogenization {a : MvPolynomial σ O} {n : ℕ} (h : q * a.totalDegree ≤ n) :
    ∃ a', ∀ (D : Type) [CommRing D] (χ : MvPolynomial σ O →+* D) u, conePoint q χ u a' = u ^ n * χ a := by
  refine ⟨∑ α ∈ a.support, X none ^ (n - q * α.sum fun _ e => e) * C (a.coeff α) *
    α.prod fun i e => X (some i) ^ e, fun D _ χ u => ?_⟩
  conv_rhs => rw [a.as_sum, map_sum, Finset.mul_sum]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun α hα => ?_)
  rw [← pow_sub_mul_pow u ((Nat.mul_le_mul_left q (le_totalDegree hα)).trans h), monomial_eq]
  simp only [conePoint, Finsupp.prod, Finsupp.sum, map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_C,
    Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.comp_apply]
  ring

theorem exists_homogenization_monic {f : Polynomial (MvPolynomial σ O)} (hf : f.Monic) {n : ℕ}
    (h : ∀ k, q * (f.coeff k).totalDegree ≤ n * (f.natDegree - k)) :
    ∃ f' : Polynomial (MvPolynomial (Option σ) O), f'.Monic ∧
      ∀ (D : Type) [CommRing D] (χ : MvPolynomial σ O →+* D) u z,
        f'.eval₂ (conePoint q χ u) (u ^ n * z) = (u ^ n) ^ f.natDegree * f.eval₂ χ z := by
  choose a ha using fun k => exists_homogenization (h k)
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt fun i : Fin f.natDegree => a i),
    fun D _ χ u z => ?_⟩
  rw [f.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_range, mul_add, add_comm, Polynomial.eval₂_add,
    Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by simp [hf, mul_pow])
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, ha, ← pow_sub_mul_pow (u ^ n) i.2.le]
  ring

theorem exists_isNilpotent_mul [Nontrivial O] {R : Type} [CommRing R] (χ : MvPolynomial (Option σ) O →+* R)
    (ρ : R) (E : ℕ) (h : ∀ (D : Type) [CommRing D] (φ : R →+* D) (χ₀ : MvPolynomial σ O →+* D) (u : Dˣ),
      φ.comp χ = conePoint q χ₀ u → ∃ ρ₀, χ₀.IsIntegralElem ρ₀ ∧ φ ρ = u ^ E * ρ₀) :
    ∃ (g : MvPolynomial σ O) (g' : MvPolynomial (Option σ) O) (e : ℕ) (y : R), g ≠ 0 ∧
      IsNilpotent ((χ g' + ρ * y) * ρ) ∧
      ∀ (D : Type) [CommRing D] (χ₀ : MvPolynomial σ O →+* D) u, conePoint q χ₀ u g' = u ^ e * χ₀ g := by
  let D := Localization.Away (χ (X none))
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := D) (χ (X none))
  let χ₀ : MvPolynomial σ O →+* D := eval₂Hom (((algebraMap R D).comp χ).comp C)
    fun i => (u⁻¹ : Dˣ) ^ q * algebraMap R D (χ (X (some i)))
  have hχ : (algebraMap R D).comp χ = conePoint q χ₀ u := ringHom_ext (by simp [conePoint, χ₀]) fun o => by
    cases o <;> simp [conePoint, χ₀, ← hu, ← mul_assoc, ← mul_pow]
  obtain ⟨ρ₀, ⟨H, hH, hH₀⟩, hρ⟩ := h D _ χ₀ u hχ
  obtain ⟨H₁, e₁, hH₁⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hH.ne_zero 0
  generalize H.rootMultiplicity 0 = k at e₁
  rw [map_zero, sub_zero] at e₁ hH₁
  rw [e₁, ← H₁.X_mul_divX_add] at hH₀
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hH₀
  obtain ⟨g', hg'⟩ := exists_homogenization (le_refl (q * (H₁.coeff 0).totalDegree))
  generalize q * (H₁.coeff 0).totalDegree = n at hg'
  obtain ⟨j, y, hy⟩ := IsLocalization.Away.surj (χ (X none)) (H₁.divX.eval₂ χ₀ ρ₀)
  obtain ⟨j', hj'⟩ := IsLocalization.Away.exists_of_eq (S := D) (χ (X none))
    (a := (χ (X none) ^ (j + E) * χ g' + ρ * y * χ (X none) ^ n) * ρ ^ k) (b := 0) (by
      simp only [map_mul, map_add, map_pow, map_zero, ← hy, ← hu, hρ,
        show algebraMap R D (χ g') = _ from RingHom.congr_fun hχ g', hg']
      linear_combination (u : D) ^ (j + E + n + E * k) * hH₀)
  refine ⟨H₁.coeff 0, X none ^ (j' + j + E) * g', j' + j + E + n, y * χ (X none) ^ (n + j'),
    mt Polynomial.X_dvd_iff.2 hH₁, ⟨k + 1, ?_⟩, fun D _ χ₀ u => ?_⟩
  · rw [mul_pow, ← zero_dvd_iff]
    refine dvd_trans (dvd_of_eq ?_) (mul_dvd_mul (dvd_pow_self _ k.succ_ne_zero) (pow_dvd_pow ρ k.le_succ))
    rw [map_mul, map_pow]
    linear_combination -hj'
  · rw [map_mul, hg', pow_add u _ n, mul_assoc]
    simp [conePoint]

theorem totalDegree_coeff_conePoint [Nontrivial O] (a : MvPolynomial (Option σ) O) (μ ν : ℚ≥0) :
    ((q * totalDegree ((.single μ 1 * conePoint q (algebraMap _ _) (.single 1 1) a :
      AddMonoidAlgebra (MvPolynomial σ O) ℚ≥0).coeff ν) : ℕ) : ℚ≥0) ≤ ν := by
  let Deg (c : AddMonoidAlgebra (MvPolynomial σ O) ℚ≥0) := ∀ ν, ((q * (c.coeff ν).totalDegree : ℕ) : ℚ≥0) ≤ ν
  have mul : ∀ c μ (b : MvPolynomial σ O), Deg c → ((q * b.totalDegree : ℕ) : ℚ≥0) ≤ μ →
      Deg (.single μ b * c) := fun c μ b hc hb ν => by
    by_cases h : ∃ d, μ + d = ν
    · obtain ⟨d, rfl⟩ := h
      refine le_trans ?_ (add_le_add hb (hc d))
      rw [← Nat.cast_add, Nat.cast_le, ← mul_add]
      exact Nat.mul_le_mul_left _ (by simpa using totalDegree_mul b (c.coeff d))
    · rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ (not_exists.1 h)]
      simp
  refine mul _ _ _ ?_ (by simp) ν
  induction a using MvPolynomial.induction_on with
  | C c => intro ν; by_cases h : ν = 0 <;> simp [conePoint, h]
  | add a b ha hb =>
    intro ν
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (le_max_iff.1 (totalDegree_add _ _)).elim
      (fun h => (Nat.cast_le.2 (Nat.mul_le_mul_left q h)).trans (ha ν))
      fun h => (Nat.cast_le.2 (Nat.mul_le_mul_left q h)).trans (hb ν)
  | mul_X a o ha =>
    rw [map_mul, mul_comm]
    rcases o with _ | i
    · simpa [conePoint] using mul _ 1 1 ha (by simp)
    · simpa [conePoint] using mul _ q (X i) ha (by simp)

end cone

end AndreFlatness

open AndreFlatness AddMonoidAlgebra in
theorem colon_capturing {O B σ ι κ : Type} [CommRing O] [HasAllRoots O] [CommRing B] [HasAllRoots B]
    [Algebra O B] [Fintype σ] [Fintype ι] [Fintype κ] {ℓ q : ℕ} (hℓ : ℓ.Prime) (_hq : 0 < q) (x : σ → B)
    (s : ι → B) (n : ι → ℕ)
    (hs : ∀ i, ∃ f : Polynomial (MvPolynomial σ O), f.Monic ∧
      f.eval₂ (MvPolynomial.aeval x).toRingHom (s i) = 0 ∧
      ∀ k, q * (f.coeff k).totalDegree ≤ n i * (f.natDegree - k))
    (r : κ → ι → MvPolynomial σ O) (hr : ∀ k, ∑ i, MvPolynomial.aeval x (r k i) * s i = 0) :
    ∃ g : MvPolynomial σ O, g ≠ 0 ∧ ∀ (γ : B) (m N : ℕ), MvPolynomial.aeval x g ∣ γ ^ m →
      γ • s ∈ Submodule.span B ((fun a i => MvPolynomial.aeval x (a i)) ''
        {a : ι → MvPolynomial σ O | (∀ i, q * (a i).totalDegree ≤ n i) ∧
          ∀ k, (ℓ : MvPolynomial σ O) ^ N ∣ ∑ i, r k i * a i}) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := HasAllRoots.exists_root (ℓ : O) ℓ hℓ.pos
  have hO := HasAllRoots.isPreperfectoid hℓ hϖ
  let A := MvPolynomial (Option σ) O
  let ev : MvPolynomial σ O →+* B := (MvPolynomial.aeval x).toRingHom
  obtain ⟨_, hA⟩ : ∃ _ : Algebra A B[ℚ≥0],
    algebraMap A B[ℚ≥0] = conePoint q ((algebraMap B B[ℚ≥0]).comp ev) (single 1 1) := ⟨RingHom.toAlgebra _, rfl⟩
  have hP : IsPreperfectoid ℓ (algebraMap A B[ℚ≥0] (.C ϖ)) := by
    rw [hA, conePoint, MvPolynomial.eval₂Hom_C]
    exact (HasAllRoots.isPreperfectoid (ϖ := ev (.C ϖ)) hℓ
      (by rw [← map_pow, ← map_pow, hϖ, map_natCast, map_natCast])).addMonoidAlgebra
  have powers : ∀ μ b, ∃ F : Multiplicative ℚ≥0 →* B[ℚ≥0], F (.ofAdd 1) = single μ b := fun μ b => by
    obtain ⟨F, rfl⟩ := HasAllRoots.exists_powers b
    exact ⟨⟨⟨fun a => single (μ * a.toAdd) (F a), by simp [one_def]⟩, by simp [mul_add]⟩, by simp⟩
  obtain ⟨M₀⟩ := Model.nonempty_mvPolynomial (σ := Option σ) (P := B[ℚ≥0]) hO
    (fun o => by rw [hA]; cases o <;> simpa [conePoint] using powers _ _)
    fun b => b.induction_linear (zero_mem _) (fun _ _ => add_mem) fun μ b => Subring.subset_closure (powers μ b)
  choose f hf hfs hfd using hs
  choose f' hf' ef' using fun i => exists_homogenization_monic (hf i) (hfd i)
  obtain ⟨M, φ, -, c, hc⟩ := M₀.exists_roots (fun i => (hf' i).map (algebraMap A M₀.C))
    (b := fun i => single 1 1 ^ n i * algebraMap B _ (s i)) fun i => by
      rw [Polynomial.eval₂_map, M₀.π.comp_algebraMap, hA, ef', ← Polynomial.hom_eval₂, hfs, map_zero, mul_zero]
  simp only [Polynomial.eval₂_map, AlgHom.comp_algebraMap] at hc
  obtain ⟨E, hE⟩ := Finite.exists_le fun a : κ × ι => q * (r a.1 a.2).totalDegree + n a.2
  choose r' hr' using fun k i => exists_homogenization (Nat.le_sub_of_add_le (hE (k, i)))
  have hnE : ∀ (_ : κ) i, n i ≤ E := fun k i => le_of_add_le_right (hE (k, i))
  have rel : ∀ k (D : Type) [CommRing D] (χ : MvPolynomial σ O →+* D) u (z : ι → D),
      ∑ i, conePoint q χ u (r' k i) * (u ^ n i * z i) = u ^ E * ∑ i, χ (r k i) * z i := fun k D _ χ u z => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hr', ← pow_sub_mul_pow u (hnE k i)]; ring
  have hπ : ∀ a, M.π (algebraMap A M.C a) = algebraMap A B[ℚ≥0] a := M.π.commutes
  let ρ k := ∑ i, algebraMap A M.C (r' k i) * c i
  have hρ : ∀ k, M.π (ρ k) = 0 := fun k => by
    simp only [ρ, map_sum, map_mul, hπ, (hc _).1]
    rw [hA, rel]
    simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
    rw [show ∑ i, ev (r k i) * s i = 0 from hr k, map_zero, mul_zero]
  choose g g' e y hg hnil hg' using fun k => exists_isNilpotent_mul (q := q) (algebraMap A M.C) (ρ k) E
    fun D _ ψ χ u h => by
      choose z hz using fun i => (u.isUnit.pow (n i)).dvd (a := ψ (c i))
      let _ := χ.toAlgebra
      refine ⟨∑ i, χ (r k i) * z i, IsIntegral.sum (R := MvPolynomial σ O) _ fun i _ =>
        isIntegral_algebraMap.mul ⟨f i, hf i, ?_⟩, by simp [← rel, ρ, ← h, hz]⟩
      have := congrArg ψ (hc i).2
      rwa [Polynomial.hom_eval₂, h, hz, ef', map_zero, ((u.isUnit.pow _).pow _).mul_right_eq_zero] at this
  refine ⟨∏ k, g k, Finset.prod_ne_zero_iff.2 fun k _ => hg k, fun γ m N ⟨b, hb⟩ => ?_⟩
  have key := M.smul_mem_span (fun a ha => (mul_eq_zero.1 ha).resolve_left fun h =>
      one_ne_zero (hO.regular 1 (by rw [MvPolynomial.C_eq_zero.1 h, zero_mul]))) hP c r'
    (G := ∏ k, (algebraMap A M.C (g' k) + ρ k * y k))
    (fun k => (nilradical _).mem_of_dvd (mul_dvd_mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _)
      (hnil k)) (γ := single 2⁻¹ γ) (m := m + 2 * ∑ k, e k) (by
      simp only [map_prod, map_add, map_mul, hρ, zero_mul, add_zero, hπ]
      rw [hA]
      simp only [hg']
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, pow_add, mul_comm, pow_mul]
      refine mul_dvd_mul ⟨single (m • 2⁻¹) b, ?_⟩ (pow_dvd_pow_of_dvd ⟨single 0 (γ ^ 2), by simp⟩ _)
      simp [hb, ev, -map_prod]) (ℓ * N)
  set T := Submodule.span (M := ι → B) B _
  suffices ∀ u : B[ℚ≥0], (fun i => (u * (single 2⁻¹ γ * M.π (c i))).coeff (2⁻¹ + n i)) ∈ T by
    simpa [(hc _).1, Pi.smul_def] using this 1
  refine Submodule.span_induction (p := fun (y : ι → B[ℚ≥0]) _ => ∀ u : B[ℚ≥0],
    (fun i => (u * y i).coeff (2⁻¹ + n i)) ∈ T) ?_ (fun _ => by simpa [Pi.zero_def] using T.zero_mem)
    (fun _ _ _ _ h h' u => by simpa [mul_add, Pi.add_def] using add_mem (h u) (h' u))
    (fun a _ _ h u => by simpa [mul_assoc] using h (u * a)) key
  rintro _ ⟨a, ha, rfl⟩ u
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul]; exact T.zero_mem
  | add u u' h h' => simp only [add_mul]; exact add_mem h h'
  | single μ b =>
    let δ : A →+* (MvPolynomial σ O)[ℚ≥0] := conePoint q (algebraMap _ _) (single 1 1)
    have hδ : algebraMap A B[ℚ≥0] = (mapRingHom ℚ≥0 ev).comp δ := hA.trans <|
      MvPolynomial.ringHom_ext (by simp [δ, A, conePoint]) fun o => by cases o <;> simp [δ, A, conePoint]
    have : (fun i => ev ((single μ 1 * δ (a i)).coeff (2⁻¹ + n i))) ∈ T := by
      refine Submodule.subset_span ⟨_, ⟨fun i => ?_, fun k => ?_⟩, rfl⟩
      · refine Nat.lt_one_add_iff.1 (Nat.cast_lt.1 ((totalDegree_coeff_conePoint (a i) μ _).trans_lt ?_))
        norm_num
      · have h := (map_dvd δ (ha k)).mul_left (single μ 1)
        rw [pow_mul, ← map_pow MvPolynomial.C, hϖ, map_natCast, map_pow, map_natCast,
          ← map_natCast (algebraMap (MvPolynomial σ O) _), ← map_pow, algebraMap_dvd_iff] at h
        convert h (2⁻¹ + E) using 1
        rw [map_sum, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_left_comm, show δ (r' k i) = single ((E - n i : ℕ) : ℚ≥0) (r k i) from
          (hr' _ _ _ _ _).trans (by simp), show (2⁻¹ + E : ℚ≥0) = (E - n i : ℕ) + (2⁻¹ + n i) by
            rw [add_left_comm, ← Nat.cast_add, Nat.sub_add_cancel (hnE k i)], coeff_single_mul_add]
    convert T.smul_mem b this using 1
    ext i
    rw [Pi.smul_apply, ← coeff_mapRingHom, ← coeff_smul_apply, map_mul, ← smul_mul_assoc, hδ]
    simp

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
