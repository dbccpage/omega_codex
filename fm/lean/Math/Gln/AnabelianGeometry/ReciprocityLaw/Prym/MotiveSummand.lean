import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveWeil
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionTraces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open NumberField Filter Subgroup Module Matrix

section matrices
variable {k : Type} {m n : ℕ}

theorem det_dvd_of_retract [CommRing k] {A : Matrix (Fin n) (Fin m) k} {B : Matrix (Fin m) (Fin n) k}
    (hBA : B * A = 1) {M : Matrix (Fin n) (Fin n) k} {M' : Matrix (Fin m) (Fin m) k}
    (h : M * A = A * M') : M'.det ∣ M.det := by
  have hA : (M + A * B - M * A * B) * A = A := by
    simp [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hBA]
  have : M = (M + A * B - M * A * B) * (1 + A * ((M' - 1) * B)) := by
    rw [mul_add, ← Matrix.mul_assoc _ A, hA, h]
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [this, det_mul, det_one_add_mul_comm, Matrix.mul_assoc (M' - 1), hBA]
  simp

theorem charpoly_dvd_of_retract [CommRing k] {A : Matrix (Fin n) (Fin m) k}
    {B : Matrix (Fin m) (Fin n) k} (hBA : B * A = 1) {M : Matrix (Fin n) (Fin n) k}
    {M' : Matrix (Fin m) (Fin m) k} (h : M * A = A * M') : M'.charpoly ∣ M.charpoly := by
  refine det_dvd_of_retract (A := A.map Polynomial.C) (B := B.map Polynomial.C)
    (by simp [← Matrix.map_mul, hBA]) ?_
  simp only [charmatrix, Matrix.sub_mul, Matrix.mul_sub, RingHom.mapMatrix_apply, ← Matrix.map_mul, h]
  exact congrArg (· - _) (Matrix.ext fun i j => by simp)

theorem exists_retract [Field k] {M : Matrix (Fin n) (Fin n) k} (hM : M * M = M) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) k) (B : Matrix (Fin m) (Fin n) k), B * A = 1 ∧ A * B = M := by
  let e := (finBasis k M.toLin'.range).equivFun
  have h : ∀ x : M.toLin'.range, M.toLin'.rangeRestrict x = x := by
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (by simp [hM])
  refine ⟨_, (M.toLin'.range.subtype ∘ₗ e.symm.toLinearMap).toMatrix',
    (e.toLinearMap ∘ₗ M.toLin'.rangeRestrict).toMatrix', ?_, ?_⟩ <;>
    refine toLin'.injective (LinearMap.ext fun x => ?_) <;> simp [h]

theorem exists_isWeilPolynomial [Field k] [CharZero k] {q : ℕ} {P : Polynomial ℤ}
    (hP : IsWeilPolynomial q P) {M : Matrix (Fin n) (Fin n) k}
    (dvd : M.charpoly ∣ P.map (Int.castRingHom k)) (h : ∀ j ≠ 0, ∃ t : ℚ, (M ^ j).trace = t) :
    ∃ Q, IsWeilPolynomial q Q ∧ M.charpoly = Q.map (Int.castRingHom k) := by
  let ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℚ, Q.map (Rat.castHom k) = M.charpoly := by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_)
    obtain ⟨t, ht⟩ := Galois.InductionTraces.coeff_charpoly_mem (E := (Rat.castHom _).fieldRange)
      (A := M.map ι) (fun j => by
        obtain rfl | hj := eq_or_ne j 0
        · exact ⟨n, by simp⟩
        obtain ⟨t, ht⟩ := h j hj
        exact ⟨t, by rw [← Matrix.map_pow, ← AddMonoidHom.map_trace, ht, map_ratCast]; rfl⟩) i
    exact ⟨t, ι.injective (by simpa [charpoly_map] using ht)⟩
  have monic : Q.Monic := Polynomial.monic_map_iff.1 (hQ ▸ M.charpoly_monic)
  have cast (P : Polynomial ℤ) :
      P.map (Int.castRingHom k) = (P.map (algebraMap ℤ ℚ)).map (Rat.castHom k) := by ext; simp
  rw [← hQ, cast, Polynomial.map_dvd_map'] at dvd
  obtain ⟨R, hR⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP.1 dvd
  rw [monic.leadingCoeff, map_one, mul_one] at hR
  subst hR
  replace monic := Polynomial.monic_of_injective (RingHom.injective_int _) monic
  rw [Polynomial.map_dvd_map _ (RingHom.injective_int _) monic] at dvd
  exact ⟨R, ⟨monic, fun z hz => hP.2 z (Multiset.mem_of_le
    (Polynomial.roots.le_of_dvd (hP.1.map _).ne_zero (Polynomial.map_dvd _ dvd)) hz)⟩, by rw [cast, hQ]⟩

end matrices

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime]

theorem exists_summand (ρ : GaloisGroup K →ₜ* GL (Fin n) ℚ_[p]) {M : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hM : M * M = M) (h : ∀ σ, M * (ρ σ).val = (ρ σ).val * M) :
    ∃ (m : ℕ) (ρ' : GaloisGroup K →ₜ* GL (Fin m) ℚ_[p]),
      (∀ σ, (ρ' σ).val.trace = ((ρ σ).val * M).trace) ∧
      (∀ σ, (ρ' σ).val.charpoly ∣ (ρ σ).val.charpoly) ∧ ∀ σ, M * (ρ σ).val = M → ρ' σ = 1 := by
  obtain ⟨m, A, B, hBA, rfl⟩ := exists_retract hM
  have hA (σ) : A * (B * ((ρ σ).val * A)) = (ρ σ).val * A := by
    simpa only [Matrix.mul_assoc, hBA, Matrix.mul_one] using congrArg (· * A) (h σ)
  let f : GaloisGroup K →* Matrix (Fin m) (Fin m) ℚ_[p] :=
    ⟨⟨fun σ => B * ((ρ σ).val * A), by simpa⟩, fun σ τ => by simp [Matrix.mul_assoc, hA]⟩
  have hf : Continuous f := continuous_const.matrix_mul
    ((Units.continuous_val.comp ρ.continuous).matrix_mul continuous_const)
  refine ⟨m, ⟨f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩⟩,
    fun σ => (trace_mul_comm B _).trans (by rw [Matrix.mul_assoc]),
    fun σ => charpoly_dvd_of_retract hBA (hA σ).symm, fun σ hσ => Units.ext ?_⟩
  change B * ((ρ σ).val * A) = 1
  simpa only [← Matrix.mul_assoc, hBA, Matrix.one_mul] using congrArg (B * · * A) hσ

variable [NumberField K] {X : Extension K}

theorem frobeniusPolynomial_of_charpoly {ρ : GaloisGroup K →ₜ* GL (Fin n) ℚ_[p]} {v : Place K}
    (hv : UnramifiedAt ρ v) {σ : GaloisGroup K} (hσ : IsFrobenius v σ) {P : Polynomial ℤ}
    (h : (ρ σ).val.charpoly = P.map (Int.castRingHom _)) : FrobeniusPolynomial ρ v P := by
  intro τ hτ
  obtain ⟨c, hc⟩ := Galois.InductionPlaces.exists_isInertia hσ hτ
  have := hv _ hc
  simp only [map_mul, map_inv, mul_inv_eq_one] at this
  rw [← this, ← h, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

structure IsRationalSummand (N : Subgroup X.E) (ε : End ℂ_[p] (cohomology ℂ_[p] N)) : Prop where
  rational : ∃ (s : Finset ℕ) (c : ℕ → ℚ) (d : ℕ → X.E), (∀ k, d k ∈ normalizer N ∧ d k ∈ X.Δ) ∧
    ε = ∑ k ∈ s, (c k : ℂ_[p]) • action ℂ_[p] N (d k)
  idempotent : ε * ε = ε
  ramified : ∃ U : OpenSubgroup X.E, ∀ᶠ v : Place K in cofinite, ∀ e ∈ U, IsInertia v (X.proj e) →
    e ∈ normalizer N → action ℂ_[p] N e * ε = ε

theorem IsRationalSummand.exists_representation (density : Step.Density)
    (good : Reduction.LocalGoodReduction) (hX : X.IsHyperbolic) (hc : X.cuspGroups = ∅)
    (places : X.HasGoodPlaces) {Y : X.Level} {ε : End ℂ_[p] (cohomology ℂ_[p] Y.geom)}
    (h : IsRationalSummand Y.geom ε) (commute : ∀ e ∈ Y.R, Commute ε (action ℂ_[p] Y.geom e)) :
    ∃ (m : ℕ) (ρ : GaloisGroup Y.L →ₜ* GL (Fin m) ℚ_[p]), (∀ᶠ w in cofinite, UnramifiedAt ρ w) ∧
      NaturalDensityOne {w | ∃ P, IsWeilPolynomial w.asIdeal.absNorm P ∧ FrobeniusPolynomial ρ w P} ∧
      ∀ r : Y.R, (ε * action ℂ_[p] Y.geom r).trace _ _ =
        algebraMap ℚ_[p] ℂ_[p] (ρ (Y.proj r)⁻¹).val.trace := by
  obtain ⟨⟨s, c, d, hd, hε⟩, idempotent, U, hU⟩ := h
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  obtain ⟨Φ, injective, mul, trace, level, range⟩ := exists_transpose hX hc V
  obtain ⟨M, hM⟩ : ∃ M, Φ M = ε := by
    choose D hD using fun k => range _ (hd k).1
    exact ⟨∑ k ∈ s, (c k : ℚ_[p]) • D k, by simp only [map_sum, Φ.map_smulₛₗ, map_ratCast, hD, hε]⟩
  obtain ⟨m, ρ, hρ, dvd, trivial⟩ := exists_summand V.ρ (M := M) (injective (by rwa [mul, hM])) <|
    inv_surjective.forall.2 <| Y.surjective.forall.2 fun r => injective <| by
      rw [mul, mul, hM, level, commute r r.2]
  have traces (r : Y.R) : (ε * action ℂ_[p] Y.geom r).trace _ _ =
      algebraMap ℚ_[p] ℂ_[p] (ρ (Y.proj r)⁻¹).val.trace := by rw [hρ, ← trace, mul, hM, level]
  have ramified : ∀ᶠ w in cofinite, UnramifiedAt ρ w := by
    filter_upwards [eventually_exists_lift Y U hU] with w hw σ hσ
    obtain ⟨r, rfl, hr⟩ := hw σ hσ
    rw [← inv_eq_one, ← map_inv ρ]
    exact trivial _ (injective (by rw [mul, hM, level, hr (mem_normalizer_geom r.2)]))
  refine ⟨m, ρ, ramified,
    density.natural K Y.L _ _ (naturalDensityOne_goodBelow density hX places Y) ?_, traces⟩
  filter_upwards [ramified, eventually_natCast_notMem Y.L p] with w unramified hp ⟨v, hv, hw⟩
  obtain ⟨P, hP, polynomial⟩ := mem_goodPlaces good hX hv hw
  obtain ⟨r, hr⟩ := Y.surjective.exists.1 (Galois.exists_isFrobenius w)
  refine (exists_isWeilPolynomial hP ((polynomial p V hp).2 _ hr ▸ dvd _) fun j hj => ?_).imp
    fun Q => .imp_right (frobeniusPolynomial_of_charpoly unramified hr)
  obtain ⟨f, hf, -, power⟩ := exists_isPowerAt hw hr
  have normal := pow_mem (mem_normalizer_geom r.2) j
  choose _ t ht using fun k => exists_rat_trace good hX hc hv (mul_mem normal (inv_mem (hd k).1))
    (mul_ne_zero hf hj) (by simpa [MonoidHom.mem_ker.1 (hd k).2, pow_mul] using power.pow j)
  have := traces (r ^ j)⁻¹
  rw [map_inv Y.proj, inv_inv, map_pow, map_pow, Units.val_pow_eq_pow_val] at this
  refine ⟨∑ k ∈ s, c k * t k, (algebraMap ℚ_[p] ℂ_[p]).injective ?_⟩
  rw [← this, map_ratCast, hε, Finset.sum_mul, map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Rat.cast_mul, ← (ht k p (mt (natCast_mem_iff hw p).2 hp)).2, _root_.mul_inv_rev, inv_inv,
    action_mul (hd k).1 (inv_mem normal), smul_mul_assoc, map_smul]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
