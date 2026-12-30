module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.EtaleCharts
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Complements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Radical
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.ComplexPoints
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.FibresAlmostAllPrimes
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.WeakFrameOfCramer
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.PrincipalCover
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.FramedBase
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.CramerDifferential

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g M : ℕ}

open MvPolynomial

private theorem exists_common_factor (P : ThetaPresentation g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → BaseRing g) (F' : κ → BaseRing g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ modularRing g M ∧ IsFormOfDegree d (F i))
    (hF' : ∀ j, F' j ∈ modularRing g M ∧ IsFormOfDegree d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.Index ℤ, (∀ i, (W i).IsWeightedHomogeneous P.weight d) ∧
      (∀ i, aeval P.allGen (W i) = c * algebraMap (BaseRing g) (BaseField g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.Index ℤ, (∀ j, (D j).IsWeightedHomogeneous P.weight d') ∧
        ∀ j, aeval P.allGen (D j) = c * algebraMap (BaseRing g) (BaseField g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.exists_aeval_eq_of_isFormOfDegree (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.exists_aeval_eq_of_isFormOfDegree (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hdvd' : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd' j)]

private theorem exists_integral_combination_family (P : ThetaPresentation g M) (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ) (h₂ : chiCombinationForm M n₂ ≠ 0)
    (σ₀ : Characteristic g 2 → Characteristic g M) (hσ₀ : IsParityTransversal σ₀)
    (h₀ : (transversalElement M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.Index ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.weight (4 ^ g)) ∧
      (∀ k, ∃ n : (Characteristic g 2 → Characteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityTransversal σ) ∧
        aeval P.allGen (ch k) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n)) ∧
      (∀ k, aeval P.allGen (ch k) ≠ 0) ∧
      (∀ σ, IsParityTransversal σ → (transversalElement M σ).1 ≠ 0 → ∃ k,
        aeval P.allGen (ch k) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1) ∧
      ∃ k₁ k₂, aeval P.allGen (ch k₁) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 ∧
        aeval P.allGen (ch k₂) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) := by
  classical
  let nOf : Option {σ : Characteristic g 2 → Characteristic g M //
      IsParityTransversal σ ∧ (transversalElement M σ).1 ≠ 0} → (Characteristic g 2 → Characteristic g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have hnOf : ∀ o σ, nOf o σ ≠ 0 → IsParityTransversal σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [nOf, hs] at h
  have hte : ∀ σ', chiCombinationForm M (nOf (some σ')) = (transversalElement M σ'.1).1 := by
    intro σ'
    simp [nOf, chiCombinationForm]
  have hnz : ∀ o, chiCombinationForm M (nOf o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : Characteristic g 2 → Characteristic g M //
    IsParityTransversal σ ∧ (transversalElement M σ).1 ≠ 0})
  refine ⟨_, fun k => chPoly (nOf (e.symm k)), fun k => P.isWeightedHomogeneous_chPoly _,
    fun k => ⟨_, hnOf _, P.aeval_chPoly _⟩, fun k => ?_, fun σ hσ hσ0 => ⟨e (some ⟨σ, hσ, hσ0⟩), ?_⟩,
    e (some ⟨σ₀, hσ₀, h₀⟩), e none, ?_, ?_⟩
  · rw [P.aeval_chPoly]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (BaseRing g) (BaseField g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_chPoly, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_chPoly, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_chPoly]
    rfl

private theorem ringHom_C_eq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem C_mul_mem_of_dvd {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem mk_mem_radical_span {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem span_eq_top_of_mem_radical {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem exists_ne_zero_of_mem_radical {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_aeval_away_away {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := SmoothFamily.etale_aeval_away_of_mem_radical (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ringHom_C_eq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem nonempty_weakFrame_away (P : ThetaPresentation g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.Index ℤ)
    (hW : ∀ f, aeval P.allGen (W f) = c * algebraMap (BaseRing g) (BaseField g) (frameForm M f))
    {Ψ : Type} (U : Ψ → P.quot) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : BaseIndex g => algebraMap P.quot (Localization.Away (U l))
      (Ideal.Quotient.mk P.ideal (X (Sum.inl (fr l i)))) :
        MvPolynomial (BaseIndex g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {Gt : MvPolynomial P.Index ℤ} (hGt : Gt ∉ P.ideal)
    (ht : Ideal.Quotient.mk P.ideal Gt ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.ideal Gt))]
    (f : Frame g M) (hf : W f ∉ P.ideal) {Gu : MvPolynomial P.Index ℤ} (hGu : Gu ∉ P.ideal)
    (hfu : (aeval fun i : BaseIndex g => algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gu))
      (Ideal.Quotient.mk P.ideal (X (Sum.inl (f i)))) :
        MvPolynomial (BaseIndex g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.ideal Gu)).toRingHom.Etale) :
    Nonempty (Section.WeakFrame ℤ
      (fun s => algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
        (Ideal.Quotient.mk P.ideal (X (Sum.inl (f s)))))
      (algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (Ideal.Quotient.mk P.ideal (W f)))) := by
  classical
  have hfs : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) := inferInstance
  let ι : P.quot →+* BaseField g := Ideal.Quotient.lift P.ideal (aeval P.allGen).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.ideal G) = aeval P.allGen G := fun G => rfl
  have hιinj : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hne : ∀ G, G ∉ P.ideal → aeval P.allGen G ≠ 0 := fun G hG h => hG ((P.mem_ideal_iff G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.ideal Gt)) := (hne Gt hGt).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.ideal Gt) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g)
      (algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.ideal Gt)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [hιinj (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : BaseIndex g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (BaseField g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((jacobianDerivation a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
  have hd : ∀ a r, d a (algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) r) =
      jacobianDerivation a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have hdet : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
        (Ideal.Quotient.mk P.ideal (X (Sum.inl (f' j)))))).det =
      algebraMap (BaseRing g) (BaseField g) (frameForm M f') := by
    intro f'
    rw [show frameForm M f' = modularJacobian fun s => thetaNull M (f' s) from rfl, ← det_jacobianDerivation]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hspan : Submodule.span (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
        (algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
          (Ideal.Quotient.mk P.ideal (X (Sum.inl a))))) = ⊤ := by
    have h := SmoothFamily.span_kaehlerDifferential_eq_top_of_frames (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (Ideal.Quotient.mk P.ideal Gt) U ht
      (fun l i => Ideal.Quotient.mk P.ideal (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have hGu' : algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt))
      (Ideal.Quotient.mk P.ideal Gu) ≠ 0 := fun h => hne Gu hGu (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (BaseRing g) (BaseField g) (frameForm M f) ≠ 0 := fun h =>
    hne _ hf (by rw [hW, h, mul_zero])
  refine AbcNumberFields.Preliminaries₃.nonempty_weakFrame_of_cramer hinj _
    (fun f' => algebraMap P.quot (Localization.Away (Ideal.Quotient.mk P.ideal Gt)) (Ideal.Quotient.mk P.ideal (W f'))) d (c : BaseField g) (fun f' => ?_) hspan
    (fun ω hω => @SmoothFamily.kaehlerDifferential_eq_zero_of_jacobian ℤ _ (BaseField g) (BaseIndex g) _ _ _ _ _ _ _ _
      hfs _ _ hinj _ _ hGu' (etale_aeval_away_away _ _ _ hfu) d
      (by have h := hdet f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, hdet]

private theorem aeval_levelRoot_cyclotomic (hM : 0 < M) :
    Polynomial.aeval (levelRoot M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : levelRoot M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [levelRoot, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem ThetaPresentation.exists_thetaCone (hRP : Ring.RegularPairModP) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : ModularFinite g M) (htr : ModularTranscendence g M) (hrat : ModularRational g M)
    (hrad : TransversalRadical g M) (P : ThetaPresentation g M)
    (σ₀ : Characteristic g 2 → Characteristic g M) (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ)
    (hσ₀ : IsParityTransversal σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ)
    (h₀ : (transversalElement M σ₀).1 ≠ 0) (h₂ : chiCombinationForm M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
      (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : ThetaCone g M, T.Complements := by
  classical
  obtain ⟨c, hc, W, hWh, hW, D, hDh, hD⟩ := exists_common_factor P (fun f : Frame g M => frameForm M f)
    (fun E : Fin g → Characteristic g M => gradientForm M E) (frameDegree g) (g + 2)
    (fun f => ⟨frameForm_mem_modularRing M f, isFormOfDegree_frameForm M f⟩)
    (fun E => ⟨gradientForm_mem_modularRing M E, isFormOfDegree_gradientForm M E⟩)
  obtain ⟨r, ch, hchh, hch, hchne, hchm, k₁, k₂, hk₁, hk₂⟩ := exists_integral_combination_family P n₂ hn₂ h₂ σ₀ hσ₀ h₀
  obtain ⟨a, m, chart, eqn, Δ, ha, heqn, hΔh, hminor, hspan, comp_eq_chart, hradΔ, het⟩ :=
    P.exists_charts hfin htr hrad hc W hWh hW D hDh hD ch hchh hch
  obtain ⟨N₁, hN₁, hN₁rad⟩ := P.exists_mem_radical hrad hc W hW D hD ch hch
  have hne : ∀ G, G ∉ P.ideal ↔ aeval P.allGen G ≠ 0 := fun G => (P.mem_ideal_iff G).not
  have hinjF : Function.Injective (algebraMap (BaseRing g) (BaseField g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.ideal := (hne _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ hinjF).2 h₀)
  have hregrat : ∀ f : MvPolynomial P.Index ℤ, ch k₂ * f ∈ P.ideal ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.ideal ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.allGen a' = 0 := (P.mem_ideal_iff a').1 ha'
    let x₁ : P.ring := ⟨aeval P.allGen (ch k₁), P.aeval_mem_ring _⟩
    let x₂ : P.ring := ⟨aeval P.allGen (ch k₂), P.aeval_mem_ring _⟩
    let y : P.ring := ⟨aeval P.allGen f, P.aeval_mem_ring _⟩
    let z : P.ring := ⟨aeval P.allGen q, P.aeval_mem_ring _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.allGen (ch k₂) * aeval P.allGen f = aeval P.allGen q * aeval P.allGen (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.exists_int_mul_mem w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.mem_ideal_iff _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : BaseField g) * aeval P.allGen (ch k₁) = aeval P.allGen f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, hNf, exists_place_above₆⟩ := P.exists_fibre hRP hrat
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.ideal))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, hchh k₁, hchh k₂⟩
  obtain ⟨value, hvalue⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, Siegel τ →
      ∀ (G : MvPolynomial P.Index ℤ) (F : BaseRing g), aeval P.allGen G = algebraMap (BaseRing g) (BaseField g) F →
        ∀ x : baseOpen g, x.1 none = 1 → baseMatrix x.1 = τ →
          aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : Siegel τ then (P.exists_point h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.exists_point hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have hN₀pos : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) hNf
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have hN₁N : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have hNf0 : Nf ∣ N₀ := dvd_mul_left _ _
  have hradW : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.ideal (W f))).radical := fun N hN k =>
    mk_mem_radical_span _ _ (C_mul_mem_of_dvd (hN₁N N hN) (hN₁rad k).1)
  have hradD : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.ideal (D E))).radical := fun N hN k =>
    mk_mem_radical_span _ _ (C_mul_mem_of_dvd (hN₁N N hN) (hN₁rad k).2)
  have hradU : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → Characteristic g M) =>
        Ideal.Quotient.mk P.ideal (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.ideal (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have hCb : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [hCb, map_mul (Ideal.Quotient.mk P.ideal) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.ideal (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.ideal (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.ideal (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.ideal (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, hradW N hN k⟩, hradD N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨xy, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k))) :=
    fun N hN k => SmoothFamily.smooth_away_of_mem_radical _ _ (hradU N hN k) fun p =>
      SmoothFamily.smooth_of_etale_aeval _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.Index ℤ) ∈ P.ideal := by
    intro y
    obtain ⟨q, hq, hq0⟩ := P.integral y
    refine ⟨q, hq, (P.mem_ideal_iff _).2 ?_⟩
    have hφ : (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M) :=
      MvPolynomial.ringHom_ext (fun n => ringHom_C_eq _ _ n)
        (fun a => by simp [ThetaPresentation.allGen])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans hq0
  refine ⟨{
      cone :=
        { θ := Characteristic g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.ideal,
          graded := fun G hG n => P.weightedHomogeneousComponent_mem_ideal hG n, integral := hint,
          k₁ := frameDegree g, W := W, W_homogeneous := hWh,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((chart α).2.1 i) : P.Index))ᶜ,
          eqn := eqn, eqn_mem := heqn, Δ := Δ, Δ_homogeneous := hΔh, minor_dvd := hminor, span := hspan }
      eθ := Equiv.refl _, eΦ := Equiv.refl _, value := value, c := c, c_pos := hc, k₁_eq := rfl,
      realised := ?_, ρ := (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g).toRingHom,
      ker_ρ := rfl, ρ_θ := fun a => aeval_X _ _, ρ_W := hW, D := D, D_homogeneous := hDh, ρ_D := hD,
      root := X (Sum.inr P.root), root_homogeneous := ?_, ρ_root := (aeval_X _ _).trans P.gen_root,
      r := r, ch := ch, familyHomogeneous := hchh, existsIntegerCombination := ?_,
      familyNotMemRelations := fun k => (hne _).2 (hchne k),
      exists_ρ_eq := fun F hF => P.exists_aeval_eq hF, exists_mul_pow_mem := ?_,
      isFractionOfDegree := fun G d hG => P.isFractionOfDegree_aeval hG,
      N₀ := N₀, N₀_pos := hN₀pos, smooth := hsmooth,
      span_W := fun N hN k => span_eq_top_of_mem_radical _ (hradW N hN k),
      span_D := fun N hN k => span_eq_top_of_mem_radical _ (hradD N hN k), weakFrame := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, Φ_monic := Polynomial.cyclotomic.monic _ _,
      Φ_root := ?_, Φ_separable := fun p hp hpN => (exists_place_above₆ p hp fun h => hpN (h.trans hNf0)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, Δ_dvd := ?_, mem_radical := ?_ },
    ⟨rfl, fun σ hσ hσ0 => hchm σ hσ fun h => hσ0 (Subtype.ext h), hregrat⟩⟩
  · intro τ hτ
    obtain ⟨x₀, hx₀τ, hx₀1⟩ := exists_baseOpen hτ 1
    have hv : ∀ (G : MvPolynomial P.Index ℤ) (F : BaseRing g),
        aeval P.allGen G = algebraMap (BaseRing g) (BaseField g) F →
        aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = AbcNumberFields.Preliminaries₃.smoothRing.value x₀ F :=
      fun G F h => hvalue τ hτ G F h x₀ hx₀1 hx₀τ
    have hJ : ∀ f, AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (frameForm M f) = frameJacobian M τ f := fun f => by
      change (frameForm M f).1 x₀ = _
      rw [frameForm_apply, hx₀1, hx₀τ, one_pow, one_mul]
    have hT : ∀ σ, AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (transversalElement M σ).1 = transversalProduct M τ σ := by
      intro σ
      rw [transversalElement, SubmonoidClass.coe_finsetProd, map_prod, transversalProduct]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (thetaNull M (σ s)).1 x₀ = _
      rw [thetaNull_apply, hx₀1, hx₀τ, one_mul]
    have hWv : ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) =
        c * frameJacobian M τ f := fun f => by
      rw [hv (W f) ((c : BaseRing g) * frameForm M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, hJ]
    have hDv : ∀ E, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (D E) =
        c * AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (gradientForm M E) := fun E => by
      rw [hv (D E) ((c : BaseRing g) * gradientForm M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.ideal, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0 := fun G hG =>
      (hv G 0 (by rw [map_zero]; exact (P.mem_ideal_iff G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := hrad.2 τ hτ
    let φ : modularRing g M →+* ℂ :=
      (AbcNumberFields.Preliminaries₃.smoothRing.value x₀).toRingHom.comp (modularRing g M).val.toRingHom
    have hφσ : φ (transversalElement M σ) ≠ 0 := by
      change AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (transversalElement M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := exists_ne_zero_of_mem_radical φ _ (hrad.1 σ hσ).1 hφσ
    obtain ⟨E, hE⟩ := exists_ne_zero_of_mem_radical φ _ (hrad.1 σ hσ).2 hφσ
    change AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (frameForm M f) ≠ 0 at hf
    change AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (gradientForm M E) ≠ 0 at hE
    rw [hJ] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.ideal, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) = c * frameJacobian M τ f
    refine ⟨hI, ?_, ⟨f, by rw [hWv]; exact mul_ne_zero hc' hf⟩, hWv⟩
    obtain ⟨kσ, hkσ⟩ := hchm σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra hall
    push Not at hall
    let ψ : MvPolynomial P.Index ℤ →+* ℂ :=
      (aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) : MvPolynomial P.Index ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.ideal ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact hall α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (hradΔ kσ f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (C a * (ch kσ * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, hv _ _ hkσ, hT, hDv, hWv] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.wt_root]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.Index)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [chiCombinationForm, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.aeval_mem_modularField G
    obtain ⟨m', hm'⟩ := exists_mul_pow_chiCombinationForm_mem hfin htr hrad hn hx hxi
    obtain ⟨F, hF, hFe⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.allGen G * aeval P.allGen (ch k) ^ m' = _
    rw [e, ← hFe]
    rfl
  · intro N hN k f hf
    change W f ∉ P.ideal at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.ideal
    · have h0 : (0 : P.quot) ∈ Submonoid.powers (Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.ideal (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have hchk : aeval P.allGen (ch k) ≠ 0 := fun h =>
        ht ((P.mem_ideal_iff _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.ideal := by
        by_contra hall
        push Not at hall
        obtain ⟨n, hn⟩ := hradD N hN k
        have hspan0 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.ideal (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (hall E))
        rw [hspan0, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_ideal_iff, map_pow] at hn
        exact ht ((P.mem_ideal_iff _).2 (pow_eq_zero_iff'.1 hn).1)
      have hGu : C a * (ch k * D E * W f) ∉ P.ideal := by
        rw [hne, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hchk ((hne _).1 hE)) ((hne _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (BaseField g) := charZero_of_injective_algebraMap (algebraMap ℚ (BaseField g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact nonempty_weakFrame_away P W hW
        (fun p : Frame g M × (Fin g → Characteristic g M) => Ideal.Quotient.mk P.ideal (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (hradU N hN k) f hf hGu (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.Index ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.ideal
    rw [P.mem_ideal_iff, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.gen_root, Polynomial.aeval_algebraMap_apply, aeval_levelRoot_cyclotomic hM, map_zero]
  · intro p hp hpN kk _ _ ω hω
    obtain ⟨hprime, hnot, hregs⟩ := (exists_place_above₆ p hp fun h => hpN (h.trans hNf0)).2 kk ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, hregs⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(chart α).1, (chart α).2.1, (chart α).2.2, (comp_eq_chart α).1, (comp_eq_chart α).2.1,
      (dvd_mul_left _ _).trans (comp_eq_chart α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (hradΔ k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem ThetaPresentation.nonempty_thetaCone (hRP : Ring.RegularPairModP) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : ModularFinite g M) (htr : ModularTranscendence g M) (hrat : ModularRational g M)
    (hrad : TransversalRadical g M) (P : ThetaPresentation g M)
    (σ₀ : Characteristic g 2 → Characteristic g M) (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ)
    (hσ₀ : IsParityTransversal σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ)
    (h₀ : (transversalElement M σ₀).1 ≠ 0) (h₂ : chiCombinationForm M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
      (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (ThetaCone g M) :=
  let ⟨T, _⟩ := P.exists_thetaCone hRP hM h4 hfin htr hrat hrad σ₀ n₂ hσ₀ hn₂ h₀ h₂ hreg
  ⟨T⟩

end AbcNumberFields.ThetaHeights
