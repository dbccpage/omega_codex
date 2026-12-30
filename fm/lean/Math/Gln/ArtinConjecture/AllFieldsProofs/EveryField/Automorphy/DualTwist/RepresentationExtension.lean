import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.CompactOpen
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.DualTwistP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Matrix
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈ val val_eq)

section
variable {p N m d : ℕ} [Fact p.Prime] {E : CharactersWithLocalConditions.Fld} [NumberField E] (T : Set (Pl E)) (τ : Fin m → (Af E →+* ℂ))
  (k : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin N × Fin N) ℂ)

def componentMatricesHom : GA E N →* (Fin m → GL (Fin N) ℂ) :=
  MonoidHom.pi fun i => (GeneralLinearGroup.map (τ i)).comp (part T)

def PolynomialMatrixEval {R : Type} [CommRing R] [Algebra ℂ R] (A : Fin m → Matrix (Fin N) (Fin N) R) : Matrix (Fin d) (Fin d) R :=
  .of fun a c => MvPolynomial.aeval (fun z => A z.1 z.2.1 z.2.2) (P a c)

theorem map_polynomialMatrixEval {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (A : Fin m → Matrix (Fin N) (Fin N) R) : (PolynomialMatrixEval P A).map f = PolynomialMatrixEval P fun i => (A i).map f := by
  ext a c
  simp [PolynomialMatrixEval, MvPolynomial.comp_aeval_apply]

def mats (g : GA E N) : Fin m → Matrix (Fin N) (Fin N) ℂ := fun i => ((componentMatricesHom T τ g) i).val

def DetProduct₄ (g : GA E N) : ℂ := ∏ i, (mats T τ g i).det

theorem mats_mul (g h : GA E N) : mats T τ (g * h) = fun i => mats T τ g i * mats T τ h i := by
  funext i; simp [mats]

theorem componentDetProduct_mul (g h : GA E N) : DetProduct₄ T τ (g * h) = DetProduct₄ T τ g * DetProduct₄ T τ h := by
  simp [DetProduct₄, mats_mul, Finset.prod_mul_distrib]

theorem Dt_ne_zero (g : GA E N) : DetProduct₄ T τ g ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => (isUnits_det_units (componentMatricesHom T τ g i)).ne_zero

theorem mats_eq (g : GA E N) : mats T τ g = fun i => (part T g).val.map (τ i) := rfl

theorem mats_part (g : GA E N) : mats T τ (part T g) = mats T τ g := by
  simp only [mats_eq, part_part, Set.inter_self]

variable {T}

theorem natCast_unit {v : Pl E} {x : Af E} (hx : val v x ≤ 1) {c : Af E} (hc : val v c < 1) : val v (1 + c * x) = 1 :=
  (val v).map_one_add_of_lt (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hc hx)

omit [Fact p.Prime] in
theorem exists_small_unit (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (q : ℕ)
    (z : Matrix (Fin N) (Fin N) (Af E)) (hz : ∀ i j, z i j ∈ integralFiniteAdeles₈ E) (hzT : idem T • z = z) :
    ∃ u : GA E N, u ∈ cong q E N ∧ u.val = 1 + ((q * p : ℕ) : Af E) • z ∧ part T u = u := by
  let z' : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ E) := .of fun i j => ⟨z i j, hz i j⟩
  let a' : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ E) := 1 + ((q * p : ℕ) : integralFiniteAdeles₈ E) • z'
  have ha : a'.map (integralFiniteAdeles₈ E).subtype = 1 + ((q * p : ℕ) : Af E) • z := by
    ext i j
    simp [a', z', Matrix.one_apply, apply_ite]
  obtain ⟨y, hy⟩ : ((q * p : ℕ) : integralFiniteAdeles₈ E) ∣ a'.det - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det]
    have hc : Ideal.Quotient.mk (Ideal.span {((q * p : ℕ) : integralFiniteAdeles₈ E)}) ((q * p : ℕ) : integralFiniteAdeles₈ E) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have : (Ideal.Quotient.mk (Ideal.span {((q * p : ℕ) : integralFiniteAdeles₈ E)})).mapMatrix a' = 1 := by
      simp only [a', map_add, map_one, add_eq_left]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hc, zero_mul,
        Matrix.zero_apply]
    rw [this, Matrix.det_one, map_one]
  have hv : ∀ v, val v (a'.det : Af E) = 1 := fun v => by
    by_cases h : v ∈ T
    · rw [show a'.det = 1 + ((q * p : ℕ) : integralFiniteAdeles₈ E) * y from by rw [← hy]; ring]
      push_cast
      refine natCast_unit (y.2 v) ?_
      rw [map_mul, ArtinSoluble.Z.K.Ad.val_nat, ArtinSoluble.Z.K.Ad.val_nat]
      exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_nat_le v q) zero_le (mem_wild.1 ((hT v).1 h))
    · have h1 : (ev v).mapMatrix (a'.map (integralFiniteAdeles₈ E).subtype) = 1 := by
        rw [ha, map_add, map_one, add_eq_left, ← hzT, RingHom.mapMatrix_apply]
        ext i j
        simp [ev_idem, h]
      have h2 : ev v (a'.det : Af E) = 1 := by
        show ev v ((integralFiniteAdeles₈ E).subtype a'.det) = 1
        rw [RingHom.map_det, RingHom.map_det]
        exact (congrArg det h1).trans det_one
      simp [val_eq, h2]
  have hd : IsUnit a'.det := by
    let e : Af E := ⟨fun v => (ev v (a'.det : Af E))⁻¹, .of_forall fun v => by
      show Valued.v (ev v (a'.det : Af E))⁻¹ ≤ 1
      rw [map_inv₀, show Valued.v (ev v (a'.det : Af E)) = 1 from hv v, inv_one]⟩
    have he : ∀ v, val v e ≤ 1 := fun v => by
      show Valued.v (ev v (a'.det : Af E))⁻¹ ≤ 1
      rw [map_inv₀, show Valued.v (ev v (a'.det : Af E)) = 1 from hv v, inv_one]
    refine IsUnit.of_mul_eq_one (⟨e, he⟩ : integralFiniteAdeles₈ E) (Subtype.ext (ev_ext fun v => ?_))
    show ev v ((a'.det : Af E) * e) = ev v 1
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ fun h => by
      have := hv v
      rw [val_eq, h, map_zero] at this
      exact zero_ne_one this
  let u' : GL (Fin N) (integralFiniteAdeles₈ E) := GeneralLinearGroup.mk'' a' hd
  let u : GA E N := GeneralLinearGroup.map (integralFiniteAdeles₈ E).subtype u'
  have hu : u.val = 1 + ((q * p : ℕ) : Af E) • z := ha
  refine ⟨u, mem_cong.2 ⟨fun i j => (u'⁻¹.val i j).2, fun i j v => ?_⟩, hu, Units.ext ?_⟩
  · rw [hu, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.val_nat]
    refine le_trans (mul_le_of_le_one_right' (hz i j v)) ?_
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_nat_le v p)
  · rw [val_part', hu, add_sub_cancel_left, smul_comm, hzT]

variable (J : Subgroup (GA E N))

theorem exists_line (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal))
    (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : ∃ q : ℕ, q ≠ 0 ∧ ∀ x : GA E N, ∀ᶠ l : ℕ in Filter.atTop, ∃ u : GA E N,
      part T u ∈ J ∧ part T u = u ∧ u.val = 1 + ((q * p ^ (l + 1) : ℕ) : Af E) • (idem T • (x.val - 1)) := by
  obtain ⟨q, hq, le⟩ := hasBasis_cong.mem_iff.1 (hJ.isOpen.mem_nhds (show (1 : GA E N) ∈ part T ⁻¹' (J : Set (GA E N)) by simp))
  refine ⟨q, hq, fun x => ?_⟩
  obtain ⟨e, he, hev⟩ := ArtinAllFieldsLemmas.TriangularLevelData.exists_small (E := E) (p := p)
  have key : ∀ i j, ∀ᶠ l : ℕ in Filter.atTop, (p : Af E) ^ l * (idem T * (x.val - 1) i j) ∈ integralFiniteAdeles₈ E := fun i j => by
    have := (he.mul_const (idem T * (x.val - 1) i j)).eventually_mem
      (by rw [zero_mul]; exact (show IsOpen (integralFiniteAdeles₈ E : Set (Af E)) from ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂).mem_nhds (integralFiniteAdeles₈ E).zero_mem)
    refine this.mono fun l h => ?_
    suffices e2 : (p : Af E) ^ l * (idem T * (x.val - 1) i j) = e ^ l * (idem T * (x.val - 1) i j) from e2 ▸ h
    refine ev_ext (k := E) fun v => ?_
    simp only [map_mul, map_pow, map_natCast, ev_idem]
    split_ifs with hv
    · rw [show ev v e = (p : v.adicCompletion E) from hev v ((hT v).1 hv)]
    · simp
  refine (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (key i)).mono fun l hl => ?_
  obtain ⟨u, hu, hval, hpart⟩ := exists_small_unit hT q ((p : Af E) ^ l • (idem T • (x.val - 1)))
    (fun i j => by simpa using hl i j) (by rw [smul_comm (idem T), smul_smul (idem T) (idem T), idem_sq])
  refine ⟨u, le hu, hpart, ?_⟩
  rw [hval, smul_smul]
  push_cast
  congr 2
  ring

def ExtendedRepMatrix (g : GA E N) : Matrix (Fin d) (Fin d) ℂ := (DetProduct₄ T τ g ^ k)⁻¹ • PolynomialMatrixEval P (mats T τ g)

variable {J}

theorem polynomialMatrixEval_mats_mul (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J)
    (hP : ∀ g ∈ J, ∀ h ∈ J, PolynomialMatrixEval P (mats T τ (g * h)) = PolynomialMatrixEval P (mats T τ g) * PolynomialMatrixEval P (mats T τ h)) (x y : GA E N) :
    PolynomialMatrixEval P (mats T τ (x * y)) = PolynomialMatrixEval P (mats T τ x) * PolynomialMatrixEval P (mats T τ y) := by
  open Polynomial in
  obtain ⟨q, hq, line⟩ := exists_line J hT hJ
  let L (g : GA E N) (i : Fin m) : Matrix (Fin N) (Fin N) ℂ[X] := 1 + (X : ℂ[X]) • ((mats T τ g i - 1).map C)
  let F : Matrix (Fin d) (Fin d) ℂ[X] := PolynomialMatrixEval P (fun i => L x i * L y i) - PolynomialMatrixEval P (L x) * PolynomialMatrixEval P (L y)
  have hL (g : GA E N) (i : Fin m) (t : ℂ) : (L g i).map (aeval t) = 1 + t • (mats T τ g i - 1) := by
    ext a b
    obtain rfl | h := eq_or_ne a b
    · simp [L]
    · simp [L, h, mul_comm t]
  have hF (t : ℂ) : F.map (aeval t) = PolynomialMatrixEval P (fun i => (1 + t • (mats T τ x i - 1)) * (1 + t • (mats T τ y i - 1))) -
      PolynomialMatrixEval P (fun i => 1 + t • (mats T τ x i - 1)) * PolynomialMatrixEval P (fun i => 1 + t • (mats T τ y i - 1)) := by
    simp only [F, Matrix.map_sub _ (map_sub _), Matrix.map_mul, map_polynomialMatrixEval, hL]
  have hu {g u : GA E N} {c : ℕ} (hu : part T u = u) (e : u.val = 1 + (c : Af E) • (idem T • (g.val - 1))) :
      mats T τ u = fun i => 1 + (c : ℂ) • (mats T τ g i - 1) := by
    funext i
    simp only [mats_eq]
    rw [hu, e, val_part']
    ext a b
    obtain rfl | h := eq_or_ne a b <;> simp [*]
  have zero : F = 0 := Matrix.ext fun a b => by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_ (Set.infinite_of_injective_forall_mem
      (f := fun l : ℕ => ((q * p ^ ((l + (Filter.eventually_atTop.1 ((line x).and (line y))).choose) + 1) : ℕ) : ℂ)) ?_ fun l => Set.mem_range_self l))
    · rintro _ ⟨l, rfl⟩
      obtain ⟨⟨u, hu1, hu2, hu3⟩, w, hw1, hw2, hw3⟩ :=
        (Filter.eventually_atTop.1 ((line x).and (line y))).choose_spec _ (Nat.le_add_left _ l)
      rw [hu2] at hu1; rw [hw2] at hw1
      have h0 := hP u hu1 w hw1
      rw [mats_mul, hu hu2 hu3, hu hw2 hw3] at h0
      show Polynomial.eval _ (F a b) = 0
      rw [← Polynomial.coe_aeval_eq_eval, ← Matrix.map_apply (f := Polynomial.aeval _) (M := F), hF, sub_eq_zero.2 h0,
        Matrix.zero_apply]
    · intro l l' e
      have hp := (Fact.out : p.Prime)
      have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) (Nat.cast_injective e)
      have := Nat.pow_right_injective hp.two_le this
      omega
  have := hF 1
  simp only [zero, Matrix.map_zero _ (map_zero _), one_smul, add_sub_cancel] at this
  rw [mats_mul]
  exact sub_eq_zero.1 this.symm

end

variable {p N : ℕ} [Fact p.Prime] {E : CharactersWithLocalConditions.Fld} [NumberField E] {T : Set (Pl E)} {J : Subgroup (GA E N)} {W : Rep.{0} ℂ J}

theorem exists_ext {ιc : PadicAlgCl p ≃+* ℂ} (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal))
    (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (hW : CohomologyComparison.AlgAtF E ιc J W) :
    ∃ (d m k : ℕ) (τ : Fin m → (Af E →+* ℂ)) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin N × Fin N) ℂ)
      (b : Module.Basis (Fin d) ℂ W) (Φ : GA E N →* Matrix (Fin d) (Fin d) ℂ),
      (∀ g, Φ g = ExtendedRepMatrix (T := T) τ k P g) ∧ (∀ g, Φ (part T g) = Φ g) ∧
      ∀ j : J, Φ j = LinearMap.toMatrix b b (W.ρ j) := by
  obtain ⟨-, m, d, k, σ, b, P, -, h⟩ := hW
  let τ (i : Fin m) : Af E →+* ℂ := ιc.toRingHom.comp (σ i)
  have hm (j : J) : mats T τ j = fun i => (j : GA E N).val.map (τ i) := by rw [mats_eq, hJ.at_ j j.2]
  have hj (j : J) : PolynomialMatrixEval P (mats T τ j) = DetProduct₄ T τ (j : GA E N) ^ k • LinearMap.toMatrix b b (W.ρ j) := by
    ext a c
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, LinearMap.toMatrix_apply, DetProduct₄, hm]
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (h j a c).symm
  have hmul := polynomialMatrixEval_mats_mul τ P hT hJ fun g hg g' hg' => by
    have e := hj (⟨g, hg⟩ * ⟨g', hg'⟩)
    rw [Subgroup.coe_mul] at e
    rw [e, hj ⟨g, hg⟩, hj ⟨g', hg'⟩, map_mul, componentDetProduct_mul, LinearMap.toMatrix_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_pow]
  let Φ : GA E N →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := ExtendedRepMatrix (T := T) τ k P
      map_one' := by
        have e := hj 1
        rw [Subgroup.coe_one] at e
        rw [ExtendedRepMatrix, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Dt_ne_zero T τ 1)), one_smul, map_one]
        exact LinearMap.toMatrix_one b
      map_mul' := fun g g' => by
        simp only [ExtendedRepMatrix, hmul, componentDetProduct_mul, mul_pow, mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm] }
  refine ⟨d, m, k, τ, P, b, Φ, fun g => rfl, fun g => ?_, fun j => ?_⟩
  · show ExtendedRepMatrix (T := T) τ k P _ = ExtendedRepMatrix (T := T) τ k P _
    rw [ExtendedRepMatrix, ExtendedRepMatrix, DetProduct₄, DetProduct₄, mats_part]
  · show ExtendedRepMatrix (T := T) τ k P (j : GA E N) = _
    refine (congrArg (fun A => (DetProduct₄ T τ (j : GA E N) ^ k)⁻¹ • A) (hj j)).trans ?_
    exact inv_smul_smul₀ (pow_ne_zero _ (Dt_ne_zero T τ (j : GA E N))) _

end ArtinAllFieldsProofs.EfAuto.DualTwistP4
