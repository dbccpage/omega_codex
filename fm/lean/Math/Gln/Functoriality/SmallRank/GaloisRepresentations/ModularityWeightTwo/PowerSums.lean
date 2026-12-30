import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage
noncomputable section
namespace TotallyRealModularity.ResidualImagePowerSums

def ps {R : Type} [CommRing R] (a q : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n + 2 => a * ps a q (n + 1) - q * ps a q n

theorem ps_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a q : R) :
    ∀ n, f (ps a q n) = ps (f a) (f q) n
  | 0 => by simp only [ps]; exact map_ofNat f 2
  | 1 => rfl
  | n + 2 => by simp only [ps, map_sub, map_mul, ps_map f a q (n + 1), ps_map f a q n]

theorem ps_eq {R : Type} [CommRing R] (x y : R) : ∀ n, ps (x + y) (x * y) n = x ^ n + y ^ n
  | 0 => by simp only [ps]; norm_num
  | 1 => by simp [ps]
  | n + 2 => by simp only [ps, ps_eq x y (n + 1), ps_eq x y n]; ring

theorem ps_root {R : Type} [CommRing R] {a q x : R} (h : x ^ 2 - a * x + q = 0) (n : ℕ) :
    ps a q n = x ^ n + (a - x) ^ n ∧ q = x * (a - x) := by
  have e : q = x * (a - x) := by linear_combination h
  refine ⟨?_, e⟩
  rw [← ps_eq, ← e, add_sub_cancel]

theorem ps_cont {X R : Type} [TopologicalSpace X] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {a q : X → R} (ha : Continuous a) (hq : Continuous q) : ∀ n, Continuous fun x => ps (a x) (q x) n
  | 0 => continuous_const
  | 1 => ha
  | n + 2 => (ha.mul (ps_cont ha hq (n + 1))).sub (hq.mul (ps_cont ha hq n))

theorem ps_int {R : Type} [CommRing R] {a q : R} (ha : IsIntegral ℤ a) (hq : IsIntegral ℤ q) :
    ∀ n, IsIntegral ℤ (ps a q n)
  | 0 => by simpa [ps] using isIntegral_algebraMap (R := ℤ) (A := R) (x := 2)
  | 1 => ha
  | n + 2 => (ha.mul (ps_int ha hq (n + 1))).sub (hq.mul (ps_int ha hq n))

theorem avoid0 {ι : Type} [Fintype ι] (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) (hi : ∀ i, IsIntegral ℤ (w i)) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → ∀ (j : ℚ_[l] →+* ℂ) (Y : ℤ_[l]) (i : ι), j Y = w i →
      PadicInt.toZMod Y ≠ 0 := by
  have hf : ∀ S, ∃ f : ℤ[X], f.coeff 0 ≠ 0 ∧ aeval (w S) f = 0 := fun S =>
    (hi S).isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (hw S))
  choose f f0 f1 using hf
  refine ⟨Finset.univ.sup fun S => (f S).coeff 0 |>.natAbs, fun l _ hl j Y S hY tY => ?_⟩
  let J : ℤ_[l] →+* ℂ := j.comp PadicInt.Coe.ringHom
  have Ji : Function.Injective J := fun a b e' =>
    Subtype.ext (j.injective (show j (a : ℚ_[l]) = j b from e'))
  have z : aeval Y (f S) = 0 := Ji (by
    rw [map_zero]
    refine (Polynomial.aeval_algHom_apply J.toIntAlgHom Y (f S)).symm.trans ?_
    show aeval (j Y) (f S) = 0
    rw [hY]; exact f1 S)
  have z2 := congrArg PadicInt.toZMod z
  have := Polynomial.aeval_algHom_apply (PadicInt.toZMod (p := l)).toIntAlgHom Y (f S)
  have z3 : aeval (0 : ZMod l) (f S) = 0 := by
    have t : (PadicInt.toZMod (p := l)).toIntAlgHom Y = 0 := tY
    rw [t] at this; rw [this]; simpa using z2
  rw [← Polynomial.coeff_zero_eq_aeval_zero'] at z3
  have z4 : ((f S).coeff 0 : ZMod l) = 0 := by simpa using z3
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 z4
  have le2 := Nat.le_of_dvd (Int.natAbs_pos.2 (f0 S)) (Int.natAbs_dvd_natAbs.2 d)
  have le3 : ((f S).coeff 0).natAbs ≤ Finset.univ.sup fun S => (f S).coeff 0 |>.natAbs :=
    Finset.le_sup (f := fun S => (f S).coeff 0 |>.natAbs) (Finset.mem_univ S)
  simp at le2
  omega

theorem ex_j (l : ℕ) [Fact l.Prime] : Nonempty (ℚ_[l] →+* ℂ) := by
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  exact ⟨ι.toRingHom.comp (algebraMap ℚ_[l] (Ql l))⟩

theorem pure {a y : ℂ} {q m : ℕ} (hy : (starRingEnd ℂ) y = y)
    (hp : ∀ α : ℂ, α ^ 2 - a * α + q = 0 → ‖α‖ = √q) (h : y ^ 2 - ps a q m * y + (q : ℂ) ^ m = 0) :
    ps a q m ^ 2 = 4 * (q : ℂ) ^ m := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * q) two_pos
  have h1 : ((a + d) / 2) ^ 2 - a * ((a + d) / 2) + q = 0 := by linear_combination hd / 4
  generalize (a + d) / 2 = α at h1
  obtain ⟨e1, e2⟩ := ps_root h1 m
  have key : ∀ β : ℂ, β ^ 2 - a * β + q = 0 → y = β ^ m → y ^ 2 = (q : ℂ) ^ m := fun β hβ e => by
    have n : ‖y‖ ^ 2 = (q : ℝ) ^ m := by
      rw [e, norm_pow, hp β hβ, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have := Complex.mul_conj' y
    rw [hy] at this
    rw [sq, this]; exact_mod_cast n
  have e3 : (q : ℂ) ^ m = α ^ m * (a - α) ^ m := by rw [← mul_pow, ← e2]
  have hy2 : y ^ 2 = (q : ℂ) ^ m := by
    have : (y - α ^ m) * (y - (a - α) ^ m) = 0 := by rw [e1, e3] at h; linear_combination h
    rcases mul_eq_zero.1 this with z | z
    · exact key α h1 (sub_eq_zero.1 z)
    · exact key (a - α) (by linear_combination h1) (sub_eq_zero.1 z)
  by_cases y0 : y = 0
  · have q0 : (q : ℂ) ^ m = 0 := by rw [← hy2, y0]; ring
    have q1 : (q : ℂ) = 0 := pow_eq_zero_iff (fun m0 => by simp [m0] at q0) |>.1 q0
    have m0 : m ≠ 0 := fun m0 => by simp [m0] at q0
    have q2 : (q : ℝ) = 0 := by exact_mod_cast q1
    have a1 := hp α h1
    have a2 := hp (a - α) (by linear_combination h1)
    rw [q2, Real.sqrt_zero, norm_eq_zero] at a1 a2
    rw [e1, a2, a1, q0]; simp [m0]
  · have : ps a q m = 2 * y := mul_right_cancel₀ y0 (by linear_combination -h - hy2)
    rw [this, ← hy2]; ring

theorem avoid (k M : Fld) (hk : TR k) (hM : FiniteDimensional ℚ M) (π : 𝓞 k) (n q m : ℕ) (a : M) (ha : IsIntegral ℤ a)
    (hp : ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ a * α + q = 0 → ‖α‖ = √q) (h : ps a q m ^ 2 ≠ 4 * (q : M) ^ m) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → ∀ (lam : M →+* ℚ_[l]) (T : Finset (k →+* ℚ_[l]))
      (u : (k →+* ℚ_[l]) → ℤ_[l]) (A : ℤ_[l]), (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) → (A : ℚ_[l]) = lam a →
      PadicInt.toZMod ((∏ τ ∈ T, u τ ^ n) ^ 2 - ps A q m * (∏ τ ∈ T, u τ ^ n) + (q : ℤ_[l]) ^ m) ≠ 0 := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk.1 }
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  have : NumberField.IsTotallyReal k := hk.2
  let y : Finset (k →+* ℂ) → ℂ := fun S => ∏ σ ∈ S, σ π ^ n
  let w : Finset (k →+* ℂ) × (M →+* ℂ) → ℂ := fun S => y S.1 ^ 2 - ps (S.2 a) q m * y S.1 + (q : ℂ) ^ m
  have hq : IsIntegral ℤ (q : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := q)
  have hw : ∀ S, w S ≠ 0 := fun S e => h (S.2.injective (by
    have : (starRingEnd ℂ) (y S.1) = y S.1 := by
      simp only [y, map_prod, map_pow]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have := NumberField.IsTotallyReal.complexEmbedding_isReal σ
      rw [NumberField.ComplexEmbedding.isReal_iff] at this
      exact congrArg (· ^ n) (RingHom.congr_fun this (π : k))
    rw [map_pow, ps_map, map_mul, map_pow, map_natCast, pure this (hp S.2) e]
    exact congrArg (· * _) (map_ofNat _ 4).symm))
  obtain ⟨b, hb⟩ := avoid0 w hw fun S => by
    have h1 : IsIntegral ℤ (y S.1) := IsIntegral.prod _ fun σ _ =>
      ((NumberField.RingOfIntegers.isIntegral_coe π).map σ.toIntAlgHom).pow n
    exact ((h1.pow 2).sub ((ps_int (ha.map S.2.toIntAlgHom) hq m).mul h1)).add (hq.pow m)
  · refine ⟨b, fun l _ hl lam T u A hu hA => ?_⟩
    obtain ⟨j⟩ := ex_j l
    refine hb l hl j _ (T.image fun τ => j.comp τ, j.comp lam) ?_
    let J : ℤ_[l] →+* ℂ := j.comp PadicInt.Coe.ringHom
    have jinj : Function.Injective fun τ : k →+* ℚ_[l] => j.comp τ := fun a b e' =>
      RingHom.ext fun x => j.injective (RingHom.congr_fun e' x)
    have hy : J (∏ τ ∈ T, u τ ^ n) = y (T.image fun τ => j.comp τ) := by
      simp only [y, map_prod, map_pow]
      rw [Finset.prod_image fun a _ b _ e' => jinj e']
      refine Finset.prod_congr rfl fun τ _ => ?_
      show j ((u τ : ℤ_[l]) : ℚ_[l]) ^ n = _
      rw [hu]; rfl
    have hA' : J A = j.comp lam a := congrArg j hA
    show J ((∏ τ ∈ T, u τ ^ n) ^ 2 - ps A q m * (∏ τ ∈ T, u τ ^ n) + (q : ℤ_[l]) ^ m) = _
    rw [map_add, map_sub, map_mul, map_pow, map_pow, hy, ps_map, hA', map_natCast]

theorem principal' (k : Fld) (hk : FiniteDimensional ℚ k) : ∃ h : ℕ, 0 < h ∧ ∀ I : Ideal (𝓞 k), I ≠ ⊥ →
    ∃ π : 𝓞 k, Ideal.span {π} = I ^ h := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk }
  refine ⟨Fintype.card (ClassGroup (𝓞 k)), Fintype.card_pos, fun I hI => ?_⟩
  let J : (Ideal (𝓞 k))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have e0 : ClassGroup.mk0 J ^ Fintype.card (ClassGroup (𝓞 k)) = 1 := pow_card_eq_one
  generalize Fintype.card (ClassGroup (𝓞 k)) = h at e0
  have e : ClassGroup.mk0 (J ^ h) = 1 := by rw [map_pow, e0]
  obtain ⟨π, hπ⟩ := ((ClassGroup.mk0_eq_one_iff (J ^ h).2).1 e).principal
  exact ⟨π, hπ.symm⟩

variable {l : ℕ} [Fact l.Prime]
structure ResidualRepBasisData (k : Fld) (B : Finset ℕ) (t : Ideal Zb → ℚ_[l]) (r : G → GL (Fin 2) (ZMod l)) : Prop where
  hom : IsHom (Gal k) r
  fz : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, r g = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, r g = 1
  fr : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (l : Zb) ∉ P → IsFrob k P φ →
    ∃ A : ℤ_[l], (A : ℚ_[l]) = t P ∧ (r φ).val.trace = PadicInt.toZMod A ∧ (r φ).val.det = normOfPlaceUnder k P
  det : ∀ g ∈ Gal k, (r g).val.det = (um l (ez l g) : ZMod l)
  tr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k,
    (r g).val.trace = (um l (ez l g) : ZMod l) + 1

theorem ez_eq_qP_of_isFrob {k : Fld} (_hk : FiniteDimensional ℚ k) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) : ((ez l φ : ℤ_[l]ˣ) : ℤ_[l]) = normOfPlaceUnder k P :=
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective ((LocalLiftingRing.B.eps_frob hP lP hφ).trans (by simp; rfl)))

variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
theorem trace_eq_det_add_one_of_mem_inertia (h : LatticeSystemMember k M a B lam ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) {g : G}
    (hg : g ∈ Ine P ⊓ Gal k) : (ρ g).val.trace = (ρ g).val.det + 1 := by
  obtain ⟨X, x1, x2⟩ := h.ord P hP hlP
  rw [← Matrix.trace_units_conj X, ← Matrix.det_units_conj X,
    show X.val * (ρ g).val * X⁻¹.val = (X * ρ g * X⁻¹).val from rfl, Matrix.trace_fin_two,
    Matrix.det_fin_two, x1 g ⟨Ine_le_Dec P hg.1, hg.2⟩, x2 g hg]
  ring

theorem rho_one (h : IsHom (Gal k) ρ) : ρ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem residualRepBasisData_of_member (hk : FiniteDimensional ℚ k) (h : LatticeSystemMember k M a B lam ρ) (Z : GL (Fin 2) (ZMod l)) :
    ResidualRepBasisData k B (fun P => lam (a P)) fun g => Z * md ρ g * Z⁻¹ := by
  have hm : IsHom (Gal k) (md ρ) := fun a ha b hb => by
    show Matrix.GeneralLinearGroup.map _ _ = _
    rw [h.hom a ha b hb]; exact map_mul _ _ _
  have one : ∀ g, ρ g = 1 → md ρ g = 1 := fun g h => by
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [h, map_one]
  have cj1 : ∀ x : GL (Fin 2) (ZMod l), x = 1 → Z * x * Z⁻¹ = 1 := by rintro _ rfl; simp
  have fz : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N →
      g ∈ {g : Gal k | ∀ i j, ‖((ρ g).val - 1) i j‖ < 1} := by
    have c : Continuous fun g : Gal k => (ρ g).val := h.cont.domRestrict
    refine ImaginaryQuadraticHeckeChar.small_N (IsOpen.mem_nhds ?_ fun i j => by simp [rho_one h.hom])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((c.sub continuous_const).matrix_elem i j).norm continuous_const
  obtain ⟨N, hN, fz⟩ := fz
  refine ⟨fun a ha b hb => ?_, ⟨N, hN, fun g hg => ?_⟩,
    fun P hP ho hlP g hg => cj1 _ (one _ ((h.frob P hP ho hlP).1 g hg)),
    fun P φ hP ho hlP hφ => ⟨_, (h.frob P hP ho hlP).2 φ hφ, ?_⟩, fun g hg => ?_, fun P hP hlP g hg => ?_⟩
  · show Z * md ρ (a * b) * Z⁻¹ = Z * md ρ a * Z⁻¹ * (Z * md ρ b * Z⁻¹)
    rw [hm a ha b hb]; group
  · refine cj1 _ (Units.ext (Matrix.ext fun i j => ?_))
    have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact PadicInt.mem_nonunits.2 (fz ⟨g, hg.1⟩ hg.2 i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [reductionMod_val, Matrix.map_apply, h0]
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  · simp only [trace_conj_zmod, det_conj_zmod, trace_md, det_md₂, h.det φ hφ.1, ez_eq_qP_of_isFrob hk hP hlP hφ]
    simp
  · show (Z * md ρ g * Z⁻¹).val.det = _
    rw [det_conj_zmod, det_md₂, h.det g hg]; rfl
  · show (Z * md ρ g * Z⁻¹).val.trace = _
    rw [trace_conj_zmod, trace_md, trace_eq_det_add_one_of_mem_inertia h hP hlP hg, map_add, h.det g hg.2, map_one]; rfl
end TotallyRealModularity.ResidualImagePowerSums
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage
noncomputable section
namespace TotallyRealModularity.ResidualImagePowerSums
variable {l : ℕ} [Fact l.Prime]

theorem noB {k : Fld} {B : Finset ℕ} {tt : Ideal Zb → ℚ_[l]} {r : G → GL (Fin 2) (ZMod l)}
    (pk : ResidualRepBasisData k B tt r) (hI : T.AbelianInertiaImages) (hR : T.CyclotomicPowerReciprocity) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    {P₀ : Ideal Zb} {h M c m : ℕ} {π : 𝓞 k} (hm : m = 2 * M * h)
    (hP₀ : P₀.IsMaximal) (hg : Off B P₀) (hl₀ : (l : Zb) ∉ P₀)
    (hspan : Ideal.span {π} = P₀.under (𝓞 k) ^ h)
    (hA : ∀ (T : Finset (k →+* ℚ_[l])) (u : (k →+* ℚ_[l]) → ℤ_[l]) (A : ℤ_[l]),
      (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) → (A : ℚ_[l]) = tt P₀ →
      PadicInt.toZMod ((∏ τ ∈ T, u τ ^ (2 * M)) ^ 2 - ps A (normOfPlaceUnder k P₀) m * (∏ τ ∈ T, u τ ^ (2 * M)) +
        (normOfPlaceUnder k P₀ : ℤ_[l]) ^ m) ≠ 0)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ M)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) :
    ¬ ∀ g ∈ Gal k, (r g).val 1 0 = 0 := by
  intro st
  let χ : G → (ZMod l)ˣ := fun g => if h : (r g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ Gal k, (χ g : ZMod l) = (r g).val 0 0 := fun g hg => by
    have h0 : (r g).val 0 0 ≠ 0 := fun e => (r g).det_ne_zero (by
      rw [Matrix.det_fin_two, e, st g hg]; simp)
    simp [χ, h0]
  have hh : IsHom (Gal k) χ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hχ _ (mul_mem hx hy), hχ _ hx, hχ _ hy, pk.hom x hx y hy]
    simp [Matrix.mul_apply, Fin.sum_univ_two, st y hy])
  have hF : IsOpenKernelHom (Gal k) χ := by
    obtain ⟨N, a, b⟩ := pk.fz
    exact ⟨hh, N, a, fun g hg => Units.ext (by
      rw [hχ g hg.1, b g hg]; simp)⟩
  let e : G → (ZMod l)ˣ := fun g => um l (ez l g)
  have he : IsHom (Gal k) e := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, ← pk.det _ (mul_mem hx hy), ← pk.det _ hx, ← pk.det _ hy, pk.hom x hx y hy]
    simp [Matrix.det_mul])
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have key : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, χ g = 1 ∨ χ g = e g := by
    intro P hP hl g hg
    have hk := hIk P hP hl hg
    have t := tri (st g hk)
    rw [pk.tr P hP hl g ⟨hg, hk⟩, pk.det g hk, ← hχ g hk] at t
    have : ((χ g : ZMod l) - 1) * ((χ g : ZMod l) - (e g : ZMod l)) = 0 := by
      show _ * (_ - (um l (ez l g) : ZMod l)) = 0
      linear_combination t
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (Units.ext (sub_eq_zero.1 h))
    · exact .inr (Units.ext (sub_eq_zero.1 h))
  have dich : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, χ g = e g) ∨ ∀ g ∈ Ine P, χ g = 1 := by
    intro P hP hl
    by_contra hn
    push_neg at hn
    obtain ⟨⟨g, hg, h1⟩, y, hy, h2⟩ := hn
    have hgk := hIk P hP hl hg
    have hyk := hIk P hP hl hy
    have a1 := (key P hP hl g hg).resolve_right h1
    have a2 := (key P hP hl y hy).resolve_left h2
    rcases key P hP hl _ (mul_mem hg hy) with a3 | a3
    · rw [hh _ hgk _ hyk, a1, one_mul] at a3; exact h2 a3
    · rw [hh _ hgk _ hyk, he _ hgk _ hyk, a1, a2, one_mul] at a3
      exact h1 (a1.trans (mul_eq_right.1 a3.symm).symm)
  let Mt : (k →+* ℚ_[l]) → Ideal Zb → Prop := fun τ P => P.IsMaximal ∧ (l : Zb) ∈ P ∧
    ∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1
  let n : (k →+* ℚ_[l]) → ℤ := fun τ => if ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g then 1 else 0
  have hin : ∀ (τ : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, χ g = um l (ez l g) ^ n τ := by
    intro τ P hP hl hx g hg
    by_cases hc : ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g
    · have : n τ = 1 := if_pos hc
      rw [this, zpow_one]
      obtain ⟨Q, ⟨hQ, hlQ, hxQ⟩, hall⟩ := hc
      have := hP.isPrime
      have := hQ.isPrime
      obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
      have hgk := hIk _ hP hl hg
      have := hall _ (mem_Ine_smul.1 hg)
      rwa [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    · have : n τ = 0 := if_neg hc
      rw [this, zpow_zero]
      exact (dich P hP hl).resolve_left (fun h => hc ⟨P, ⟨hP, hl, hx⟩, h⟩) g hg
  have hout : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ M = 1 := by
    intro P hP hl g hg
    by_cases ho : Off B P
    · have : χ g = 1 := Units.ext (by rw [hχ g hg.2, pk.unr P hP ho hl g hg]; simp)
      rw [this, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := hI.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := hF
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow _ hp' hb (hc p' hB hp') (hMB p' hB hp' P hP hm')
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P₀ hfd hP₀
  obtain ⟨u, hu, hrec⟩ := hR l k (ZMod l)ˣ (um l) χ n M h π P₀ φ hfd hsp hF hin hout hP₀ hl₀ hφ hspan
  have := fin_emb (l := l) k hfd
  have := Fintype.ofFinite (k →+* ℚ_[l])
  let T : Finset (k →+* ℚ_[l]) := Finset.univ.filter fun τ => n τ = 1
  have hprod : χ φ ^ (2 * M * h) = ∏ τ ∈ T, um l (u τ) ^ (2 * M) := by
    rw [hrec, finprod_eq_prod_of_fintype, Finset.prod_filter]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h1 : n τ = 1
    · rw [if_pos h1, h1, mul_one]; norm_cast
    · have h0 : n τ = 0 := by
        by_contra h2; simp only [n] at h1 h2; split_ifs at h1 h2 <;> simp_all
      rw [if_neg h1, h0]; simp
  obtain ⟨A, hA', f1, f2⟩ := pk.fr P₀ φ hP₀ hg hl₀ hφ
  have hx := tri (st φ hφ.1)
  rw [f1, f2, ← hχ φ hφ.1] at hx
  obtain ⟨e3, e4⟩ := ps_root hx m
  refine hA T (fun τ => (u τ : ℤ_[l])) A hu hA' ?_
  have e2 : PadicInt.toZMod (∏ τ ∈ T, (u τ : ℤ_[l]) ^ (2 * M)) = (χ φ : ZMod l) ^ m := by
    rw [hm, ← Units.val_pow_eq_pow_val, hprod, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp [um]
  rw [map_add, map_sub, map_mul, map_pow, map_pow, e2, ps_map, map_natCast, e3, e4, mul_pow]
  ring

theorem exK {k : Fld} {B : Finset ℕ} {tt : Ideal Zb → ℚ_[l]} {r : G → GL (Fin 2) (ZMod l)}
    (pk : ResidualRepBasisData k B tt r) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k) (h5 : 5 < l)
    (hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d)
    (hda : ∀ g ∈ Gal k, dg (r g).val ∨ ad (r g).val) (hne : ∃ g ∈ Gal k, ¬ dg (r g).val) :
    ∃ K : Fld, IsQuadraticExtensionFld k K ∧ k.relfinrank K = 2 ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) ∧
      ∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val := by
  have hm : ∀ x ∈ Gal k, ∀ y ∈ Gal k, (r (x * y)).val = (r x).val * (r y).val := fun x hx y hy => by
    rw [pk.hom x hx y hy]; rfl
  have one : dg (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) := by simp [dg]
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal k ∧ dg (r g).val}
      mul_mem' := fun {a b} x y => ⟨mul_mem x.1 y.1, by rw [hm a x.1 b y.1]; exact diagonal_mul_diagonal_isDiagonal x.2 y.2⟩
      one_mem' := ⟨one_mem _, by rw [r_one pk.hom]; exact one⟩
      inv_mem' := fun {a} x => ⟨inv_mem x.1, (hda _ (inv_mem x.1)).resolve_right fun y => by
        have := diagonal_mul_antidiagonal x.2 y
        rw [← hm a x.1 _ (inv_mem x.1), mul_inv_cancel, r_one pk.hom] at this
        exact not_both 1 one this⟩ }
  have hH : ∀ g, g ∈ H ↔ g ∈ Gal k ∧ dg (r g).val := fun g => Iff.rfl
  obtain ⟨N, hN, hr⟩ := pk.fz
  have : FiniteDimensional ℚ (N ⊔ k : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, hK, e⟩ := fld_of_sub (N := N ⊔ k) H this fun g hg => by
    have g1 : g ∈ Gal k := Gal_anti le_sup_right hg
    refine ⟨g1, ?_⟩
    rw [hr g ⟨g1, Gal_anti le_sup_left hg⟩]; exact one
  have hle : k ≤ K := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (e.le hg).1 x hx
  have hmem : ∀ g, g ∈ Gal K ↔ g ∈ Gal k ∧ dg (r g).val := fun g => by rw [e]; rfl
  have hKad : ∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val := fun g hg h =>
    (hda g hg).resolve_left fun d => h ((hmem g).2 ⟨hg, d⟩)
  refine ⟨K, ⟨hle, hK, fun g hg h hh a b => (hmem _).2 ⟨mul_mem hg hh, by
    rw [hm g hg h hh]; exact ad_mul (hKad g hg a) (hKad h hh b)⟩,
    hne.imp fun g x => ⟨x.1, fun y => x.2 ((hmem g).1 y).2⟩⟩, ?_, ?_, hKad⟩
  · obtain ⟨g0, h0, h1⟩ := hne
    have a0 := (hda g0 h0).resolve_left h1
    rw [(relfinrank_eq hle).1]
    refine Subgroup.index_eq_two_iff.2 ⟨⟨g0, h0⟩, fun b => ?_⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    rw [hmem, hmem]
    rcases hda b b.2 with d | d
    · refine .inr ⟨⟨b.2, d⟩, fun h => ?_⟩
      have := diagonal_mul_antidiagonal d a0
      rw [← hm _ b.2 _ h0] at this
      exact not_both _ h.2 this
    · refine .inl ⟨⟨mul_mem b.2 h0, ?_⟩, fun h => not_both _ h.2 d⟩
      rw [hm _ b.2 _ h0]; exact ad_mul d a0
  · intro P hP ho g hg
    by_cases hl : (l : Zb) ∈ P
    · by_contra hn
      have hI : Ine P ≤ Gal k := (Ine_le_Dec P).trans (hsp P hP hl)
      have a0 := hKad g hg.2 hn
      have two : (2 : ZMod l) ≠ 0 := fun z => by
        have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast z)
        have := Nat.le_of_dvd (by norm_num) this
        omega
      have three : (3 : ZMod l) ≠ 0 := fun z => by
        have := (ZMod.natCast_eq_zero_iff 3 l).1 (by exact_mod_cast z)
        have := Nat.le_of_dvd (by norm_num) this
        omega
      obtain ⟨y, hy, ey⟩ := hcy P hP hl (Units.mk0 2 two)
      have hyk := hI hy
      have ty := pk.tr P hP hl y ⟨hy, hyk⟩
      have dy := pk.det y hyk
      rw [ey] at ty dy
      have dy' : ¬ ad (r y).val := fun h => three (by
        rw [Matrix.trace_fin_two, h.1, h.2] at ty
        simp only [Units.val_mk0] at ty
        linear_combination -ty)
      have d0 := (hda y hyk).resolve_right dy'
      have tg := pk.tr P hP hl g hg
      rw [← pk.det g hg.2, Matrix.trace_fin_two, a0.1, a0.2] at tg
      have a1 := ad_mul' a0 d0
      have t2 := pk.tr P hP hl _ ⟨mul_mem hg.1 hy, mul_mem hg.2 hyk⟩
      rw [← pk.det _ (mul_mem hg.2 hyk), hm _ hg.2 _ hyk, Matrix.det_mul, ← hm _ hg.2 _ hyk,
        Matrix.trace_fin_two, hm _ hg.2 _ hyk, a1.1, a1.2, dy] at t2
      simp only [Units.val_mk0] at t2
      have : (1 : ZMod l) = 0 := by linear_combination t2 - 2 * tg
      exact one_ne_zero this
    · refine (hmem g).2 ⟨hg.2, ?_⟩
      rw [pk.unr P hP ho hl g hg]; exact one

theorem exists_bound_not_antidiagonal_off_subgroup (hI : T.AbelianInertiaImages) {k K M : Fld} {B : Finset ℕ} {a : Ideal Zb → M}
    (hfd : FiniteDimensional ℚ k) (hM : FiniteDimensional ℚ M) (ha : ∀ P, IsIntegral ℤ (a P)) (hK : FiniteDimensional ℚ K)
    (hD : ¬ ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → a P = 0) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) (ZMod l)), b < l →
      ResidualRepBasisData k B (fun P => lam (a P)) r → (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  simp only [not_forall] at hD
  obtain ⟨P, hP, ho, hnl, a0⟩ := hD
  obtain ⟨b, hb⟩ := nat_bound hP
  obtain ⟨b', hb'⟩ := avoid0 (fun σ : M →+* ℂ => σ (a P)) (fun σ => (map_ne_zero σ).2 a0)
    fun σ => (ha P).map σ.toIntAlgHom
  refine ⟨b + b', fun l _ lam r hl pk hu had => ?_⟩
  have hlP := hb l Fact.out (by omega)
  obtain ⟨g, hg, hgK⟩ := SetLike.not_le_iff_exists.1 hnl
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P hfd hP
  obtain ⟨-, h4⟩ := hI.2.2.2 k K P φ hfd hK hP hφ
  obtain ⟨m, i, h, hi, hh, rfl⟩ := h4 g hg
  have hφK : φ ∉ Gal K := fun hc =>
    hgK (mul_mem (mul_mem (pow_mem hc m) (hu P hP ho hi)) hh)
  have := had φ hφ.1 hφK
  obtain ⟨A, hA, t, -⟩ := pk.fr P φ hP ho hlP hφ
  rw [Matrix.trace_fin_two, this.1, this.2] at t
  obtain ⟨j⟩ := ex_j l
  exact hb' l (by omega) j A (j.comp lam) (congrArg j hA) (by simpa using t.symm)
end TotallyRealModularity.ResidualImagePowerSums
end
end
