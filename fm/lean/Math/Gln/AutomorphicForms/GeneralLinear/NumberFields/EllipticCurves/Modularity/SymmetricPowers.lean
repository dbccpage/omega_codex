import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Steps
open NumberField Filter RamanujanSelberg Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open GaussianFoundations.EllipticCurves (IsGood Holds)
open GaussianFoundations.SlidingFunctions.Elliptic (sym symHom)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace SymPowers

theorem dense {Q : Pl K → Prop} (hQ : ∀ᶠ v in cofinite, Q v) : Dense {σ | ∃ v, Q v ∧ v.asIdeal.absNorm.Prime ∧ IsArithmeticFrobenius v σ} := by
  obtain ⟨C⟩ := Chart.nonempty K
  have h := GaussianFoundations.SlidingFunctions.Elliptic.dense_frobenius ((FiniteCoverTheory.Join.under C.e).symm.injective.tendsto_cofinite.eventually hQ)
  refine (h.preimage C.g.toHomeomorph.isOpenMap).mono ?_
  rintro σ ⟨𝔭, a, b, c⟩
  obtain ⟨v, rfl⟩ := (FiniteCoverTheory.Join.under C.e).surjective 𝔭
  rw [Equiv.symm_apply_apply] at a
  rw [FiniteCoverTheory.Join.normOf_under] at b
  exact ⟨v, a, b, (MotiveRepresentation.frob_iff C.ok v σ).2 c⟩

theorem large (N : ℕ) : ∀ᶠ v : Pl K in cofinite, N < v.asIdeal.absNorm :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).preimage (f := fun v : Pl K => v.asIdeal)
    (fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)).subset fun _ h => Nat.le_of_not_lt h

theorem not_dvd {p : ℕ} {a : ℤ} (hp : 4 < p) (h : a ^ 2 ≤ 4 * p) (ha : a ≠ 0) : ¬ (p : ℤ) ∣ a := fun d => by
  have h1 := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 d)
  have h2 : (4 : ℤ) < p := by exact_mod_cast hp
  nlinarith [sq_abs a]

variable {E : WeierstrassCurve K} {r : LAdicRep K ℓ 2}
theorem frob (h : HasTraces E r) {v : Pl K} (g : IsGood E v) (a : (ℓ : 𝓞 K) ∉ v.asIdeal) {σ} (f : IsArithmeticFrobenius v σ) :
    (r σ).val.trace = av E v ∧ (r σ).val.det = v.asIdeal.absNorm := by
  have e := Traces.charpoly_eq (h v g a) f
  rw [charpoly_fin_two] at e
  have e1 := congrArg (coeff · 1) e
  have e0 := congrArg (coeff · 0) e
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_one, coeff_X_zero, coeff_C_zero, coeff_C_of_ne_zero one_ne_zero] at e0 e1
  exact ⟨by linear_combination -e1, by linear_combination e0⟩

def pow (r : LAdicRep K ℓ 2) (n : ℕ) : LAdicRep K ℓ (n + 1) where
  toMonoidHom := (Units.map (symHom n)).comp r.toMonoidHom
  continuous_toFun := (Continuous.units_map _ GaussianFoundations.SlidingFunctions.Elliptic.continuous_sym).comp r.continuous

theorem pow_val (n : ℕ) (σ) : (pow r n σ).val = sym n (r σ).val := rfl

theorem at_frob (H : Holds E) (h : HasTraces E r) (j : PadicAlgCl ℓ ≃+* ℂ) (n : ℕ) {v : Pl K} (g : IsGood E v) (a : (ℓ : 𝓞 K) ∉ v.asIdeal) {σ} (f : IsArithmeticFrobenius v σ) :
    (pow r n σ).val.charpoly = (pol (weighted n (symSys E n) v)).map (j.symm : ℂ →+* PadicAlgCl ℓ) ∧
      ∃ b : ℤ, (pow r n σ).val.trace = b ∧ |(b : ℝ)| ≤ (n + 1 : ℕ) * q v ^ n := by
  obtain ⟨t, d⟩ := frob h g a f
  obtain ⟨e, b, e1, e2⟩ := GaussianFoundations.SlidingFunctions.Elliptic.sym_eq (A := (r σ).val.map (j : PadicAlgCl ℓ →+* ℂ)) (H.hasse g).2
    (by rw [← AddMonoidHom.map_trace, t]; simp) (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, d]; simp) n
  rw [← GaussianFoundations.SlidingFunctions.Elliptic.sym_map, ← pow_val] at e e1
  refine ⟨?_, b, ?_, ?_⟩
  · have w : weighted n (symSys E n) v = ((pow r n σ).val.map (j : PadicAlgCl ℓ →+* ℂ)).charpoly.roots := by
      rw [e]
      simp [weighted, symSys, GaussianFoundations.SlidingFunctions.Elliptic.symAngles, q]
    rw [w, pol, prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _) (IsAlgClosed.card_roots_eq_natDegree), charpoly_map, Polynomial.map_map]
    simp
  · apply j.injective
    rw [← AddMonoidHom.map_trace] at e1
    simpa using e1
  · have q1 : (1 : ℝ) ≤ v.asIdeal.absNorm := by exact_mod_cast Nat.pos_of_ne_zero (Tate.norm_ne v)
    rw [e2, abs_mul, mul_comm, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) n)]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ n) (by positivity) (by positivity)
    · simpa using Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ 1 fun i _ => Real.abs_cos_le_one _
    · exact Real.sqrt_le_iff.2 ⟨by unfold q; linarith, by unfold q; nlinarith⟩

theorem agrees (H : Holds E) (h : HasTraces E r) (j : PadicAlgCl ℓ ≃+* ℂ) (n : ℕ) : Matches j (pow r n) (weighted n (symSys E n)) := by
  filter_upwards [H.good, Tate.away K ℓ] with v g a 𝔓 p l σ
  refine ⟨fun c => ?_, fun c => (at_frob H h j n g a ⟨𝔓, p, l, c⟩).1⟩
  show Units.map (symHom n) (r σ) = 1
  rw [(h v g a 𝔓 p l σ).1 c, map_one]

theorem det_eq (H : Holds E) (h : HasTraces E r) (σ) : (r σ).val.det = cycloChar ℓ σ := by
  have c : Continuous fun σ : GaloisGroup K => cycloChar ℓ σ := (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp
    ((continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[ℓ]))).comp (cyclotomicCharacter.continuous ℓ K (AlgebraicClosure K)))
  refine congrFun (Continuous.ext_on (s_dense K _ (H.good.and (Tate.away K ℓ))) (Units.continuous_val.comp r.continuous).matrix_det c ?_) σ
  rintro σ ⟨v, ⟨g, a⟩, f⟩
  refine (frob h g a f).2.trans ?_
  obtain ⟨𝔓, p, l, x⟩ := f
  exact (Tate.chi_eq K ℓ (PadicAlgCl ℓ) 𝔓 _ σ p (Tate.notMem a l) x).symm

theorem ordinary (H : Holds E) (h : HasTraces E r) : ∃ᶠ v : Pl K in cofinite, v.asIdeal.absNorm.Prime ∧ ¬ (v.asIdeal.absNorm : ℤ) ∣ av E v := fun no => by
  obtain ⟨σ, t, v, ⟨⟨g, a⟩, l, n⟩, p, f⟩ := (dense ((H.good.and (Tate.away K ℓ)).and ((large 4).and no))).inter_open_nonempty
    {σ | (r σ).val.trace ≠ 0} (isOpen_ne_fun (Traces.continuous_trace r) continuous_const) ⟨1, by simp⟩
  refine n ⟨p, not_dvd l (H.hasse g).1 fun z => t ?_⟩
  rw [(frob h g a f).1, z, Int.cast_zero]
end SymPowers

open SymPowers in
theorem s_powers (G : Given K ℓ) (E : WeierstrassCurve K) : St_powers ℓ E := fun hE r h => by
  have H : Holds E := GaussianFoundations.Fourth.elliptic_curves K E
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  refine ⟨pow r, hE, h, fun _ _ => rfl, ?_, det_eq H h, fun n => ?_, fun n j => ⟨.of_forall fun v z hz => ?_, agrees H h j n⟩, ordinary H h⟩
  · ext σ a b
    rw [pow_val]
    fin_cases a <;> fin_cases b <;> simp [sym, coeff_X, coeff_C]
  · obtain ⟨u, i⟩ := G.integers _ (n + 1) n (pow r n) ((agrees H h j n).mono fun _ c => ⟨_, c⟩) <| by
      filter_upwards [H.good, Tate.away K ℓ] with v g a σ f using (at_frob H h j n g a f).2
    exact ⟨u, 0, i⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [← Complex.norm_exp_ofReal_mul_I ((n - 2 * i) * GaussianFoundations.EllipticCurves.angle E v)]
    simp
end GeneralLinearForms.Reciprocity.Curve
