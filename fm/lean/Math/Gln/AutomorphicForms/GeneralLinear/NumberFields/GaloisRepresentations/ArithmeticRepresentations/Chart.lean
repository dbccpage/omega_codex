import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open NumberField Filter RamanujanSelberg Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open FiniteCoverTheory.Join (under)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace Charts
variable (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ}

theorem val (r : LAdicRep K ℓ d) (σ) : C.ch j r (C.g σ) = j (r σ).val.trace ∧ eigen (C.ch j r) (C.g σ).1 = eig j r σ := by
  refine ⟨?_, ?_⟩
  · rw [Chart.ch, char_coe, Back.carry_apply]; simp [trace]
  · rw [Chart.ch, eigen_char, Back.carry_apply, charpoly_map]; rfl

theorem prime_primeOf {k : Type} [Field k] [NumberField k] (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : (primeOf 𝔭).Prime :=
  Nat.minFac_prime (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).ne'

theorem tendsto : Tendsto (fun v => primeOf (under C.e v)) cofinite atTop := tendsto_primeOf.comp (under C.e).injective.tendsto_cofinite

theorem cyc (σ) : cyclo (emb j) (C.g σ) = j (cycloChar ℓ σ) := by
  have o : IsOpen (C.H : Set GalQ) := IntermediateField.fixingSubgroup_isOpen C.k
  have e := ((tendsto C).eventually ((inertia_le_of_isOpen o).and (eventually_ne_atTop ℓ))).and (Tate.away K ℓ)
  have c : Continuous fun σ => (Tate.chi K ℓ ℚ_[ℓ] σ).val :=
    (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[ℓ]))).comp (cyclotomicCharacter.continuous ℓ K (AlgebraicClosure K))
  have := Continuous.ext_on (s_dense K _ e) (continuous_cycloHom.comp (continuous_subtype_val.comp C.g.continuous)) c <| by
    rintro σ ⟨v, ⟨⟨i, n⟩, a⟩, f⟩
    have h := cyclo_frobAt (ι := emb j) ((MotiveRepresentation.frob_iff C.ok v σ).1 f) (i (prime_primeOf _)) n
    obtain ⟨𝔓, p, l, x⟩ := f
    refine (emb j).injective (h.trans ?_)
    beta_reduce
    rw [Tate.chi_eq K ℓ _ 𝔓 _ σ p (Tate.notMem a l) x, map_natCast, FiniteCoverTheory.Join.normOf_under]
  exact congrArg (emb j) (congrFun this σ)

theorem twist (m : ℤ) (r t : LAdicRep K ℓ d) (h : IsTateTwist m r t) :
    t = Tate.tw ℓ m r ∧ C.ch j t = ⇑(cycloPow (emb j) m) * C.ch j r ∧ ∀ w a, PureOf j r w a → PureOf j t (w + 2 * m) a := by
  have e : t = Tate.tw ℓ m r := DFunLike.ext _ _ fun σ => Units.ext ((h σ).trans (Tate.tw_val (ℓ := ℓ) m r σ).symm)
  refine ⟨e, funext fun σ => ?_, fun w a p => ⟨p.1, ?_⟩⟩
  · by_cases s : σ ∈ C.k.fixingSubgroup
    · lift σ to C.k.fixingSubgroup using s
      obtain ⟨σ, rfl⟩ := C.g.surjective σ
      rw [Pi.mul_apply, (val C j t σ).1, (val C j r σ).1, cycloPow_apply, cyc, h, trace_smul, smul_eq_mul, map_mul, map_zpow₀]
    · rw [Pi.mul_apply, Chart.ch, Chart.ch, (isChar_char _).eq_zero s, (isChar_char _).eq_zero s, mul_zero]
  · filter_upwards [p.2, Tate.away K ℓ] with v p a'
    have := Tate.hasPol m r j v _ a' p
    rw [← e, weighted, Multiset.map_map] at this
    have pos : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Tate.norm_ne v))
    have s : (√(q v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 pos).ne'
    have s2 : (√(q v) : ℂ) ^ (2 : ℤ) = q v := by rw [zpow_ofNat]; exact_mod_cast Real.sq_sqrt pos.le
    convert this using 3
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [zpow_add₀ s, _root_.zpow_mul, s2, Function.comp_apply]; ring

theorem at_iff (r : LAdicRep K ℓ d) (v) : (∃ P, HasPolynomial r v P) ↔ ∀ σ, InInertiaAt (under C.e v) (C.g σ) → r σ = 1 := by
  let ρ := r.toMonoidHom.comp C.g.toMulEquiv.symm.toMonoidHom
  have h σ : ρ (C.g σ) = r σ := congrArg r (C.g.symm_apply_apply σ)
  have e : ⇑r = ρ ∘ C.g := funext fun σ => (h σ).symm
  refine ⟨fun ⟨P, p⟩ σ i => ?_, fun u => ⟨_, e ▸ C.ok.hasPolynomial ρ (C.g.surjective.forall.2 fun σ i => (h σ).trans (u σ i)) (Ideals.isFrobAt_frobAt _)⟩⟩
  rw [e] at p
  exact (h σ).symm.trans (((C.ok.hasPolynomial_iff ρ).1 p).1 _ i)

theorem unr (r : LAdicRep K ℓ d) : Unramified r ↔ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, InInertia p (C.g σ).1 → r σ = 1 := by
  simp only [Unramified, at_iff C]
  refine ⟨fun h => ?_, fun h => ((tendsto C).eventually h).mono fun v h σ i => h (prime_primeOf _) σ (Ideals.inInertiaAt_inInertia i)⟩
  obtain ⟨B, b⟩ := ((eventually_cofinite.1 h).image fun v => primeOf (under C.e v)).bddAbove
  filter_upwards [eventually_gt_atTop B] with p l pr σ i
  obtain ⟨𝔭, e, i⟩ := Ideals.exists_inInertiaAt pr i
  obtain ⟨v, rfl⟩ := (under C.e).surjective 𝔭
  exact by_contra fun n => (b ⟨v, fun u => n (u σ i), e⟩).not_gt l

theorem eig_eq {r : LAdicRep K ℓ d} {v s σ} (h : HasPolynomial r v ((pol s).map (j.symm : ℂ →+* PadicAlgCl ℓ))) (f : IsArithmeticFrobenius v σ) : eig j r σ = s := by
  rw [eig, Traces.charpoly_eq h f, Polynomial.map_map, Traces.roots_pol]; simp

theorem mat (r : LAdicRep K ℓ d) (β : Sys K) : Matches j r β ↔ Unramified r ∧ ∀ᶠ v in cofinite, ∃ σ, IsArithmeticFrobenius v σ ∧ eig j r σ = β v := by
  refine ⟨fun h => ⟨h.mono fun v h => ⟨_, h⟩, h.mono fun v h => (Traces.frob v).imp fun σ f => ⟨f, eig_eq j h f⟩⟩, fun ⟨u, h⟩ => ?_⟩
  filter_upwards [u, h] with v ⟨P, p⟩ ⟨σ, f, e⟩
  rwa [← e, eig, ← MotiveRepresentation.charpoly_eq, Traces.charpoly_eq p f]

theorem exists_pureOf_iff (r : LAdicRep K ℓ d) (w : ℤ) : (∃ a, PureOf j r w a) ↔ Unramified r ∧ ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → ∀ z ∈ eig j r σ, ‖z‖ = √(q v) ^ w := by
  have pos (v : Pl K) : 0 < √(q v) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Tate.norm_ne v)))
  have n (v : Pl K) : ‖(√(q v) : ℂ) ^ w‖ = √(q v) ^ w := by rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (pos v).le]
  refine ⟨fun ⟨a, b, m⟩ => ⟨m.mono fun v h => ⟨_, h⟩, ?_⟩, fun ⟨u, h⟩ => ?_⟩
  · filter_upwards [b, m] with v b m σ f z hz
    rw [eig_eq j m f] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, b y hy, mul_one, n]
  · choose σ f using Traces.frob (K := K)
    refine ⟨fun v => (eig j r (σ v)).map (· / (√(q v) : ℂ) ^ w), h.mono fun v h z hz => ?_, (mat j r _).2 ⟨u, .of_forall fun v => ⟨_, f v, ?_⟩⟩⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_div, h _ (f v) y hy, n, div_self (zpow_pos (pos v) w).ne']
    · rw [weighted, Multiset.map_map]
      refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun z _ => ?_)
      exact (mul_div_cancel₀ z (zpow_ne_zero w (Complex.ofReal_ne_zero.2 (pos v).ne'))).symm

end Charts

theorem s_chart (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_chart C j :=
  ⟨fun _ => Charts.val C j, Charts.cyc C j, fun _ => Charts.twist C j, fun _ => Charts.unr C, fun _ => Charts.mat j, fun _ => Charts.exists_pureOf_iff j⟩

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
