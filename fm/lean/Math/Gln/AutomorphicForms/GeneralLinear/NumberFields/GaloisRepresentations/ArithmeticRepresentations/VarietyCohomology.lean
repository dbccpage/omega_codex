import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Algebraicity

open NumberField Filter RamanujanSelberg Matrix Polynomial
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial polynomial IsCompatible)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

namespace VarietyCohomology

theorem one_lt (v : Pl K) : (1 : ℝ) < Ideal.absNorm v.asIdeal := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem sqrt_ne (v : Pl K) : (√(v.asIdeal.absNorm : ℝ) : ℂ) ≠ 0 := by simpa using mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot

theorem weighted_eq (α : Pl K → ℕ → Multiset ℂ) (i : ℕ) : weighted (-i) (degreeSys α i) = shift (-i) (α · i) := by
  funext v
  have s : (q v : ℂ) = (√(v.asIdeal.absNorm : ℝ) : ℂ) * √(v.asIdeal.absNorm : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), q]
  simp only [weighted, degreeSys, shift, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [s, q, Function.comp, Complex.ofReal_pow, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  ring

theorem polynomial_deg (α : Pl K → ℕ → Multiset ℂ) (i : ℕ) (v : Pl K) : polynomial (degreeSys α i) i v = pol (α v i) := by
  rw [polynomial, degreeSys, Multiset.map_map, pol]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp [mul_div_cancel₀, sqrt_ne v, -map_mul])

theorem norm_deg {α : Pl K → ℕ → Multiset ℂ} {i : ℕ} {v : Pl K} (h : ∀ a ∈ α v i, ‖a‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ i) : ∀ z ∈ degreeSys α i v, ‖z‖ = 1 := by
  intro z m
  obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 m
  have := one_lt v
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_div, div_pow, h x mx, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _), div_self (by positivity), one_pow]

section
variable {A : Multiset ℂ} {P : ℤ[X]}

theorem map_pol {k : Type} [Field k] (h : P.map (Int.castRingHom ℂ) = pol A) (φ : ℂ →+* k) : (pol A).map φ = P.map (Int.castRingHom k) := by
  rw [← h, Polynomial.map_map, RingHom.ext_int (φ.comp _) (Int.castRingHom k)]

theorem map_inv {Q : ℝ} {i : ℕ} (h : P.map (Int.castRingHom ℂ) = pol A) (w : ∀ z ∈ A, ‖z‖ ^ 2 = Q ^ i) : A.map (·⁻¹) = A.map ((Q : ℂ) ^ (-i : ℤ) * ·) := by
  have c : A.map conj = A := by
    rw [← Traces.roots_pol, map_pol h, ← map_pol h (RingHom.id ℂ), Traces.roots_pol]; simp
  conv_rhs => rw [← c, Multiset.map_map]
  refine Multiset.map_congr rfl fun z m => ?_
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, w z m]
  simp [mul_comm]

theorem map_scale {k : Type} [Field k] (h : P.map (Int.castRingHom ℂ) = pol A) (φ : ℂ →+* k) (N : ℕ) (m : ℤ) :
    (pol (A.map (((N : ℝ) : ℂ) ^ m * ·))).map φ = (P.map (Int.castRingHom k)).scaleRoots ((N : k) ^ m) := by
  rw [← Tate.pol_scale, map_scaleRoots _ _ _ (by simp [(Tate.pol_monic A).leadingCoeff]), map_pol h]
  simp

theorem sum_int (h : P.map (Int.castRingHom ℂ) = pol A) : A.sum = (-P.nextCoeff : ℤ) := by
  have := congrArg nextCoeff h
  rw [nextCoeff_map (RingHom.injective_int _), pol, multiset_prod_X_sub_C_nextCoeff] at this
  rw [Int.cast_neg, ← eq_intCast (Int.castRingHom ℂ), this, neg_neg]

theorem norm_sum {Q : ℝ} {i : ℕ} (hQ : 1 < Q) (w : ∀ z ∈ A, ‖z‖ ^ 2 = Q ^ i) : ‖A.sum‖ ≤ A.card * Q ^ i := by
  refine (norm_multiset_sum_le A).trans ((Multiset.sum_le_card_nsmul _ (Q ^ i) fun x m => ?_).trans_eq (by simp))
  obtain ⟨z, mz, rfl⟩ := Multiset.mem_map.1 m
  have := one_le_pow₀ (n := i) hQ.le
  nlinarith [w z mz, norm_nonneg z, sq_nonneg (‖z‖ - 1)]
end

section
variable {n : ℕ} (j : PadicAlgCl ℓ ≃+* ℂ) (r : LAdicRep K ℓ n)

theorem eig_eq (σ) : eig j r σ = ((r σ).val.map (j : PadicAlgCl ℓ →+* ℂ)).charpoly.roots := by rw [eig, charpoly_map]

theorem eig_inv (L : St_lin) (σ) : eig j r σ⁻¹ = (eig j r σ).map (·⁻¹) := by
  rw [eig_eq, eig_eq]
  refine L.inv _ _ _ ?_
  rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
  simp

theorem trace_pow (σ) (m : ℕ) : j (r (σ ^ m)).val.trace = ((eig j r σ).map (· ^ m)).sum := by
  rw [eig_eq, ← GaussianFoundations.Motives.Induction.trace_pow, map_pow, Units.val_pow_eq_pow_val, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  simp [Matrix.trace]

theorem det_eq (L : St_lin) (σ) (x) : j (1 - x • (r σ).val).det = eulerFactorPolynomial (eig j r σ) (j x) := by
  rw [eig_eq, ← L.det]
  refine ((j : PadicAlgCl ℓ →+* ℂ).map_det _).trans (congrArg _ ?_)
  rw [map_sub, map_one]
  congr 1
  ext a b
  simp

variable {j r} in
theorem eig_frob {v s σ} (h : HasPolynomial r v ((pol s).map (j.symm : ℂ →+* PadicAlgCl ℓ))) (f : IsArithmeticFrobenius v σ) : eig j r σ = s := by
  rw [eig, Traces.charpoly_eq h f, Polynomial.map_map, Traces.roots_pol]
  simp

theorem card_eig (σ) : (eig j r σ).card = n := by
  rw [eig_eq, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
end

def Weil (i : ℕ) (A : Sys K) : Prop :=
  ∀ᶠ v in cofinite, (∀ z ∈ A v, ‖z‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ i) ∧ ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = pol (A v)

variable {i n : ℕ} {A : Sys K} {r : LAdicRep K ℓ n}

theorem Weil.all (w : Weil i A) {m : ℤ} {j} (h : Matches j r (shift m A)) (j') : Matches j' r (shift m A) :=
  (w.and h).mono fun v ⟨⟨_, P, e⟩, h⟩ => by
    rw [shift, q, map_scale e] at h ⊢
    exact h

theorem Weil.geometric (w : Weil i A) (L : St_lin) {j} (h : Matches j r (shift (-i) A)) : ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → eig j r σ⁻¹ = A v :=
  (w.and h).mono fun v ⟨⟨u, P, e⟩, h⟩ σ f => by
    rw [eig_inv j r L, eig_frob h f, shift, q, ← map_inv e u]
    simp

theorem Weil.matches (w : Weil i A) (B : Base K ℓ) {j} (u : Unramified r) (h : ∀ᶠ v in cofinite, ∃ σ, IsArithmeticFrobenius v σ ∧ eig j r σ⁻¹ = A v) : Matches j r (shift (-i) A) := by
  obtain ⟨C⟩ := Chart.nonempty K
  refine ((B.chart C j).mat _ r _).2 ⟨u, (w.and h).mono fun v ⟨⟨u, P, e⟩, σ, f, h⟩ => ⟨σ, f, ?_⟩⟩
  rw [shift, q, ← map_inv e u, ← h, ← eig_inv j r B.lin, inv_inv]

theorem Weil.exists (w : Weil i A) (B : Base K ℓ) (I : St_integers K ℓ) (Cl : ClosedUnder K ℓ) {j} (h : Matches j r A) :
    ∃ H : LAdicRep K ℓ n, Semisimple H ∧ Arithmetic H ∧ ∀ j, Matches j H (shift (-i) A) := by
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨u, g⟩ := ((B.chart C j).mat _ r _).1 h
  obtain ⟨-, k⟩ := I n n i r u ((w.and h).mono fun v ⟨⟨u, P, e⟩, h⟩ σ f => ⟨-P.nextCoeff, by rw [Traces.trace_eq h f, sum_int e, map_intCast], by
    have := norm_sum (one_lt v) u
    rwa [sum_int e, Complex.norm_intCast, ← eig_frob h f, card_eig] at this⟩)
  obtain ⟨s, s1, s2, s3⟩ := Cl.semisimple n r ⟨u, 0, k⟩
  have m : Matches j s A := ((B.chart C j).mat _ s _).2 ⟨s2.1, g.mono fun v ⟨σ, f, e⟩ => ⟨σ, f, by rw [← e, eig, eig, s3]⟩⟩
  obtain ⟨_, tw, -, t⟩ := s_tate K ℓ
  obtain ⟨-, -, -, t1, t2, t3⟩ := (t n s).2 (-i)
  exact ⟨_, t1 s1, t2 s2, w.all ((t3 j).1 A m)⟩

variable {d c : ℕ} {S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))}

theorem counts_unique {v α α'} (h : CountsAt K d S v α) (h' : CountsAt K d S v α') : ∀ i < 2 * d + 1, α i = α' i := by
  refine VarietiesAutomorphy.weights (one_lt v) h.1 h'.1 fun m pos => ?_
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk (CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p)
  have := NeZero.of_pos pos
  have k : RingHom.ker ((algebraMap _ (FiniteField.Extension (𝓞 K ⧸ v.asIdeal) p m)).comp (Ideal.Quotient.mk v.asIdeal)) = v.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]
  exact (h.2 _ _ m k (FiniteField.natCard_extension (𝓞 K ⧸ v.asIdeal) p m)).symm.trans (h'.2 _ _ m k (FiniteField.natCard_extension (𝓞 K ⧸ v.asIdeal) p m))

variable {α : Pl K → ℕ → Multiset ℂ}

theorem weil (hS : SmoothOver d c S) (h : ∀ᶠ v in cofinite, CountsAt K d S v (α v)) (l : i ≤ 2 * d) : Weil i (α · i) :=
  (h.and (varietiesAreAlgebraic K d c S hS α h i l).1).mono fun v ⟨a, P, e⟩ => ⟨a.1 i, P, e.trans (polynomial_deg α i v)⟩

theorem exists_rep (B : Base K ℓ) (I : St_integers K ℓ) (Cl : ClosedUnder K ℓ) (hS : SmoothOver d c S) (h : ∀ᶠ v in cofinite, CountsAt K d S v (α v)) (i : ℕ) :
    ∃ (b : ℕ) (H : LAdicRep K ℓ b), i ≤ 2 * d → Semisimple H ∧ Arithmetic H ∧ ∀ j, Matches j H (shift (-i) (α · i)) := by
  by_cases l : i ≤ 2 * d
  swap
  · exact ⟨0, BlockSum.nil, fun x => absurd x l⟩
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  obtain ⟨b, E, P, -, e, k⟩ := (varietiesAreAlgebraic K d c S hS α h i l).2
  obtain ⟨r, k⟩ := k ℓ ((j.symm : ℂ →+* PadicAlgCl ℓ).comp E.subtype)
  obtain ⟨H, p⟩ := (weil hS h l).exists B I Cl (j := j) (r := r) ((e.and k).mono fun v ⟨e, k⟩ => by
    rwa [← Polynomial.map_map, e.trans (polynomial_deg α i v)] at k)
  exact ⟨b, H, fun _ => p⟩

variable {b : ℕ → ℕ} {H : ∀ i, LAdicRep K ℓ (b i)} {j : PadicAlgCl ℓ ≃+* ℂ}

theorem lefschetz {σ : GaloisGroup K} {a : ℕ → Multiset ℂ} (e : ∀ i ≤ 2 * d, eig j (H i) σ = a i) (N m : ℕ) :
    (N : PadicAlgCl ℓ) = ∑ i ∈ .range (2 * d + 1), (-1) ^ i * (H i (σ ^ m)).val.trace ↔ (N : ℂ) = ∑ i ∈ .range (2 * d + 1), (-1) ^ i * ((a i).map (· ^ m)).sum := by
  rw [← j.injective.eq_iff, map_natCast, map_sum, Finset.sum_congr rfl fun i hi => ?_]
  rw [map_mul, trace_pow, e i (Finset.mem_range_succ_iff.1 hi), map_pow, map_neg, map_one]

theorem isCohomology (L : St_lin) (hS : SmoothOver d c S) (h : ∀ᶠ v in cofinite, CountsAt K d S v (α v)) (m : ∀ i ≤ 2 * d, Matches j (H i) (shift (-i) (α · i))) :
    IsCohomology j d S H := by
  refine ⟨fun i l => (m i l).mono fun v x => ⟨_, x⟩, ?_⟩
  filter_upwards [h, (Set.finite_Iic (2 * d)).eventually_all.2 fun i l => (weil hS h l).geometric L (m i l)] with v h g σ f
  exact ⟨fun i l z mz => h.1 i z (g i l σ f ▸ mz), fun E _ _ φ m k c => (lefschetz (fun i l => g i l σ f) _ m).2 (h.2 E φ m k c)⟩

theorem matches_of (B : Base K ℓ) (hS : SmoothOver d c S) (h : ∀ᶠ v in cofinite, CountsAt K d S v (α v)) (C : IsCohomology j d S H) (l : i ≤ 2 * d) (j') :
    Matches j' (H i) (shift (-i) (α · i)) := by
  refine (weil hS h l).all ((weil hS h l).matches B (j := j) (C.1 i l) ?_) j'
  filter_upwards [h, C.2] with v h g
  obtain ⟨σ, f⟩ := Traces.frob v
  have : CountsAt K d S v fun i => if i ≤ 2 * d then eig j (H i) σ⁻¹ else 0 := by
    refine ⟨fun i z mz => ?_, fun E _ _ φ m k c => (lefschetz (fun i l => (ite_eq_left l).symm) _ m).1 ((g σ f).2 E φ m k c)⟩
    dsimp only at mz
    split_ifs at mz with x
    exacts [(g σ f).1 i x z mz, by simp at mz]
  exact ⟨σ, f, (ite_eq_left l).symm.trans (counts_unique this h i (by omega))⟩
end VarietyCohomology

open VarietyCohomology in
theorem s_cohom (B : Base K ℓ) (I : St_integers K ℓ) (Cl : ClosedUnder K ℓ) : SemisimpleCohomologyRepsExist K ℓ := by
  intro d c S hS
  obtain ⟨L, _, _, Θ, -, p⟩ := varietiesAreParameters
  obtain ⟨α₀, h₀⟩ := (p K d c S hS).1
  choose b₀ H₀ k using exists_rep B I Cl hS h₀
  refine ⟨⟨b₀, H₀, fun i l => (k i l).1, fun j => isCohomology B.lin hS h₀ fun i l => (k i l).2.2 j⟩, fun j₀ b H C i l => ⟨?_, fun α h j => ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
  · obtain ⟨-, ⟨-, m, n, V, t, d', r', o⟩, g⟩ := k i l
    have e := (s_tr K j₀).sum _ 1 (H i) (fun _ => b₀ i) (fun _ => H₀ i) (fun _ => shift (-i) (α₀ · i)) (by simpa using matches_of B hS h₀ C l j₀) fun _ => g j₀
    exact ⟨C.1 i l, m, n, V, t, d', r', fun σ => by rw [o, e, Fin.sum_univ_one]⟩
  · exact h.mono fun v x => norm_deg (x.1 i)
  · rw [weighted_eq]
    exact matches_of B hS h C l j
  · exact ((weil hS h l).geometric B.lin (matches_of B hS h C l j)).mono fun v g σ f x => by rw [det_eq j _ B.lin, g σ f]

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
