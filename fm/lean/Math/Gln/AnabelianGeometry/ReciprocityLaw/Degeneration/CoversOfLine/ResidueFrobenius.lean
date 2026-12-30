import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ConstantOfTrivialDivisor
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueKummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
open PadicSections.B PadicSections.V PadicSections.G Pointwise Function

variable {κ K F Γ : Type} {q Q : ℕ} [Field κ] [Field K] [Field F] [Algebra κ K]

theorem periodic_iff {φ : RingAut F} {z : F} : z ∈ periodicPts φ ↔ ∃ n > 0, (φ ^ n) z = z := by
  simp [periodicPts, IsPeriodicPt, IsFixedPt]

def periodicSubfield (φ : RingAut F) : Subfield F where
  carrier := periodicPts φ
  zero_mem' := ⟨1, one_pos, map_zero φ⟩
  one_mem' := ⟨1, one_pos, map_one φ⟩
  add_mem' := fun ⟨m, m0, hm⟩ ⟨n, n0, hn⟩ => ⟨m * n, mul_pos m0 n0,
    (iterate_map_add φ _ _ _).trans (congrArg₂ _ (hm.mul_const n) (hn.const_mul m))⟩
  mul_mem' := fun ⟨m, m0, hm⟩ ⟨n, n0, hn⟩ => ⟨m * n, mul_pos m0 n0,
    (iterate_map_mul φ _ _ _).trans (congrArg₂ _ (hm.mul_const n) (hn.const_mul m))⟩
  neg_mem' h := Semiconj.mapsTo_periodicPts (fun z => (map_neg φ z).symm) h
  inv_mem' _ h := Semiconj.mapsTo_periodicPts (fun z => (map_inv₀ φ z).symm) h

theorem periodic_of_isIntegral {R : Type} [CommRing R] [Algebra R F] {φ : RingAut F}
    (h : ∀ r : R, algebraMap R F r ∈ periodicSubfield φ) {z : F} (hz : IsIntegral R z) :
    z ∈ periodicSubfield φ := by
  obtain ⟨p, monic, hp⟩ := hz
  choose n n0 hn using h
  set N := ∏ i ∈ p.support, n (p.coeff i)
  have root (k : ℕ) : (p.map (algebraMap R F)).IsRoot ((φ ^ (N * k)) z) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← map_zero (φ ^ (N * k)), ← hp]
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i hi => congrArg (· * _) ?_
    rw [RingAut.coe_pow]
    exact (((hn _).trans_dvd (Finset.dvd_prod_of_mem (fun i => n (p.coeff i)) hi)).mul_const k).eq.symm
  obtain ⟨i, j, lt, e⟩ :=
    (Polynomial.finite_setOfPred_isRoot (monic.map _).ne_zero).exists_lt_map_eq_of_forall_mem root
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [mul_add, pow_add] at e
  exact periodic_iff.2 ⟨N * k, mul_pos (Finset.prod_pos fun i _ => n0 _) (by omega),
    ((φ ^ (N * i)).injective e).symm⟩

theorem exists_exponent {X : Type} (τ : X → X) {S : Set X} (hS : S.Finite) (hQ : 1 < Q) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ (m : ℕ) (E : X → ZMod m), (∀ P ∉ S, E P = 0) → (∀ P, E P = Q * E (τ P)) →
      ∀ P, M * E P = 0 := by
  have iterate {m : ℕ} {E : X → ZMod m} (h : ∀ P, E P = Q * E (τ P)) (P : X) (i : ℕ) :
      E P = Q ^ i * E (τ^[i] P) := by
    induction i with
    | zero => simp
    | succ i ih => rw [ih, h, iterate_succ_apply', pow_succ, mul_assoc]
  have point (P : X) : ∃ M : ℕ, M ≠ 0 ∧ ∀ (m : ℕ) (E : X → ZMod m), (∀ P ∉ S, E P = 0) →
      (∀ P, E P = Q * E (τ P)) → M * E P = 0 := by
    by_cases! H : ∀ i, τ^[i] P ∈ S
    · obtain ⟨i, j, lt, e⟩ := hS.exists_lt_map_eq_of_forall_mem H
      have lt := Nat.pow_lt_pow_right hQ lt
      refine ⟨Q ^ j - Q ^ i, by omega, fun m E _ h => ?_⟩
      have hj := iterate h P j
      rw [← e] at hj
      push_cast [lt.le]
      linear_combination (Q : ZMod m) ^ j * iterate h P i - (Q : ZMod m) ^ i * hj
    · obtain ⟨i, hi⟩ := H
      exact ⟨1, one_ne_zero, fun m E zero h => by simp [iterate h P i, zero _ hi]⟩
  choose M M0 hM using point
  refine ⟨∏ P ∈ hS.toFinset, M P, Finset.prod_ne_zero_iff.2 fun P _ => M0 P, fun m E zero h P => ?_⟩
  by_cases hP : P ∈ S
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem M (hS.mem_toFinset.2 hP)
    rw [hk, Nat.cast_mul, mul_right_comm, hM P m E zero h, zero_mul]
  · rw [zero P hP, mul_zero]

variable (κ Q) in
structure IsFrobenius (φ : RingAut K) : Prop where
  one_lt : 1 < Q
  constants : ∀ c : κ, φ (algebraMap κ K c) = algebraMap κ K (c ^ Q)
  periodic : ∀ z, z ∈ periodicPts φ

variable [IsAlgClosed κ] [CharP κ q]

namespace IsFrobenius
variable {φ : RingAut K} (h : IsFrobenius κ Q φ)
include h

theorem exists_eq_pow (hq : q.Prime) : ∃ d, 1 ≤ d ∧ Q = ringChar κ ^ d := by
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (p := q) (Nat.ne_zero_of_lt h.one_lt) fun {p} hp dvd => by
    by_contra ne
    have : NeZero (p : κ) := ⟨fun e =>
      ne ((Nat.prime_dvd_prime_iff_eq hq hp).1 ((CharP.cast_eq_zero_iff κ q p).1 e)).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ p
    exact hζ.ne_one hp.one_lt (by simpa [(hζ.pow_eq_one_iff_dvd Q).2 dvd] using h.constants ζ)
  rw [ringChar.eq κ q]
  exact ⟨_, Nat.pos_of_ne_zero fun zero => h.one_lt.ne' (by rwa [zero] at e), e⟩

def toKAut : ConstantPreservingAut₃ κ K where
  σ := φ
  keep c := ⟨_, h.constants c⟩
  keep_symm c := (IsAlgClosed.exists_pow_nat_eq c (Nat.zero_lt_of_lt h.one_lt)).imp fun d hd =>
    φ.symm_apply_eq.2 (by rw [h.constants, hd])

theorem exists_nsmul_principal (hq : q.Prime) (hK : IsFunField κ K) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (m : ℕ) (E : HDiv κ K), (m : κ) ≠ 0 → m • E ∈ Prin κ K →
      HDiv.push h.toKAut E - Q • E ∈ Prin κ K → N • E ∈ Prin κ K := by
  have hd : PlaceDegreeAutInvariant.{0} := placeDegreeAutInvariant_holds
  obtain ⟨fin, kill⟩ := picZero_frobenius_eigenvector_bound κ K ‹_› hK hd Q h.toKAut (h.exists_eq_pow hq)
    (fun c => (h.constants c).trans (map_pow _ _ _)) fun z => by
      obtain ⟨n, n0, hn⟩ := h.periodic z
      exact ((Set.finite_Iio n).image (φ^[·] z)).subset fun _ ⟨i, e⟩ =>
        ⟨i % n, Nat.mod_lt _ n0, (hn.iterate_mod_apply i).trans e⟩
  refine ⟨Nat.card {y : PicardZero κ K // PicardZero.push hd h.toKAut y = y},
    Nat.card_ne_zero.2 ⟨⟨⟨0, map_zero _⟩⟩, fin.to_subtype⟩, fun m E hm torsion frob => ?_⟩
  have deg : degHom κ K (m • E) = 0 := PadicSections.K.deg_principal_eq_zero κ K hK _ torsion
  rw [map_nsmul, smul_eq_zero] at deg
  let E₀ : DegreeZeroDivisors κ K := ⟨E, deg.resolve_left fun e => by simp [e] at hm⟩
  have zero (n : ℕ) : n • (QuotientAddGroup.mk E₀ : PicardZero κ K) = 0 ↔ n • E ∈ Prin κ K :=
    QuotientAddGroup.eq_zero_iff (n • E₀)
  exact (zero _).1 <| congrArg Subtype.val <| kill m hm ⟨_, (zero m).2 torsion⟩ <| Subtype.ext <|
    (QuotientAddGroup.eq_iff_sub_mem (x := DegreeZeroDivisors.push hd h.toKAut E₀) (y := Q • E₀)).2 frob

theorem exists_pow_eq_pow (hq : q.Prime) (hK : IsFunField κ K) {S : Set (HPlace κ K)} (hS : S.Finite) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ (m : ℕ) (a b : K), (m : κ) ≠ 0 → a ≠ 0 → b ≠ 0 → φ a = a ^ Q * b ^ m →
      (∀ V ∉ S, (m : ℤ) ∣ ord V a) → ∃ w, a ^ M = w ^ m := by
  obtain ⟨M, M0, hM⟩ := exists_exponent (HPlace.push h.toKAut) hS h.one_lt
  obtain ⟨N, N0, hN⟩ := h.exists_nsmul_principal hq hK
  refine ⟨N * M, mul_ne_zero N0 M0, fun m a b hm a0 b0 e dvd => ?_⟩
  have m0 : m ≠ 0 := fun e => by simp [e] at hm
  obtain ⟨A, hA⟩ := exists_isDivOf hK a a0
  obtain ⟨B, hB⟩ := exists_isDivOf hK b b0
  have push : HDiv.push h.toKAut A = Q • A + m • B := Finsupp.ext fun V => by
    rw [← ord_eq hK (CutNOPushA_push h.toKAut hA), show h.toKAut.σ a = _ from e,
      ord_mul hK (pow_ne_zero _ a0) (pow_ne_zero _ b0)]
    simp [ord_pow hK a0, ord_pow hK b0, ord_eq hK hA, ord_eq hK hB]
  obtain ⟨E, hE⟩ : ∃ E : HDiv κ K, m • E = M • A := by
    refine ⟨A.mapRange (fun k : ℤ => M * k / m) (by simp), Finsupp.ext fun V => Int.mul_ediv_cancel' ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]
    refine hM m (A ·) (fun V hV => ?_) (fun V => ?_) V
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (ord_eq hK hA V ▸ dvd V hV)
    · simp [← HDiv.push_apply h.toKAut A V, push]
  have frob : HDiv.push h.toKAut E - Q • E = M • B := nsmul_right_injective m0 <| by
    beta_reduce
    rw [smul_sub, ← map_nsmul, smul_comm m Q, hE, map_nsmul, push]
    module
  obtain ⟨w, w0, hw⟩ := hN m E hm (hE ▸ (Prin κ K).nsmul_mem ⟨a, a0, hA⟩ M)
    (frob ▸ (Prin κ K).nsmul_mem ⟨b, b0, hB⟩ M)
  obtain ⟨c, hc⟩ := CutNOPushK_const hK (u := a ^ (N * M) / w ^ m) <|
    isDivOf_of_ord hK (by simp [a0, w0]) fun V => by
      have : m * E V = M * A V := DFunLike.congr_fun hE V
      rw [ord_div hK (pow_ne_zero _ a0) (pow_ne_zero _ w0), ord_pow hK a0, ord_pow hK w0, ord_eq hK hA,
        ord_eq hK hw]
      simp [mul_assoc, ← this, mul_left_comm]
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero m0)
  exact ⟨algebraMap κ K c * w, by rw [mul_pow, ← map_pow, hc, div_mul_cancel₀ _ (pow_ne_zero _ w0)]⟩

end IsFrobenius

variable [Algebra κ F] [Algebra K F] [IsScalarTower κ K F] [Group Γ] [MulSemiringAction Γ F]
  [IsGaloisGroup Γ K F] {φ : RingAut F} {θ : Γ → Γ}

omit [IsAlgClosed κ] in
variable (K) in
theorem IsFrobenius.restrict (h : IsFrobenius κ Q φ) (surj : θ.Surjective)
    (hθ : ∀ g z, φ (g • z) = θ g • φ z) :
    ∃ σ : RingAut K, IsFrobenius κ Q σ ∧ Semiconj (algebraMap K F) σ φ := by
  have inj := (algebraMap K F).injective
  choose σ hσ using fun a : K => exists_algebraMap K (z := φ (algebraMap K F a)) <|
    surj.forall.2 fun g => by rw [← hθ, smul_algebraMap]
  choose τ hτ using fun a : K => exists_algebraMap K (z := φ.symm (algebraMap K F a)) fun g : Γ =>
    φ.injective (by simp [hθ])
  refine ⟨⟨⟨σ, τ, fun a => inj (by simp [hσ, hτ]), fun a => inj (by simp [hσ, hτ])⟩,
    fun a b => inj (by simp [hσ]), fun a b => inj (by simp [hσ])⟩,
    ⟨h.one_lt, fun c => inj ((hσ _).trans ?_), fun a => ?_⟩, hσ⟩
  · simp only [← IsScalarTower.algebraMap_apply, h.constants]
  · obtain ⟨n, n0, hn⟩ := h.periodic (algebraMap K F a)
    exact ⟨n, n0, inj ((Semiconj.iterate_right hσ n a).trans hn)⟩

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [IsGalois K F]
  (h : IsCover κ K F Γ) (hq : q.Prime) {S : Set (HPlace κ K)} (hS : S.Finite)
  (unramified : ∀ W : HPlace κ F, below K W ∉ S → ∀ g : Γ, g • W.1 = W.1 → g = 1)
  (hφ : IsFrobenius κ Q φ) (surj : θ.Surjective) (hθ : ∀ g z, φ (g • z) = θ g • φ z)
include h hq hS unramified hφ surj hθ

theorem IsCover.exists_mul_eq_zero : ∃ M : ℕ, M ≠ 0 ∧ ∀ (n : ℕ) [NeZero n] (f : Γ → ZMod n), IsHom f →
    (∀ g, f (θ g) = f g) → ∀ g, M * f g = 0 := by
  obtain ⟨σ, frob, hσ⟩ := hφ.restrict K surj hθ
  obtain ⟨M, M0, hM⟩ := frob.exists_pow_eq_pow hq h.isFunField hS
  refine ⟨M, M0, fun n _ f hf fixed g => ?_⟩
  obtain ⟨m, ψ, m0, hm, -, inj, root⟩ := h.kummer hq n
  obtain ⟨y, a, y0, a0, ha, hy⟩ := root f hf
  obtain ⟨b, hb⟩ := exists_algebraMap K (z := φ y / y ^ Q) <| surj.forall.2 fun g => by
    rw [smul_div₀', ← hθ, smul_pow', hy, hy, fixed, map_mul, hφ.constants, map_pow, mul_pow,
      mul_div_mul_left _ _ (((ψ.val_isUnit _).map _).pow Q).ne_zero]
  obtain ⟨w, hw⟩ := hM m a b hm a0 ((map_ne_zero (algebraMap K F)).1 (by rw [hb]; simp [y0]))
    ((algebraMap K F).injective <| by
      rw [hσ a, map_mul, map_pow, map_pow, ha, hb, pow_right_comm, ← mul_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ y0), map_pow]) fun V hV => by
    obtain ⟨W, rfl⟩ := exists_above F V
    exact (h.dvd_ord_below_iff W y0 m0 ha hy).2 fun g hg => by
      rw [unramified W hV g hg, hf.map_one, ψ.map_zero_eq_one]
  obtain ⟨c, hc⟩ := exists_constant_of_pow_eq κ (y := y ^ M) (z := algebraMap K F w) m0
    ((map_ne_zero _).2 (ne_zero_pow m0 (hw ▸ pow_ne_zero M a0)))
    (by rw [← map_pow, ← hw, map_pow, ha, pow_right_comm])
  have : g • y ^ M = y ^ M := by rw [hc, smul_mul', smul_constant K, smul_algebraMap]
  rw [smul_pow', hy, mul_pow, mul_eq_right₀ (pow_ne_zero _ y0), ← map_pow,
    FaithfulSMul.algebraMap_eq_one_iff, ← ψ.map_nsmul_eq_pow, nsmul_eq_mul] at this
  exact inj _ (hf.const_mul M) g this

theorem IsCover.eq_zero_of_frobenius {ℓ : ℕ} [Fact ℓ.Prime] {f : Γ → ℚ_[ℓ]} (hf : IsHom f)
    (fixed : ∀ g, f (θ g) = f g) (g : Γ) : f g = 0 := by
  obtain ⟨M, M0, hM⟩ := h.exists_mul_eq_zero hq hS unramified hφ surj hθ
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.1.norm.continuousOn
  suffices f k = 0 by simpa [this] using hk (Set.mem_univ g)
  let f' (g : Γ) : ℤ_[ℓ] := ⟨f g / f k, by
    rw [norm_div]; exact div_le_one_of_le₀ (hk (Set.mem_univ g)) (norm_nonneg _)⟩
  have hf' : IsHom f' := ⟨(hf.1.div_const _).subtype_mk _,
    fun a b => Subtype.ext ((congrArg (· / f k) (hf.2 a b)).trans (add_div _ _ _))⟩
  have continuous (n : ℕ) : Continuous (PadicInt.toZModPow (p := ℓ) n) := by
    refine continuous_of_tendsto_nhds_zero _ (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [Metric.closedBall_mem_nhds 0
      (zpow_pos (Nat.cast_pos.2 (NeZero.pos ℓ)) (-n : ℤ))] with z hz
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      ← mem_closedBall_zero_iff]
  have : M * f' k = 0 := PadicInt.ext_of_toZModPow.1 fun n => by
    simpa using hM (ℓ ^ n) (fun g => PadicInt.toZModPow n (f' g))
      ⟨(continuous n).comp hf'.1, fun a b => by rw [hf'.2, map_add]⟩
      (fun g => congrArg _ (Subtype.ext (congrArg (· / f k) (fixed g)))) k
  have : f k / f k = 0 := congrArg Subtype.val ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M0))
  simpa using this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
