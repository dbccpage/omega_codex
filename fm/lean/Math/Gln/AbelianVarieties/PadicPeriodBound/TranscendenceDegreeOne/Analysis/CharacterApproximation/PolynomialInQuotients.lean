import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UnitValues

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)

theorem exists_units_quotient_of_commuting {K L C ι κ : Type} [Field K] [Field L] [CommRing C] [Fintype ι] [DecidableEq ι] [Fintype κ] (σ : K →+* L) (β : C →+* Matrix ι ι L)
    (γ : L →+* C) (hγ : ∀ r, β (γ r) = r • 1) (A : Option κ → Matrix ι ι K) (G : Option κ → C) (h : ∀ k, (A k).map σ = β (G k)) :
    ∃ u : Multiplicative (κ → ℤ) →* (Matrix ι ι K)ˣ, ∀ (π : C) (φ : κ → C), (∀ k, G k ∣ π) → π * π = π → (∀ k, π * G (some k) = π * G none * φ k) →
      ∀ a : κ → ℕ, β π * (u (.ofAdd fun k => a k)).1.map σ = β (π * ∏ k, φ k ^ a k) := by
  let 𝒜 : Subalgebra K (Matrix ι ι K) :=
    { carrier := {x | ∃ g, x.map σ = β g}
      mul_mem' := fun ⟨g, e⟩ ⟨g', e'⟩ => ⟨g * g', by rw [Matrix.map_mul, e, e', map_mul]⟩
      add_mem' := fun ⟨g, e⟩ ⟨g', e'⟩ => ⟨g + g', by rw [Matrix.map_add _ (map_add σ), e, e', map_add]⟩
      algebraMap_mem' := fun r => ⟨γ (σ r), by rw [hγ]; ext; simp [algebraMap_matrix_apply, one_apply, apply_ite σ]⟩ }
  letI : CommRing 𝒜 := { (inferInstance : Ring 𝒜) with
    mul_comm := fun ⟨x, g, e⟩ ⟨y, g', e'⟩ => Subtype.ext (Matrix.map_injective σ.injective (by
      change (x * y).map σ = (y * x).map σ
      rw [Matrix.map_mul, Matrix.map_mul, e, e', ← map_mul, mul_comm, map_mul])) }
  haveI : IsArtinianRing 𝒜 := IsArtinianRing.of_finite K 𝒜
  let f : 𝒜 →+* Matrix ι ι L := σ.mapMatrix.comp 𝒜.val.toRingHom
  let a : Option κ → 𝒜 := fun k => ⟨A k, _, h k⟩
  have fa : ∀ k, f (a k) = β (G k) := h
  have inv : ∀ k, ∃ (n : ℕ) (w : 𝒜), (a k * w) * (a k * w) = a k * w ∧ a k ^ n * (a k * w) = a k ^ n := fun k => by
    obtain ⟨n, y, e⟩ := IsArtinian.exists_pow_succ_smul_dvd (a k) (1 : 𝒜)
    simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at e
    have p : ∀ i, a k ^ n * (a k * y) ^ i = a k ^ n := fun i => by
      induction i with
      | zero => simp
      | succ i l => rw [pow_succ (a k * y), ← mul_assoc, l, ← mul_assoc, ← pow_succ, e]
    exact ⟨n, a k ^ n * y ^ (n + 1), by linear_combination (a k * y ^ (n + 1)) * p (n + 1), by linear_combination p (n + 1)⟩
  choose n w i₁ i₂ using inv
  let v : Option κ → 𝒜ˣ := fun k => ⟨a k * (a k * w k) + (1 - a k * w k), w k * (a k * w k) + (1 - a k * w k),
    by linear_combination (a k * w k + 2 - a k - w k) * i₁ k, by linear_combination (a k * w k + 2 - a k - w k) * i₁ k⟩
  let u : Multiplicative (κ → ℤ) →* 𝒜ˣ :=
    { toFun := fun x => ∏ k, (v (some k) * (v none)⁻¹) ^ x.toAdd k
      map_one' := by simp
      map_mul' := fun x y => by simp [_root_.zpow_add, Finset.prod_mul_distrib] }
  refine ⟨(Units.map 𝒜.val.toMonoidHom).comp u, fun π φ d p q x => ?_⟩
  have e : ∀ k, β π * f (a k * w k) = β π := fun k => by
    obtain ⟨η, t⟩ := d k
    have : β π = β (π * η ^ n k) * f (a k ^ n k) := by
      rw [map_pow, fa, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm η, ← t, ← pow_succ', (IsIdempotentElem.pow_succ_eq _ p :)]
    rw [this, mul_assoc, ← map_mul, i₂]
  have e₁ : ∀ k, β π * f (v k).1 = β (π * G k) := fun k => by
    change β π * f (a k * (a k * w k) + (1 - a k * w k)) = _
    rw [mul_comm (a k), map_add, map_sub, map_one, mul_add, mul_sub, e, map_mul f, ← mul_assoc, e, fa, map_mul, mul_one, sub_self, add_zero]
  have e₂ : ∀ k, β π * f (v (some k) * (v none)⁻¹).1 = β (π * φ k) := fun k => by
    rw [Units.val_mul, map_mul, ← mul_assoc, e₁, q, mul_comm _ (φ k), map_mul, ← e₁, mul_assoc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one,
      ← map_mul, mul_comm]
  have m : ∀ (y y' : 𝒜) g g', β π * f y = β (π * g) → β π * f y' = β (π * g') → β π * f (y * y') = β (π * (g * g')) := fun y y' g g' s t => by
    rw [map_mul, ← mul_assoc, s, mul_comm π, map_mul, mul_assoc, t, ← map_mul]; congr 1; ring
  change β π * f (∏ k, (v (some k) * (v none)⁻¹) ^ ((x k : ℕ) : ℤ)).1 = _
  simp only [zpow_natCast, Units.coe_prod, Units.val_pow_eq_pow_val]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert k s l i =>
    rw [Finset.prod_insert l, Finset.prod_insert l]
    refine m _ _ _ _ ?_ i
    induction x k with
    | zero => simp
    | succ j i => rw [pow_succ, pow_succ]; exact m _ _ _ _ i (e₂ k)


variable {A : Arith} {dg : Degree A} {b : Base} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {σ : K →+* ℂ} {et r : ℕ → ℝ}
  {ι κ μ : ExponentialSizeIndexSets b}
theorem Tame.of_mul {R : ComplexMatrixFamily ι ι} {t : ComplexMatrixFamily ι ι} (h : Tame et R) (k : Tame et (fun j => R j * t j : ComplexMatrixFamily ι ι)) : Tame et t :=
  let ⟨_, C, h⟩ := h; let ⟨s, C', k⟩ := k; ⟨s, C + C', fun ε e => ((h _ (half_pos e)).and (k _ (half_pos e))).mono fun j ⟨a, c⟩ => by
    have p := (a.2.mul (t j)).trans c.1
    have q := c.2.trans (a.1.mul (t j))
    rw [one_mul] at p q
    exact ⟨p.mono (by linarith) (by linarith), q.mono (by linarith) (by linarith)⟩⟩
theorem rk_off {C ι : Type} [CommRing C] [Fintype ι] [DecidableEq ι] (β : C →+* Matrix ι ι ℂ) {π : C} {X : Matrix ι ι ℂ} (h : β π * X = 0) :
    X.rank ≤ (β (1 - π)).rank := by
  have : X = β (1 - π) * X := by rw [map_sub, map_one, sub_mul, h, one_mul, sub_zero]
  exact (congrArg _ this).trans_le (rank_mul_le_left _ _)
structure QuotientPolynomialApproximation (σ : K →+* ℂ) (et r : ℕ → ℝ) (R s : ComplexMatrixFamily ι ι) {τ : Type} [Fintype τ] (D : ℕ → ℕ) (T : ∀ j, (τ → ℕ) → Matrix (ι.ι j) (ι.ι j) K) where
  C : ℕ → Type
  [ring : ∀ j, CommRing (C j)]
  β : ∀ j, C j →+* Matrix (ι.ι j) (ι.ι j) ℂ
  γ : ∀ j, ℂ →+* C j
  G : ∀ j, (τ → ℕ) → C j
  φ : ∀ j, τ → C j
  χ : ∀ j, C j
  Q : ℕ → MvPolynomial τ ℂ
  n : ℕ → ℕ
  isNegligibleSize : Lil b (n ·) (D · + 1)
  eq : ∀ᶠ j in (b.U : Filter ℕ), 1 ≤ D j ∧ IsUnit (R j) ∧ (∀ x, β j (γ j x) = x • 1) ∧ β j (χ j) = s j ∧ (∀ k, (Q j).degreeOf k ≤ n j) ∧
    ∀ a, (∀ k, a k ≤ D j) → R j * (T j a).map σ = β j (G j a) * R j
  near : ∃ c : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∃ π, π * π = π ∧ G j 0 ∣ π ∧ (∀ k, φ j k ∣ π) ∧
    (∀ a, (∀ k, a k ≤ D j) → π * G j a = π * G j 0 * ∏ k, φ j k ^ a k) ∧ (β j (1 - π)).rank ≤ ε * card (ι.ι j) ∧
    Up (ε * card (ι.ι j)) (c * et j - r j) (β j (π * (χ j - (Q j).eval₂ (γ j) (φ j))))
attribute [instance] QuotientPolynomialApproximation.ring
variable {R s : ComplexMatrixFamily ι ι} {τ : Type} [Fintype τ] {D : ℕ → ℕ} {T : ∀ j, (τ → ℕ) → Matrix (ι.ι j) (ι.ι j) K}
theorem idem_dvd {C : Type} [CommRing C] {π g g' : C} {φ : τ → C} {a : τ → ℕ} (p : π * π = π) (d : g ∣ π) (d' : ∀ k, φ k ∣ π)
    (e : π * g' = π * g * ∏ k, φ k ^ a k) : g' ∣ π := by
  have : π * g * ∏ k, φ k ^ a k ∣ π * π * ∏ k, π ^ a k := mul_dvd_mul (mul_dvd_mul_left _ d) (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => pow_dvd_pow_of_dvd (d' k) _)
  rw [p, Finset.prod_pow_eq_pow_sum, ← pow_succ', (IsIdempotentElem.pow_succ_eq _ p :), ← e] at this
  exact dvd_of_mul_left_dvd this
theorem QuotientPolynomialApproximation.qi (x : QuotientPolynomialApproximation σ et r R s D T) {a : ℕ → τ → ℕ} (h : ∀ j k, a j k ≤ D j) : IsQuasiIsomorphism₂ (k := fun _ => K) (ι := ι) (κ := ι) fun j => T j (a j) :=
  let ⟨_, n⟩ := x.near; IsQuasiIsomorphism₂.iff.2 ⟨.refl _, ExponentialSizeIndexSets.Lil.iff.2 fun ε e => ((n ε e).and x.eq).mono fun j ⟨⟨π, p, d, d', q, k, _⟩, _, u, _, _, _, i⟩ => by
    obtain ⟨η, t⟩ := idem_dvd p d d' (q _ (h j))
    have l := MumfordTateTateForms.N.rk_add (x.β j π) (x.β j (1 - π))
    have l' : (x.β j π).rank ≤ (T j (a j)).rank := by
      rw [← MumfordTateTateForms.N.rk_map σ, ← rank_mul_eq_right_of_isUnit_det _ (Matrix.map _ _) ((isUnit_iff_isUnit_det _).1 u), i _ (h j),
        rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 u), t, map_mul]
      exact rank_mul_le_left _ _
    rw [← map_add, add_sub_cancel, map_one, rank_one] at l
    have := (Nat.cast_le (α := ℝ)).2 (l.trans (Nat.add_le_add_right l' _))
    rw [abs_of_nonneg (sub_nonneg.2 (rk_le (k := fun _ => K) (fun j => T j (a j)) j).1)]; push_cast at this; linarith⟩
theorem QuotientPolynomialApproximation.fix (x : QuotientPolynomialApproximation σ et r R s D T) (E : Eye m σ et r) (e₁ : ∀ j, 1 ≤ et j) (hR : Tame et R) (hs : Tame et s) (z : W.L.X ι)
    (h : ∀ a : ℕ → τ → ℕ, (∀ j k, a j k ≤ D j) → W.S.op (fun j => T j (a j)) z = W.S.op (fun j => T j 0) z) :
    E.act s (E.act R (E.red z)) = E.act R (E.red z) := by
  obtain ⟨c, n⟩ := x.near
  have : ∀ᶠ j in (b.U : Filter ℕ), ∃ u : Multiplicative (τ → ℤ) →* (Matrix (ι.ι j) (ι.ι j) K)ˣ, ∀ π, π * π = π → x.G j 0 ∣ π → (∀ k, x.φ j k ∣ π) →
      (∀ a, (∀ k, a k ≤ D j) → π * x.G j a = π * x.G j 0 * ∏ k, x.φ j k ^ a k) →
      ∀ a : τ → ℕ, x.β j π * (R j * (u (.ofAdd fun k => a k)).1.map σ) = x.β j (π * ∏ k, x.φ j k ^ a k) * R j := x.eq.mono fun j ⟨o, ⟨U, u⟩, g, _, _, i⟩ => by
    have l : ∀ k k', (Pi.single k 1 : τ → ℕ) k' ≤ D j := fun k k' => by rw [Pi.single_apply]; split_ifs; exacts [o, Nat.zero_le _]
    let β : x.C j →+* Matrix (ι.ι j) (ι.ι j) ℂ :=
      { toFun := fun g => U⁻¹.1 * x.β j g * U.1, map_one' := by simp, map_zero' := by simp, map_add' := by simp [mul_add, add_mul]
        map_mul' := fun g g' => by simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left] }
    obtain ⟨v, w⟩ := exists_units_quotient_of_commuting σ β (x.γ j) (fun y => by change U⁻¹.1 * _ * U.1 = _; rw [g, mul_smul_comm, mul_one, smul_mul_assoc, U.inv_mul])
      (fun k => T j (k.elim 0 (Pi.single · 1))) (fun k => x.G j (k.elim 0 (Pi.single · 1))) fun k => by
        change _ = U⁻¹.1 * _ * U.1
        rw [mul_assoc, u, ← i _ (by cases k; exacts [fun _ => Nat.zero_le _, l _]), ← u, U.inv_mul_cancel_left]
    refine ⟨v, fun π p d d' q a => ?_⟩
    have := congrArg (U.1 * ·) (w π (x.φ j) (fun k => by cases k; exacts [d, idem_dvd p d d' (q _ (l _))]) p (fun k => by
      simpa [Pi.single_apply] using q _ (l k)) a)
    simpa only [β, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc, Units.mul_inv_cancel_left, ← u] using this
  obtain ⟨u, hu⟩ := Wb.ev_choice this
  have qu : ∀ a : ℕ → _, IsQuasiIsomorphism₂ (k := fun _ => K) (ι := ι) (κ := ι) fun j => (u j (a j)).1 := fun a => IsQuasiIsomorphism₂.unit (.of_forall fun _ => Units.isUnit _)
  have q0 := x.qi (a := 0) fun _ _ => Nat.zero_le _
  have f₁ : ∀ a : ℕ → τ → ℕ, (∀ j k, a j k ≤ D j) → W.S.op (fun j => (u j (.ofAdd fun k => a j k)).1) z = z := fun a l => (W.S.op_iso _ q0).1.injective (by
    refine (W.S.op_mul _ _ q0 (qu _) z).symm.trans ((congrFun (W.S.op_nr _ _ (x.qi l) (ExponentialSizeIndexSets.Lil.iff.2 fun ε e => ?_)) z).trans (h a l))
    filter_upwards [n ε e, x.eq, hu] with j ⟨π, p, d, d', q, k, _⟩ ⟨_, U, _, _, _, i⟩ w
    rw [abs_of_nonneg (Nat.cast_nonneg _), ← MumfordTateTateForms.N.rk_map σ, ← rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 U)]
    refine le_trans (Nat.cast_le.2 (rk_off _ ?_)) k
    rw [Matrix.map_sub _ (map_sub σ), Matrix.map_mul, mul_sub, ← mul_assoc, Pi.zero_apply, i _ (l j), i 0 fun _ => Nat.zero_le _, mul_sub, ← mul_assoc, ← map_mul, q _ (l j),
      mul_assoc (x.β j _), ← mul_assoc (x.β j π), ← map_mul, mul_comm π, map_mul _ _ π, mul_assoc (x.β j _), w π p d d' q, ← mul_assoc, ← map_mul, mul_assoc, sub_self])
  have i := into_self_of_fixed_by_units (S := m.ms) (x := z) (fun j => MonoidHom.prod 1 (u j)) x.isNegligibleSize fun a l => by
    have p := W.S.op_mul _ _ (qu fun j => .ofAdd (a j)) (qu fun j => .ofAdd fun k => (-a j k).toNat) z
    rw [f₁ _ fun j k => by have := abs_le.1 (l j k); omega] at p
    refine (congrArg _ (W.S.rename_one₂ _ (.of_forall fun _ => rfl) z)).trans (p.symm.trans (Eq.trans ?_ (f₁ (fun j k => (a j k).toNat) fun j k => by
      have := abs_le.1 (l j k); omega)))
    congr 1; funext j; rw [← Units.val_mul, ← map_mul, ← ofAdd_add]; congr 3; funext k; simp only [Pi.add_apply]; omega
  let t : ComplexMatrixFamily ι ι := fun j => ∑ a ∈ (x.Q j).support, (x.Q j).coeff a • (u j (.ofAdd fun k => a k)).1.map σ
  obtain ⟨a₁, a₂⟩ := E.act_mul s R hs hR
  obtain ⟨a₃, a₄⟩ := E.act_off _ (fun j => R j * t j) a₁ (by
    obtain ⟨-, c', k'⟩ := hR
    refine ⟨c + c' + 1, fun ε e => ?_⟩
    filter_upwards [n (ε / 3) (by positivity), k' (ε / 3) (by positivity), x.eq, hu] with j ⟨π, p, d, d', q, k, o⟩ o' ⟨_, U, g, g', _, i⟩ w
    have y : x.β j π * (R j * t j) = x.β j (π * (x.Q j).eval₂ (x.γ j) (x.φ j)) * R j := by
      simp only [t, Finset.mul_sum, mul_smul_comm, w π p d d' q, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul, mul_left_comm π, map_mul _ (x.γ j _), g,
        smul_mul_assoc, one_mul]
    have y' : s j * R j - R j * t j = x.β j (π * (x.χ j - (x.Q j).eval₂ (x.γ j) (x.φ j))) * R j + x.β j (1 - π) * (s j * R j - R j * t j) := by
      rw [mul_sub π, map_sub, sub_mul, ← y, map_mul, g', map_sub, map_one]; noncomm_ring
    have v := o.mul (R j)
    rw [one_mul] at v
    have := (Nat.cast_le (α := ℝ)).2 (rank_mul_le_left (x.β j (1 - π)) (s j * R j - R j * t j))
    exact y' ▸ ((v.trans o'.1).add (Rel.of_rank _ _ _)).mono (by linarith) (by linarith [e₁ j]))
  have a₅ := hR.of_mul a₃
  rw [← a₂, ← a₄, (E.act_mul R t hR a₅).2, ← E.rename_one₂, E.alg _ z z 1 t i le_rfl a₅ (x.eq.mono fun j ⟨_, _, _, _, g, _⟩ =>
    Submodule.sum_mem _ fun a l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨fun k => a k, fun k => by
      rw [Nat.abs_cast]; exact_mod_cast (MvPolynomial.monomial_le_degreeOf k l).trans (g k), rfl⟩, rfl⟩)), E.rename_one₂]

end TranscendenceDegreeOne.E
