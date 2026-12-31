import Gln.GaussianModel.AllRanks.Zeros.Pairing
import Gln.GaussianModel.AllRanks.Chart.Hodge

noncomputable section
namespace Grand.Zero
open Limit Tube Label Zeta
open scoped ComplexConjugate SchwartzMap
variable {n M o : ℕ} [HasField n] {P : Type} [Setting n P] {s : ℂ} {ℓ : Fin 2 → ℕ} {X : Class P}

theorem HasLabel.star {N : Window} {h : 3 ≤ N.size} {W W'} (k : HasLabel h X W) (e : ∀ i g, sharp g ∈ (Chart.of h i).box → W' i g = conj (W i g)) :
    HasLabel h (star X) W' := hasLabel_of_real fun i D s x t q => by
  have := congrArg Star.star (k i _ x s.ofReal t fun p o ne => q p (Chart.isSharp_of_ne s.ofReal ne o).1)
  simp only [cls_ofReal, star_mul', star_pow, star_cls, ← cls_conj] at this
  refine this.trans (congrArg (· * _) (livesOn_z.congr ((isLabel_value ..).mul s.ofReal).tame.star ((isLabel_value ..).mul s.ofReal).tame fun p o => ?_))
  rw [map_mul, Complex.conj_ofReal, mul_eq_mul_right_iff]
  exact or_iff_not_imp_right.2 fun ne => (e i _ (sharp_mem (Chart.isSharp_of_ne s.ofReal ne o))).symm

variable [NeZero M]

theorem exists_standIn' {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} (b : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    ∃ u : ι → P → ℝ, BoundedTame R u ∧ ∀ i p, chain p ∈ Omega (.sym M) (big (R i)) → u i p = hodge' (.sym M) 0 (φ i) (chain p) :=
  multiplier_hodge' P (M := fun _ => M) (k := fun _ => 0) (.const _) (.const _) Bounded.self.big b

theorem Generates.exists_far [NeZero n] {h : 3 ≤ (Window.sym M).size} {d : Zeta.Datum n s o M ℓ} {𝒜 : _ → Class P} (g : Generates h d.test 𝒜) :
    ∃ ξ, HasRes d.toRoot 𝒜 ξ ∧ IsFar h ξ := by
  obtain ⟨ξ, η, a, b, k⟩ := g.exists_res d.toRoot
  have x : Explicit (frank n - 1) ξ := (k.mono fun _ ⟨_, _, _, e, _⟩ => ⟨_, e⟩).explicit
  refine ⟨ξ, a, x, g.fibre a false, g.fibre a true, ⟨_, (bounded_farLabel d).comp _, g.hasLabel a⟩, (g.hasLabel a).vertical x, -((fdeg n : ℂ)⁻¹ • η),
    .neg (.smul (k.mono fun _ ⟨_, _, _, _, e⟩ => ⟨_, e⟩).explicit _),
    takes_of_tendsto x (v := (Tube.hodge (exactCut (.sym M) 0 0) ·)) (fun {ι R φ} l => ?_) (g.hodge_limit b k false),
    takes_of_tendsto x (v := (hodge' (.sym M) 0 ·)) (fun l => exists_standIn' l) fun φ => ?_⟩
  · exact ⟨_, (basic_basicCut (N := fun _ => .sym M) (k := fun _ => 0) (a := fun _ => 0) (.const _) (Bounded.self (R := R)).big (.const _) (.const _)).bounded_hodge P l,
      fun _ _ m => inReach_zero.hodge_eq (Omega_mono le_reach m) _⟩
  obtain ⟨u, τ, s, l, t⟩ := g.hodge_limit b k true φ
  exact ⟨_, τ, ⟨s.tame.neg, fun R p m => neg_eq_iff_eq_neg.2 (s.eq R p m)⟩, l, by simpa using t.neg⟩

theorem isDualPair_farLabel (dv : fieldLevel n ∣ M) {d d' : Zeta.Datum n s o M ℓ}
    (k : ∀ g ∈ linearGL n, d'.label d'.test (inverseTransposeOverField g).1 = (𝔸.absDet g ^ (2 * s.re) : ℝ) * conj (d.label d.test g.1)) :
    IsDualPair P (2 * s.re) (farLabel d) (farLabel d') := fun U U' p u δ a a' _ e e' q => by
  obtain ⟨G, m, sh⟩ := Chart.exists_shows dv (e ▸ Datum.clean_clean u) (isFixed _) a
  suffices U'.Shows (inverseTransposeOverField G) (U'.g (chain p)) by
    rw [value, value, farLabel_apply d dv (isFixed _) a m sh, farLabel_apply d' dv (isFixed _) a' (inverseTransposeOverField_mem m) this, k G m, sh.absDet_eq_covol]
    simp [mul_left_comm]
  obtain ⟨β, l, re, fi, c⟩ := sh
  obtain rfl : u = .map (Window.sym M).residue l := Units.ext (Datum.ext_iff.1 (e.symm.trans c)).2
  have : inverseTransposeOverField G * 𝔸.ratGL (twistIn n ℚ * Zero.dualGL β * .map (Int.castRingHom _) δ) = twist n * 𝔸.dualGL (G * 𝔸.ratGL β) * 𝔸.ratGL (.map (Int.castRingHom _) δ) := by
    simp only [map_mul, ← twist_eq, inverseTransposeOverField_eq, mul_assoc, show 𝔸.ratGL (Zero.dualGL β) = 𝔸.dualGL (𝔸.ratGL β) from Units.ext rfl]
    rw [← mul_assoc (twist n) (twist n), twist_mul_self, one_mul]
  refine ⟨twistIn n ℚ * Zero.dualGL β * .map (Int.castRingHom _) δ, twistIn n _ * Zero.dualGL l * .map (Int.castRingHom _) δ, ?_, ?_, ?_⟩
  · rw [this, q, ← re, ← Matrix.coe_units_inv]
    generalize G * 𝔸.ratGL β = K
    rw [map_mul, map_mul, realGL_twist, Units.val_mul, Units.val_mul]
    exact congrArg₂ _ rfl (Matrix.ext fun i j => Rat.cast_intCast _)
  · rw [this]
    generalize G * 𝔸.ratGL β = K at fi
    simp only [map_mul, finiteGL_twist, map_twistIn]
    exact congrArg₂ _ (congrArg _ (congrArg Zero.dualGL fi)) (Units.ext (Matrix.ext fun i j => (map_intCast (algebraMap ℚ 𝔸f) _).trans (map_intCast 𝔸.Zhat.subtype _).symm))
  · rw [e', map_mul, map_mul, map_twistIn]
    exact congrArg _ (congrArg₂ _ rfl (by ext; simp))

instance [HasSeries P] : HasPairs P where
  out Z M₀ m₀ := by
    have := HasField.neZero n
    obtain ⟨M, nz, v₀, dv, v⟩ : ∃ M, NeZero M ∧ M₀ ∣ M ∧ fieldLevel n ∣ M ∧ Z.N ∣ M :=
      ⟨_, ⟨mul_ne_zero m₀ (mul_ne_zero (fieldLevel_ne_zero n) Z.ne_zero)⟩, dvd_mul_right .., (dvd_mul_right ..).mul_left _, (dvd_mul_left ..).mul_left _⟩
    have aux (i) := (Z.dvd i).trans v
    have h : 3 ≤ (Window.sym M).size := le_trans (by norm_num) (Nat.pow_le_pow_left ((Z.prime 0).two_le.trans (Nat.le_of_dvd nz.pos (aux 0))) 2)
    let d : Zeta.Datum n Z.s Z.o M Z.ℓ := { Z.first with level := Z.first.level.trans v }
    let d' : Zeta.Datum n Z.s Z.o M Z.ℓ := { Z.second with level := Z.second.level.trans v }
    obtain ⟨𝒜, g⟩ := HasSeries.out (P := P) h d.admissible aux d.level dv
    obtain ⟨𝒜', g'⟩ := HasSeries.out (P := P) h d'.admissible aux d'.level dv
    obtain ⟨ξ, r, f⟩ := g.exists_far
    obtain ⟨ξ', r', f'⟩ := g'.exists_far
    obtain ⟨J, b, e⟩ := exists_power n (2 * Z.s.re - frank n)
    have m := (g'.hasLabel r').mirror f'.explicit (isDualPair_farLabel dv (d := d) (d' := d') Z.label_dual) e
    refine ⟨_, nz, h, ξ, ξ', v₀, f, f', ⟨_, (Bounded.const _).smul ?_, m⟩, ?_, ?_⟩
    · exact (((Bounded.const _).mul (b.comp fun i => (Chart.of h i).box).norm).mul ((bounded_farLabel d).comp (Chart.of h)).norm).of_le
        fun _ => Jet.norm_le (Jet.mulConj_le _ _)
    · obtain ⟨J, -, e⟩ := exists_power n 0
      obtain ⟨𝓖, a, s, q⟩ := g.steps (b := 0) (c := 1) dv r ((g.hasLabel r).star (W' := fun i => (J (Chart.of h i).box).mulConj (farLabel d (.of h i)))
        fun i g m => by rw [Jet.mulConj_apply, e _ g m]; simp) (by simpa using congrArg star f.z_mul) fun i g m => by rw [Jet.mulConj_apply, e _ g m, one_mul]
      exact q ▸ s.res_eq_zero Z.upper
    · obtain ⟨𝓖, a, s, q⟩ := g.steps (b := 2 * Z.s.re - frank n) (c := (-1) ^ (frank n - 1)) dv r m (by simpa using congrArg reflect f'.z'_mul)
        fun i g m => by rw [Jet.coe_smul, Pi.smul_apply, Jet.mulConj_apply, e _ g m, smul_eq_mul, mul_assoc]
      obtain ⟨G, fr, w⟩ := Z.label_ne
      exact q ▸ s.res_ne_zero (by simp) fr w

end Grand.Zero
