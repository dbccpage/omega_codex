import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.SmallIntegers
import Gln.GaussianModel.AbcAndZeta.Lift.Pencil.Profiles
later_mathlib

open NumberField Function Discrete ModP DigitProfile FastGrowingBounds Filter Module LatticeBox
open scoped NNReal Topology

noncomputable section

namespace FiltrationCone

variable {R δ : Type} [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q B M : ℕ} {k : ℝ}
  {S X Y : SampleSpace → R}

variable (ω M k S) in
structure FillsBox : Prop where
  uniformMod : UniformMod ω M S
  nearBox : ∃ r, NearBox ω M S r ∧ k ^ 4 * r ≤ M

theorem FillsBox.dist_info_le {F} [Field F] [NumberField F] {A : FiltrationCone F} [NeZero M]
    (fills : FillsBox ω M k S) (one_le : 1 ≤ k) :
    dist (info A S) (info A (coordMod ω M ∘ S)) ≤ 2 * √(Fintype.card δ) / k := by
  obtain ⟨flat, r, near, margin⟩ := fills
  set U := coordMod ω M ∘ S
  let Q := boxDiv ω M ∘ S
  have reads : S.FactorsThrough (pair Q U) := fun o o' eq => by
    rw [← boxRep_add_smul_boxDiv ω M (S o), ← boxRep_add_smul_boxDiv ω M (S o')]
    exact congr(boxRep _ ($eq).2 + _ • ($eq).1)
  calc _ = dist (info A (pair Q U)) (info A U) := by
        rw [info_congr reads fun _ _ eq => congr((boxDiv _ _ $eq, coordMod _ _ $eq))]
    _ ≤ √(entropy Q) := dist_info_pair_le (flat.isLocal.comp _) flat.uniform.isLocal
    _ ≤ _ := flat.sqrt_entropy_boxDiv_le near one_le margin

variable (ω q B k X Y) in
structure IsBoxPair : Prop where
  uniformMod_left : UniformMod ω (q ^ 4) X Y
  nearBox_left : NearBox ω (q ^ 4) X (B * q ^ 3)
  uniformMod_right : UniformMod ω (q ^ 3) Y X
  nearBox_right : NearBox ω (q ^ 3) Y 0
  independent : Independent X Y
  one_le : 1 ≤ k
  mul_le : k ^ 4 * (2 * B + 1) ≤ q

theorem exists_isBoxPair [NeZero q] {Γ α : Type} [AddCommGroup Γ] {ρ : R →+ Γ}
    (kills : ∀ x, ρ (q ^ 4 • x) = 0) {V} (uniform : Uniform (ρ ∘ V)) {Z : SampleSpace → α}
    (hZ : IsLocal Z) (known : V.FactorsThrough Z) (short : CoordLE ω V (B * q ^ 3)) (one_le : 1 ≤ k)
    (mul_le : k ^ 4 * (2 * B + 1) ≤ q) : ∃ T Y, ∃ (β : Type) (P : SampleSpace → β),
      IsBoxPair ω q B k (V + T) Y ∧ ρ ∘ (V + T) = ρ ∘ V ∧
        Uniform P ∧ Independent P Z ∧ (pair T Y).FactorsThrough P := by
  obtain ⟨φ, rfl⟩ := exists_comp_coordMod_eq ω ρ kills
  obtain ⟨P, hP, fresh⟩ := hZ.exists_uniform_independent ((δ → ZMod (q ^ 3)) × φ.ker)
  obtain ⟨K, U, rfl⟩ : ∃ K U, P = pair K U := ⟨_, _, rfl⟩
  let T := boxRep ω ∘ Subtype.val ∘ U
  have flat : Uniform (coordMod ω (q ^ 4) ∘ (V + T)) := by
    have sum : coordMod ω (q ^ 4) ∘ (V + T) = coordMod ω _ ∘ V + Subtype.val ∘ U := by
      simp [T, funext_iff]
    exact sum ▸ hP.snd.add_ker
      (fresh.mono (factorsThrough_pair_right ..) (known.comp_left _)) uniform
  have separate : Independent (V + T) K := (hP.independent_pair fresh).symm.mono
    (fun _ _ eq => congr($(known (congrArg Prod.fst eq)) + boxRep ω ($eq).2.1)) .rfl
  have box : IsBoxPair ω q B k (V + T) (boxRep ω ∘ K) :=
    { uniformMod_left := ⟨separate.left, flat, separate.comp ..⟩
      nearBox_left := by simpa [add_comm] using (nearBox_boxRep ω _).add short
      uniformMod_right := uniformMod_boxRep ω hP.fst separate.symm
      nearBox_right := nearBox_boxRep ω K
      independent := separate.comp id _
      one_le
      mul_le }
  have zero (u : φ.ker) : φ u = 0 := u.2
  exact ⟨T, _, _, _, box, by simp [funext_iff, T, zero], hP, fresh,
    by simp +contextual [FactorsThrough, T]⟩

namespace IsBoxPair

variable (box : IsBoxPair ω q B k X Y)
include box

theorem uniformMod_add_smul (s : R) : UniformMod ω (q ^ 4) (X + s • Y) Y :=
  box.uniformMod_left.add (.comp_left .rfl (s * ·))

theorem fillsBox_add_smul {s : R} (short : CoordLE ω (s • Y) (B * q ^ 3)) :
    FillsBox ω (q ^ 4) k (X + s • Y) := by
  refine ⟨(box.uniformMod_add_smul s).unconditional, _, box.nearBox_left.add short, ?_⟩
  grw [pow_succ' q 3, Nat.cast_mul q, ← box.mul_le, ← zero_le_one]
  exact le_of_eq (by push_cast; ring)

theorem fillsBox_add_sq_smul [NeZero q] : FillsBox ω (q ^ 5) k (X + (q ^ 2 : R) • Y) := by
  let π := (coordMod ω (q ^ 5)).comp (.coprod (.id R) (.mulLeft (q ^ 2 : R)))
  have flat : Uniform (π ∘ pair X Y) := by
    refine box.uniformMod_left.uniform_comp_pair box.uniformMod_right
      (fun z => ⟨(boxRep ω z, 0), ?_⟩) (fun x => ⟨-(q ^ 2 * x), ?_⟩) fun y => ?_
    all_goals simp [π, coordMod_eq_zero_iff, ← mul_assoc, ← pow_add]
  have near : NearBox ω (q ^ 5) (X + (q ^ 2 : R) • Y) (q ^ 4 + B * q ^ 3) := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, add_comm, pow_add q 2 3, ← zero_add (q ^ 4 + _)]
    exact (box.nearBox_right.nsmul _).add box.nearBox_left.coordLE
  have far : q ^ 4 + B * q ^ 3 ≤ (2 * B + 1) * q ^ 4 := by
    grw [Nat.pow_le_pow_right (NeZero.pos q) (Nat.le_succ 3), ← Nat.le_mul_of_pos_left B two_pos]
    exact le_of_eq (by ring)
  refine ⟨⟨(box.uniformMod_add_smul _).isLocal, flat, flat.isLocal.independent_unit⟩, _, near, ?_⟩
  grw [far, pow_succ' q 4, Nat.cast_mul q, ← box.mul_le]
  simp [mul_assoc]

end IsBoxPair

variable {p : ℕ} (hp : 1 < p)
include hp

theorem eventually_pow_mul_le_pow (e c : ℕ) : ∀ᶠ i : ℕ in atTop, i ^ e * (c + 1) ≤ p ^ i := by
  have small : ∀ᶠ i : ℕ in atTop, (i : ℝ) ^ e / p ^ i ≤ 1 / (c + 1) :=
    (tendsto_pow_const_div_const_pow_of_one_lt e (mod_cast hp)).eventually_le_const (by positivity)
  filter_upwards [small] with i le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at le
  exact_mod_cast le

variable (ω B) in
theorem eventually_taylorNormLoss_mul_le {F κ : Type} [Field F] [NumberField F] [Fintype κ]
    [DecidableEq κ] (A : FiltrationCone F) (C : SplittingHoms F R κ) {a c : κ → DigitProfile}
    (compact : ∀ x, (Sum.elim a c x).IsCompactlySupported) : ∀ᶠ i : ℕ in atTop,
    ∀ {k X Y}, IsBoxPair ω (p ^ i) B k X Y →
      A.taylorNormLoss (linearPolynomialCoords κ) (Sum.elim a c) (concat (C.hom ∘ X) (C.hom ∘ Y)) *
        pencilNorm a c ≤ 1 / i ^ 8 := by
  obtain ⟨n, l, pos, l', inside⟩ := IsCompactlySupported.exists_forall_isSupportedIn compact
  obtain ⟨b, hb⟩ := A.exists_nearlyUniform_box (a := a) C ω pos (inside <| .inl ·)
  obtain ⟨b', hb'⟩ := A.exists_nearlyUniform_box (a := c) C ω pos (inside <| .inr ·)
  set d := Sum.elim a c
  filter_upwards [(tendsto_pow_atTop (n := 17) (by simp)).eventually (hb.and hb'),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (profileInner d d * (b' + b)),
    eventually_pow_mul_le_pow hp (17 * (4 * n + 4)) B] with i boxes small ratio k X Y box
  let η := (b' + b) / (i ^ 17 : ℕ)
  obtain ⟨_, K, g, hK, apart, rfl⟩ := box.independent.exists_eq_comp
  obtain ⟨_, T, f, joint, rfl⟩ := hK.exists_eq_comp_of_independent apart.symm
  let P := linearPolynomialCoords κ
  let w (t : _ × _) := Sum.elim (C.hom (f t.1)) (C.hom (g t.2))
  rw [pow_mul] at ratio
  set L := (i ^ 17) ^ (4 * n + 4)
  set q := p ^ i
  have : NeZero q := .of_pos (by positivity)
  have left : L * (1 + B * q ^ 3) ≤ q ^ 4 := calc
    _ ≤ L * (B + 1) * q ^ 3 := by nlinarith [Nat.le_mul_of_pos_right L (NeZero.pos (q ^ 3))]
    _ ≤ q ^ 4 := by grw [ratio, pow_succ' q 3]
  have right : L * 1 ≤ q ^ 3 := calc
    _ ≤ q := ratio.trans' (by gcongr; omega)
    _ ≤ q ^ 3 := Nat.le_self_pow three_ne_zero q
  have hidden (u : 𝓞 F) : ∀ᶠ j in stageUltrafilter F,
      (A.digitFiltrationModP j d).NearlyUniform (residuesAt j (P.chart u ∘ w)) η := by
    filter_upwards [boxes.1, boxes.2] with j top bottom
    let x := residuesAt j (C.hom ∘ f)
    let y := residuesAt j (C.hom ∘ g)
    have hX : (A.digitFiltrationModP j a).NearlyUniform x (b / (i ^ 17 : ℕ)) :=
      top joint.snd box.uniformMod_left.unconditional box.nearBox_left left
    have hY : (A.digitFiltrationModP j c).NearlyUniform y (b' / (i ^ 17 : ℕ)) :=
      bottom joint.fst box.uniformMod_right.unconditional box.nearBox_right right
    have sheared : residuesAt j (P.chart u ∘ w) =
        fun t => Sum.elim (x t.1 + (j.2.toZModPow j.1 u • y) t.2) (y t.2) := by
      simp [P, w, x, y, funext_iff]
    rw [sheared, SpectralMeasure.nearlyUniform_sumElim_iff]
    intro z first second
    calc ‖A.digitFiltrationModP j a‖ ^ 2 + ‖A.digitFiltrationModP j c‖ ^ 2
      _ ≤ ‖z‖ ^ 2 + (b' / (i ^ 17 : ℕ) + b / (i ^ 17 : ℕ)) :=
          (add_comm ..).trans_le (hX.norm_sq_add_le hY second first)
      _ = ‖z‖ ^ 2 + η := by rw [← add_div]
  have loss (u : 𝓞 F) : A.normLoss d (P.chart u ∘ w ∘ pair T K) ≤ η := by
    rw [← comp_assoc]
    refine le_of_tendsto (A.tendsto_normLoss compact joint.swap) ?_
    filter_upwards [hidden u] with j hj
    exact sub_le_iff_le_add'.2 (hj CenteredFamily.leAlong_joinAlong_left)
  calc A.taylorNormLoss P d (w ∘ pair T K) * √(profileInner d d)
    _ ≤ √(profileInner d d * (b' + b) / (i ^ 17 : ℕ)) := by
        grw [taylorNormLoss, ciSup_le (Real.sqrt_le_sqrt <| loss ·), mul_comm,
          ← Real.sqrt_mul (profileInner_nonneg ..), mul_div_assoc]
    _ ≤ √((1 / i ^ 8) ^ 2) := Real.sqrt_le_sqrt (by grw [small]; simp [field])
    _ = 1 / i ^ 8 := Real.sqrt_sq (by positivity)

end FiltrationCone
