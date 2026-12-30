import Gln.GaussianModel.AbcAndZeta.Lift.FibreHeight.Limit
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.IsolatedDigitPoint
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Interpolation
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.TruncatedDigitProfiles
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
  ModP.DigitProfile
open ParabolicBundle SpectralMeasure
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace HeightUpperBound

theorem abs_jet_le {β : Type} {M : ℕ} {R : ℝ} {A : β × Fin (M + 1) → ℤ} (le : ∀ t, |(A t : ℝ)| ≤ R)
    (v t) : |(jet (natMarkedPoints ℤ 3 v) A t : ℝ)| ≤ 6 ^ (M + 1) * R := by
  obtain ⟨k, l⟩ := t
  have nonneg : 0 ≤ R := (abs_nonneg _).trans (le (k, l))
  have geometric : ∑ m : Fin (M + 1), (6 : ℝ) ^ (m : ℕ) ≤ 6 ^ (M + 1) := by
    rw [Fin.sum_univ_eq_sum_range fun m => (6 : ℝ) ^ m]
    exact mod_cast (Nat.geomSum_lt (by norm_num) fun _ => Finset.mem_range.1).le
  match v with
  | none =>
    change |(jet (.infty : OnePoint ℤ) A (k, l) : ℝ)| ≤ _
    grw [PolynomialCoords.chart_infty, Function.comp, le, ← one_le_pow₀ (by norm_num), one_mul]
  | some i =>
    change |(jet (.some (i : ℕ) : OnePoint ℤ) A (k, l) : ℝ)| ≤ _
    have term (m : Fin (M + 1)) := calc |(m.1.choose l * (i : ℕ) ^ (m - l : ℕ) * A (k, m) : ℝ)|
      _ = m.1.choose l * (i : ℕ) ^ (m - l : ℕ) * |(A (k, m) : ℝ)| := by simp [abs_mul]
      _ ≤ 2 ^ m.1 * 3 ^ m.1 * R := by
          grw [Nat.choose_le_two_pow, le, i.2, Nat.sub_le] <;> norm_num
      _ = 6 ^ m.1 * R := by norm_num [← mul_pow]
    push_cast [jet_coe_apply]
    grw [← geometric, Finset.sum_mul, Finset.abs_sum_le_sum_abs]
    exact Finset.sum_le_sum fun m _ => term m

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {β : Type} [Fintype β]
  {S : HeightBoundParameters L} {s : 𝓞 L} {M : ℕ} {C : ℝ≥0} {w : DigitProfile}

omit [Fintype β] in
theorem jet_cubePoint_mem_shortVectors {e : ℕ} (le_Q : 6 ^ (e + 1) ≤ (S.Q : ℝ)) (v u) :
    jet (natMarkedPoints (𝓞 L) 3 v) (S.cubePoint (β × Fin (e * S.n + 1)) 3 u) ∈
      shortVectors (S.cubeSide 4) 1 := by
  have room := calc (6 ^ (e * S.n + 1) * S.cubeSide 3 : ℝ)
    _ ≤ 6 ^ ((e + 1) * S.n) * S.cubeSide 3 := by
        grw [show e * S.n + 1 ≤ (e + 1) * S.n by linarith [S.n_pos]]
        norm_num
    _ ≤ S.Q ^ S.n * S.cubeSide 3 := by grw [pow_mul, le_Q]
    _ = S.cubeSide 4 := by push_cast; ring
  refine ⟨jet (natMarkedPoints ℤ 3 v) (leastResidue u),
    fun t => (abs_jet_le (abs_leastResidue_le u) v t).trans room, ?_⟩
  rw [← map_natMarkedPoints (Int.castRingHom (𝓞 L))]
  exact PolynomialCoords.map_chart _ _ (Int.castRingHom (𝓞 L)) _

open HeightBoundParameters in
variable (X) in
theorem exists_heightLEMainTerm_interpolation (off : ↑(s : L) ∉ range (natMarkedPoints L 3))
    (A : ℝ≥0) :
    ∃ A' : ℝ≥0, ∀ {S : HeightBoundParameters L} {e : ℕ} {f : ℝ≥0}, 6 ^ (e + 1) ≤ (S.Q : ℝ) →
      f ≤ S.upperEnd * S.n → ∀ {β : Type} [Fintype β] [DecidableEq β] {a ω},
      letI P := stdPolynomialCoords β (e * S.n)
      letI u := P.flagProfile fun _ => ω
      P.IsCoveredByFlag a ω → S.HeightLEMainTerm X (f * A) a (shortVectors (S.cubeSide 4) 1) →
      S.HeightLEMainTerm X (f * A) u (shortVectors (S.cubeSide 4) 1) →
      S.HeightLEMainTerm X (f * A') (u ∘ P.rev + (3 : ℝ≥0) • a)
        (shortVectors (S.cubeSide 3) (jet (.some s))) := by
  obtain ⟨H, le_H⟩ := Finite.exists_le fun v : Option (Option (Fin 3)) =>
    1 + ‖(v.elim (.some s) (natMarkedPoints (𝓞 L) 3)).elim 0 id‖₊
  let b := 4 * (5 ^ 2 + 3) * (2 * H) * 4 ^ 2
  have height {z : _ → X} {ν} (short : ∀ v, ‖z v‖ ≤ ν) (M) :
      lipschitzHeight M 0 (harderNarasimhanFibre (natMarkedPoints L 3) z (s : L)) ≤
        ∑ v, lipschitzHeight M 0 (z v) + b * ν ^ 2 := by
    have nonneg := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => EuclideanCone.norm_nonneg (z v)
    calc _ ≤ ∑ v, lipschitzHeight M 0 (z v) + 4 * ((Fintype.card (Option (Fin 3)) + 1) ^ 2 + 3) *
            Real.log (2 * H) * (∑ v, ‖z v‖) ^ 2 :=
          lipschitzHeight_harderNarasimhanFibre_le (fun v => (map_natMarkedPoints _ v).symm) off
            (le_self_add.trans (le_H none)) (le_add_self.trans <| le_H ·) ..
      _ ≤ _ := by
          grw [Real.log_le_self (by positivity), short]
          norm_num [b, mul_pow, mul_assoc]
  refine ⟨2 * (A * (4 + b * A)), ?_⟩
  intro S e f le_Q f_le β _ _ a ω covered member flag
  let κ := β × Fin (e * S.n + 1)
  set P := stdPolynomialCoords β (e * S.n)
  set u := P.flagProfile fun _ => ω
  set p := u ∘ P.rev + (3 : ℝ≥0) • a
  rw [mul_left_comm, ← mul_assoc f]
  set C := f * A
  have le (x) : p x ≤ (C * (4 + b * A)) • S.supportWindow := by
    calc p x = u (P.rev x) + (3 : ℝ≥0) • a x := rfl
      _ ≤ (C + 3 * C) • S.supportWindow := by
          grw [flag.le_support, member.le_support, smul_smul, add_smul]
      _ ≤ _ := smul_le_smul_of_nonneg_right (by linarith [zero_le (a := C * (b * A))]) zero_le
  have hD := uniform_uniformVariable (S.Cube κ 3)
  let W := S.cubePoint κ 3 ∘ uniformVariable _
  suffices S.HeightLEUpToLoss κ _ (X.digitPoint p (P.randomTaylorCoeffs W s))
      (S.heightMainTerm p) from
    heightLEMainTerm_of_cube le (by rwa [digitFamily_apply hD])
  have full : X.HasFullNorm (fun _ => S.supportWindow) W :=
    (S.hasIsometricDigits_supportWindow_cubePoint X 3).hasFullNorm hD
  let y (v : Option (Fin 3)) := v.elim u fun _ => a
  let z (v) := X.digitPoint (y v) (P.randomTaylorCoeffs W (natMarkedPoints _ 3 v))
  have fibre_eq : harderNarasimhanFibre (natMarkedPoints L 3) z (s : L) =
      X.digitPoint p (P.randomTaylorCoeffs W s) :=
    full.harderNarasimhanFibre_eq_digitPoint member.le_support flag.le_support covered off
  have priced : ∀ v, S.HeightLEMainTerm X C (y v) _ := Option.rec flag fun _ => member
  have at_node (v) : X.HasFullNorm (y v) (P.randomTaylorCoeffs W (natMarkedPoints _ 3 v)) :=
    full.randomTaylorCoeffs (priced v).le_support _
  have bound (v) : S.HeightLEUpToLoss κ C (z v) (S.heightMainTerm (y v)) :=
    (priced v).nearHeightLEOn _ (fun _ => jet_cubePoint_mem_shortVectors le_Q v _) (at_node v)
  let E := S.heightErrorTerm κ
  have loss_nonneg : 0 ≤ E := S.heightErrorTerm_nonneg κ
  have short (v) : ‖z v‖ ≤ √(A * C * E) := by
    refine Real.le_sqrt_of_sq_le (le_of_mul_le_mul_left (a := (S.upperEnd * S.n : ℝ)) ?_
      (by positivity [S.ϖ_pos, S.n_pos]))
    calc S.upperEnd * S.n * ‖z v‖ ^ 2 ≤ (f * A : ℝ≥0) * C * E := by
          grw [(at_node v).norm_sq_eq, (priced v).mul_profileInner_le, sq]
      _ ≤ (S.upperEnd * S.n * A : ℝ≥0) * C * E := by gcongr
      _ = S.upperEnd * S.n * (A * C * E) := by
          push_cast
          ring
  have distance : ∑ _ : Option (Fin 3), C * S.errorUnit κ ≤ C * (4 + b * A) * S.errorUnit κ := by
    have nonneg := S.errorUnit_nonneg κ
    grw [← le_add_of_nonneg_right (b := (b * A : ℝ)) (by positivity)]
    simp [mul_assoc, mul_left_comm]
  have reversed : S.heightMainTerm (u ∘ P.rev) = S.heightMainTerm u :=
    congrArg (Real.log S.Q * ·) (Equiv.sum_comp P.rev fun x => logInner _ (u x))
  have total : ∑ v, (S.heightMainTerm (y v) + C * E) + b * √(A * C * E) ^ 2 =
      S.heightMainTerm p + C * (4 + b * A) * E := by
    rw [Real.sq_sqrt (by positivity)]
    simp [p, y, heightMainTerm_add, heightMainTerm_smul, reversed]
    ring
  rw [← fibre_eq]
  refine NearHeightLE.mono (fun M => ?_) distance total.le
  calc lipschitzHeight M 0 (harderNarasimhanFibre (natMarkedPoints L 3) z (s : L))
    _ ≤ ∑ v, lipschitzHeight M 0 (z v) + b * √(A * C * E) ^ 2 := height short M
    _ ≤ ∑ v, (S.heightMainTerm (y v) + C * E + M * (C * S.errorUnit κ)) +
          b * √(A * C * E) ^ 2 := by grw [bound _ M]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_right_comm]

variable {n : ℕ} {c : ℝ≥0}

theorem heightLEMainTerm_flag_and_descending {ρ : ℝ} (inside : ∀ j μ, w j μ ≠ 0 → j < n) (priced : ∀ i k,
      S.HeightLEMainTerm X C (fun _ : β × Fin (i + 1) => w.take k) (shortVectors ρ 1)) (r : ℕ) :
    S.HeightLEMainTerm X (M * C) (fun t : β × Fin (M + 1) => (t.2.rev : ℝ≥0) • w)
      (shortVectors ρ 1) ∧ S.HeightLEMainTerm X (r * C)
        (fun t : β × Fin (M + 1) => w.descending 1 (r - t.2)) (shortVectors ρ 1) := by
  let HasBound (C : ℝ≥0) (a : β × Fin (M + 1) → DigitProfile) :=
    S.HeightLEMainTerm X C a (shortVectors ρ 1)
  have rectangle (i k : ℕ) : HasBound C fun t => if t.2 ≤ i then w.take k else 0 := by
    let low : β × Fin (min i M + 1) ↪ β × Fin (M + 1) :=
      .prodMap (.refl β) (Fin.castLEEmb (by omega))
    have le_of_low (t) : (low t).2 ≤ i := t.2.is_le.trans (min_le_left ..)
    have low_of_le (t : β × Fin (M + 1)) (le : t.2 ≤ i) : t ∈ range low :=
      ⟨(t.1, ⟨t.2, by omega⟩), rfl⟩
    exact (priced (min i M) k).of_comp low (fun t => (if_pos (le_of_low t)).symm)
      (fun t off => if_neg (mt (low_of_le t) off)) (comp_mem_shortVectors _)
  have stairs (r : ℕ) (k : ℕ → ℕ) : HasBound (r * C) fun t => ∑ i ∈ .Ico t.2.1 r, w.take (k i) := by
    have orders (l) : {i ∈ Finset.range r | l ≤ i} = .Ico l r := by grind
    simpa [Finset.sum_fn, ← Finset.sum_filter, orders] using!
      HeightBoundParameters.HeightLEMainTerm.sum (I := .range r) fun i _ => rectangle i (k i)
  have top : w.take n = w := by
    ext j μ : 2
    grind [take_apply]
  have ramp_eq (l) : ∑ i ∈ .Ico l r, w.take (r - i) = w.descending 1 (r - l) := by
    ext j μ : 2
    have count : {i ∈ Finset.Ico l r | j < r - i} = .Ico l (r - j) := by grind
    simp [descending_apply, DigitProfile.sum_apply, take_apply, Finset.sum_ite, count,
      Nat.sub_right_comm]
  have flag_eq (l : Fin (M + 1)) : ∑ _ ∈ .Ico l.1 M, w.take n = (l.rev : ℝ≥0) • w := by
    simp [top, ← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact ⟨by simpa only [flag_eq] using! stairs M fun _ => n,
    by simpa only [ramp_eq] using! stairs r (r - ·)⟩

omit [Fintype β] in
theorem isCoveredByFlag_descending {r : ℕ} (indicator : ∀ j μ, w j μ = 0 ∨ w j μ = 1)
    (inside : w.IsSupportedIn n c (2 * c)) : (stdPolynomialCoords β M).IsCoveredByFlag
      (fun t => c • w.descending 1 (r - t.2)) ((2 * c) • w) where
  interlaced := fun (_, l) =>
    have shifted (j) : r - l - 1 * (j + 1) ≤ r - (l + 1) - 1 * j := by omega
    have unscaledFamily : Interlaced (w.descending 1 (r - l)) (w.descending 1 (r - (l + 1))) :=
      { le := monotone_descending (by omega)
        drop_le j μ := mul_le_mul' (mod_cast shifted j) (w.antitone j.le_succ μ) }
    unscaledFamily.smul c
  hasSmallGaps := fun (_, l) j μ pos => by
    change (c * ((r - l - 1 * j : ℕ) * w j μ) : ℝ) ≤ c * ((r - (l + 1) - 1 * j : ℕ) * w j μ) + μ
    obtain zero | one := indicator j μ
    · simpa [zero] using pos.le
    have falls : r - l - 1 * j ≤ r - (l + 1) - 1 * j + 1 := by omega
    obtain ⟨-, lt : c < μ, -⟩ := inside (one.trans_ne one_ne_zero)
    grw [one, falls, ← lt]
    simp [mul_add]
  le_step t j μ ne := by
    have ne : w j μ ≠ 0 := fun zero => ne (by simp [descending_apply, zero])
    simpa [(indicator j μ).resolve_left ne] using (inside ne).2.2

variable (X) in
theorem exists_heightLEMainTerm_descending (off : ↑(s : L) ∉ range (natMarkedPoints L 3)) (e : ℕ)
    (B : ℝ≥0) : ∃ C : ℝ≥0, ∀ {S : HeightBoundParameters L}, 6 ^ (e + 1) ≤ (S.Q : ℝ) →
      ∀ {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {w : DigitProfile} {c : ℝ≥0},
      c ∈ Ioc 0 S.upperEnd → (∀ j μ, w j μ = 0 ∨ w j μ = 1) → w.IsSupportedIn S.n c (2 * c) →
      (∀ i k, S.HeightLEMainTerm X B (fun _ : β × Fin (i + 1) => w.take k)
        (shortVectors (S.cubeSide 4) 1)) →
      S.HeightLEMainTerm X C
        (fun t : β × Fin (e * S.n + 1) => (S.n : ℝ≥0)⁻¹ • w.descending 3 (6 * S.n - t.2))
        (shortVectors (S.cubeSide 3 - S.cubeSide 2) (jet (.some s))) := by
  let A : ℝ≥0 := 2 * (e + 1) * B
  obtain ⟨A', interpolate⟩ := exists_heightLEMainTerm_interpolation X off A
  refine ⟨3 * A' + 1, ?_⟩
  intro S le_Q β _ _ _ w c ⟨c_pos, c_le⟩ indicator inside priced
  let M := e * S.n
  let κ := β × Fin (M + 1)
  let f := c * S.n
  let P := stdPolynomialCoords β M
  let a (t : κ) := c • w.descending 1 (M + 2 * S.n - t.2)
  let u := P.flagProfile fun _ => (2 * c) • w
  obtain ⟨flag, ramp⟩ :=
    heightLEMainTerm_flag_and_descending (M := M) (fun _ _ ne => (inside ne).1) priced (M + 2 * S.n)
  have at_finite : S.HeightLEMainTerm X (f * A) a (shortVectors (S.cubeSide 4) 1) :=
    (ramp.smul c).mono (by push_cast [f, A, M]; linarith [zero_le (a := c * S.n * e * B)])
  have at_infty : S.HeightLEMainTerm X (f * A) u (shortVectors (S.cubeSide 4) 1) := by
    rw [show u = (2 * c) • fun t : κ => (t.2.rev : ℝ≥0) • w from funext fun _ => smul_comm ..]
    exact (flag.smul _).mono (by push_cast [f, A, M]; linarith [zero_le (a := c * S.n * B)])
  let p := u ∘ P.rev + (3 : ℝ≥0) • a
  have sum : S.HeightLEMainTerm X (f * A') p (shortVectors (S.cubeSide 3) (jet (.some s))) :=
    interpolate le_Q (by grw [← c_le]) (isCoveredByFlag_descending indicator inside) at_finite
      at_infty
  have n_pos : (0 : ℝ≥0) < S.n := mod_cast S.n_pos
  have mean : S.HeightLEMainTerm X A' (f⁻¹ • p) (shortVectors (S.cubeSide 3) (jet (.some s))) :=
    (sum.smul f⁻¹).mono (inv_mul_cancel_left₀ (by positivity) _).le
  have room (v) (hv : v ∈ shortVectors (S.cubeSide 3 - S.cubeSide 2) (jet (.some s))) (E) :
      v + jet (.some s) (S.cubePoint κ 2 E) ∈ shortVectors (S.cubeSide 3) (jet (.some s)) := by
    obtain ⟨Z, short, rfl⟩ := hv
    refine ⟨Z + leastResidue E, fun k => ?_, by simp [κ]⟩
    grw [Pi.add_apply, Int.cast_add, abs_add_le, short k, abs_leastResidue_le, sub_add_cancel]
  suffices above : ∀ t, ((f⁻¹ • p) t).excessOver ((3 * e : ℝ≥0) • 1) =
      (S.n : ℝ≥0)⁻¹ • w.descending 3 (6 * S.n - t.2) by
    simpa only [above] using (mean.cut (3 * e) _ room).2
  intro t
  ext j μ : 2
  obtain zero | one := indicator j μ
  · simp [p, u, a, descending_apply, zero]
  let k := 2 * t.2 + 3 * (M + 2 * S.n - t.2 - j)
  have flag_eq : u (P.rev t) j μ = 2 * c * t.2 := by
    simp [u, P, one, -Fin.val_rev, mul_comm]
  have ramp_eq : a t j μ = c * (M + 2 * S.n - t.2 - j : ℕ) := by
    simp [a, descending_apply, one, -Nat.cast_tsub]
  have p_eq := calc p t j μ
    _ = u (P.rev t) j μ + 3 * a t j μ := by simp [p]
    _ = c * k := by
        simp only [flag_eq, ramp_eq, k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have lowered : k - 3 * M = 6 * S.n - t.2 - 3 * j := by
    have lt : j < S.n := (inside (one.trans_ne one_ne_zero)).1
    omega
  calc f⁻¹ * p t j μ - 3 * e * 1 = (S.n : ℝ≥0)⁻¹ * k - (S.n : ℝ≥0)⁻¹ * (3 * M : ℕ) := by
        congr 1 <;> push_cast [p_eq, M, f] <;> field
    _ = (S.n : ℝ≥0)⁻¹ * ((6 * S.n - t.2 - 3 * j : ℕ) * w j μ) := by
        rw [← mul_tsub, ← Nat.cast_tsub, lowered, one, mul_one]

end HeightUpperBound
