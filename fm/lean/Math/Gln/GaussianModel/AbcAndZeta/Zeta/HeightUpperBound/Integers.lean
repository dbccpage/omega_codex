import Gln.ForMathlib.Polynomial.ProjectiveLine.HermiteTrace
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Jets
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
open ParabolicBundle DigitProfile
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L]

variable (L) in
theorem exists_injective_embedding (N : ℕ) :
    ∃ α : 𝓞 L, (Injective fun σ : L →+* ℂ => σ α) ∧ ↑(α : L) ∉ range (natMarkedPoints L N) := by
  obtain ⟨x, primitive⟩ := Field.exists_primitive_element ℚ L
  have apart : Injective fun σ : L →+* ℂ => σ x :=
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) x).1
      primitive).comp (RingHom.equivRatAlgHom L ℂ).injective
  obtain ⟨c, ne, integral⟩ : ∃ c : ℤ, c ≠ 0 ∧ IsIntegral ℤ (c • x) :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (.of_finite ..)).exists_integral_multiple
  have shifts : Injective fun k : ℕ => ((c • x + k : L) : OnePoint L) := fun _ _ => by simp
  obtain ⟨_, ⟨k, rfl⟩, off⟩ :=
    (infinite_range_of_injective shifts).exists_notMem_finite (finite_range (natMarkedPoints L N))
  exact ⟨⟨_, integral.add (isIntegral_natCast k)⟩,
    fun σ τ eq => apart (by simpa [ne] using eq), off⟩

variable {X : FiltrationCone L} {β : Type} [Fintype β] [DecidableEq β] {S : HeightBoundParameters L}
    {C : ℝ≥0}

theorem HeightBoundParameters.HeightLEMainTerm.of_jet {α : 𝓞 L} {m r : ℕ}
    {σ : ℕ → DigitProfile} {q ρ : ℝ}
    (h : S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2)
      (shortVectors ρ (jet (.some α))))
    (hα : Injective fun τ : L →+* ℂ => τ α) (anti : Antitone σ) (zero : σ m = 0) (nonneg : 0 ≤ q)
    (degree_le : Module.finrank ℚ L * m ≤ r + 1)
    (room : (4 * max 1 (house (α : L))) ^ (Module.finrank ℚ L * m) * q ≤ ρ) :
    S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2) (houseBall q) := by
  refine ⟨h.le_support, fun V small detached => ?_⟩
  have le : m ≤ r + 1 := (Nat.le_mul_of_pos_left m Module.finrank_pos).trans degree_le
  let low : β × Fin m ↪ β × Fin (r + 1) := .prodMap (.refl β) (Fin.castLEEmb le)
  have off (k) (hk : k ∉ range low) : σ k.2 = 0 := by
    have large : m ≤ k.2 := not_lt.1 fun lt => hk ⟨(k.1, ⟨k.2, lt⟩), rfl⟩
    exact le_antisymm ((anti large).trans_eq zero) zero_le
  obtain ⟨T, det_ne, triangular, interpolate⟩ :=
    exists_bounded_hermite_interpolation hα (le_max_left 1 _) (le_max_right ..) (m := m)
  choose! Z short jets using interpolate q nonneg
  let J (x : β × Fin (r + 1) → 𝓞 L) :=
    jet (.some α) (piIntCastHom (β × Fin (r + 1)) L fun k => Z (x <| low ⟨k.1, ·⟩) k.2)
  have isLocal : IsLocal (J ∘ V) := detached.isLocal.comp J
  have J_eq (o) (i : β) (k : Fin m) :
      J (V o) (low (i, k)) = T.mulVec (fun l => V o (low (i, l))) k :=
    ((SpectralMeasure.stdPolynomialCoords β r).chart_coord ..).trans
      (congrFun (jets _ (fun l => small o (low (i, l))) _ degree_le) k)
  let B := (1 : Matrix β β (𝓞 L)).kronecker T
  have graded (k l) (ne : B.toLin'.toMatrix' k l ≠ 0) : σ k.2 ≤ σ l.2 :=
    anti (triangular _ _ fun zero => ne (by simp [B, zero]))
  have same := calc X.digitPoint (fun k => σ k.2) (J ∘ V)
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => J (V o) ∘ low :=
        (X.digitPoint_comp low isLocal off).symm
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => B.toLin' (V o ∘ low) :=
        congrArg _ <| funext₂ fun o k => (J_eq o k.1 k.2).trans <| by
          simp [B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => V o ∘ low :=
        X.digitPoint_linearMap (detached.isLocal.comp (· ∘ low))
          (by simp [B, Matrix.det_kronecker, det_ne]) graded
    _ = digitPoint (fun k => σ k.2) V := X.digitPoint_comp low detached.isLocal off
  have mem (o) : J (V o) ∈ shortVectors ρ (jet (.some α)) :=
    ⟨_, fun k => (short _ (fun _ => small o _) k.2).trans room, rfl⟩
  have full : HasFullNorm X (fun k => σ k.2) (J ∘ V) := detached.of_digitPoint_eq isLocal same
  rw [← same]
  exact h.nearHeightLEOn (J ∘ V) mem full

theorem HeightBoundParameters.HeightLEMainTerm.of_low_orders [Nonempty β] {e n : ℕ}
    {σ : ℕ → DigitProfile} {w : DigitProfile} {q : ℝ}
    (h : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ k.2)
      (houseBall (q + S.cubeSide 2)))
    (pos : 0 < n) (indicator : ∀ j μ, w j μ = 0 ∨ w j μ = 1)
    (inside : ∀ l j μ, w j μ = 0 → σ l j μ = 0) (low : ∀ l < n, w ≤ σ l) :
    S.HeightLEMainTerm X (3 * ((e + 1) * C) + 1) (fun _ : β × Fin (e * n + 1) => w)
      (houseBall q) := by
  let start (i : ℕ) := Fin.ofNat (e * n + 1) (i * n)
  have shifted (i) : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ (k.2 - start i).1)
      (houseBall (q + S.cubeSide 2)) :=
    let move := Equiv.prodCongr (.refl β) (.addRight (start i))
    h.of_comp move.toEmbedding (eq := by simp [move])
      (off := fun k off => absurd (move.surjective k) off) (maps := fun _ small _ => small _)
  have cover (l : Fin (e * n + 1)) : ∃ i < e + 1, (l - start i).1 < n := by
    obtain ⟨i, left, right⟩ : ∃ i, i * n ≤ l ∧ l < i * n + n :=
      ⟨l / n, Nat.div_mul_le_self .., Nat.lt_div_mul_add pos⟩
    have start_eq : (start i).1 = i * n := Nat.mod_eq_of_lt (by omega)
    refine ⟨i, by nlinarith [l.2], ?_⟩
    rw [Fin.sub_val_of_le (by omega)]
    omega
  exact_mod_cast heightLEMainTerm_of_cover (fun i _ => shifted i) (fun _ => indicator)
    (fun _ _ _ => inside _) fun k j μ one =>
      (cover k.2).imp fun i => .imp_right fun lt => one.ge.trans (low _ lt j μ)

theorem HeightBoundParameters.pow_mul_cubeSide_le {K : ℝ} (one_le : 1 ≤ K) (le_Q : 4 * K ≤ S.Q) :
    K ^ S.n * (3 * S.cubeSide 2) ≤ S.cubeSide 3 - S.cubeSide 2 := by
  have factor := calc K ^ S.n * 3 + 1
    _ ≤ 4 * K ^ S.n := by linarith [one_le_pow₀ (n := S.n) one_le]
    _ ≤ (4 * K) ^ S.n := by grw [mul_pow, ← le_self_pow₀ (by norm_num) S.n_pos.ne' (a := (4 : ℝ))]
    _ ≤ S.Q ^ S.n := by grw [le_Q]
  have side_eq : (S.cubeSide 3 : ℝ) = S.Q ^ S.n * S.cubeSide 2 := by push_cast; ring
  rw [side_eq]
  linear_combination (S.cubeSide 2 : ℝ) * factor

variable (X)

theorem exists_heightLEMainTerm_houseBall (A : ℝ≥0) : ∃ (e : ℕ) (C : ℝ≥0),
    ∀ S : HeightBoundParameters L, C ≤ S.Q →
      ∀ {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {w : DigitProfile} {c : ℝ≥0},
      c ∈ Ioc 0 S.upperEnd → (∀ j μ, w j μ = 0 ∨ w j μ = 1) → w.IsSupportedIn S.n c (2 * c) →
      (∀ i k, S.HeightLEMainTerm X A (fun _ : β × Fin (i + 1) => w.take k)
        (shortVectors (S.cubeSide 4) 1)) →
      S.HeightLEMainTerm X C (fun _ : β × Fin (e * S.n + 1) => w)
        (houseBall (S.cubeSide 2 + S.cubeSide 2)) := by
  let e := Module.finrank ℚ L * 6
  obtain ⟨α, hα, off⟩ := exists_injective_embedding L 3
  obtain ⟨B, on_jets⟩ := exists_heightLEMainTerm_descending X off e A
  let K := (4 * max 1 (house (α : L))) ^ e
  have one_le : 1 ≤ K := one_le_pow₀ (by linarith [le_max_left 1 (house (α : L))])
  obtain ⟨C, jets_le, K_le, B_le⟩ :
      ∃ C : ℝ≥0, 6 ^ (e + 1) ≤ C ∧ (4 * K).toNNReal ≤ C ∧ 3 * ((e + 1) * B) + 1 ≤ C :=
    ⟨_ ⊔ (_ ⊔ _), le_sup_left, sup_le_iff.1 le_sup_right⟩
  refine ⟨e, C, fun S le_Q β _ _ _ w c hc indicator inside on_cube => ?_⟩
  let κ := β × Fin (e * S.n + 1)
  let q : ℝ := S.cubeSide 2
  let σ (l : ℕ) := (S.n : ℝ≥0)⁻¹ • w.descending 3 (6 * S.n - l)
  have anti : Antitone σ := fun _ _ _ j μ =>
    mul_le_mul_right (monotone_descending (by omega) j μ) _
  have zero : σ (6 * S.n) = 0 := by
    ext
    simp [σ, descending_apply]
  have jets : S.HeightLEMainTerm X B (fun k : κ => σ k.2)
      (shortVectors (S.cubeSide 3 - q) (jet (.some α))) :=
    on_jets (mod_cast jets_le.trans le_Q) hc indicator inside on_cube
  have falling : S.HeightLEMainTerm X B (fun k : κ => σ k.2) (houseBall (q + q + q)) := by
    refine jets.of_jet hα anti zero (by positivity) (by simp [e, mul_assoc]) ?_
    rw [← mul_assoc _ 6, pow_mul, show q + q + q = 3 * q by ring]
    exact S.pow_mul_cubeSide_le one_le (Real.toNNReal_le_iff_le_coe.1 (K_le.trans le_Q))
  have low (l) (lt : l < S.n) : w ≤ σ l := le_def.2 fun j μ => by
    obtain zero | one := indicator j μ
    · simp [zero]
    have j_lt : j < S.n := (inside (one.trans_ne one_ne_zero)).1
    have large : S.n ≤ 6 * S.n - l - 3 * j := by omega
    simpa [σ, descending_apply, one, one_le_inv_mul₀, S.n_pos, -Nat.cast_tsub] using large
  exact (falling.of_low_orders S.n_pos indicator (by simp +contextual [σ, descending_apply])
    low).mono B_le

end HeightUpperBound
