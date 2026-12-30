import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetLanglandsSteinberg GeneralLinearForms.Main.Top

theorem irr_entry {k : Type} [Field k] {m : ℕ} {A : Matrix (Fin m) (Fin m) k} (h : Irreducible A.charpoly) (p : Fin m → Prop) {i j} (hi : p i) (hj : ¬p j) :
    ∃ a b, ¬p a ∧ p b ∧ A a b ≠ 0 := by
  by_contra hn
  push Not at hn
  have e : ∀ q : Fin m → Prop, toSquareBlockProp A.charmatrix q = (toSquareBlockProp A q).charmatrix := fun q => by
    ext1 a b; simp [toSquareBlockProp_def, charmatrix_apply, diagonal_apply, Subtype.ext_iff]
  have := twoBlockTriangular_det A.charmatrix p fun a ha b hb => by
    rw [charmatrix_apply_ne _ _ _ (by rintro rfl; exact ha hb), hn a b ha hb]; simp
  rw [e, e] at this
  have u : ∀ (q : Fin m → Prop) a, q a → ¬IsUnit (toSquareBlockProp A q).charpoly := fun q a ha hu => by
    have := natDegree_eq_zero_of_isUnit hu
    rw [charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff] at this
    exact this.elim ⟨a, ha⟩
  exact (h.isUnit_or_isUnit this).elim (u _ i hi) fun hu => u (¬p ·) j hj (by unfold charpoly; convert hu)

theorem spread {m : ℕ} {x : Fin m → ℝ} {c B : ℝ} (hc : ∀ i j, i ≤ j → x j ≤ x i + c)
    (h : ∀ (p : Fin m → Prop) i j, p i → ¬p j → ∃ a b, ¬p a ∧ p b ∧ x b - x a ≤ B) (i j) : x i - x j ≤ |c| + m * |B + 2 * c| := by
  have s : ∀ (d : ℕ) (j : Fin m), j.val = i.val + d → x i ≤ x j + d * |B + 2 * c| := fun d => by
    induction d with
    | zero => intro j hj; rw [show j = i from Fin.ext hj]; simp
    | succ d ih =>
      intro j hj
      obtain ⟨a, b, ha, hb, e⟩ := h (· < j) i j (by rw [Fin.lt_def]; omega) (lt_irrefl j)
      have h1 := ih ⟨i + d, by omega⟩ rfl
      have h2 := hc b ⟨i + d, by omega⟩ (by rw [Fin.lt_def] at hb; rw [Fin.le_def]; dsimp only; omega)
      have h3 := hc j a (not_lt.1 ha)
      push_cast
      linarith [le_abs_self (B + 2 * c)]
  have p := abs_nonneg (B + 2 * c)
  rcases le_total i j with hij | hij
  · have := s (j - i) j (by omega)
    have q : ((j - i : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (by omega)
    nlinarith [abs_nonneg c]
  · have := hc j i hij
    have : 0 ≤ m * |B + 2 * c| := by positivity
    linarith [le_abs_self c]

variable (k : Type) [Field k] [NumberField k]
theorem exists_ln_le_of_isCompact {L : Set (Ad k)} (hL : IsCompact L) : ∃ B, ∀ a : (Ad k)ˣ, a.val ∈ L → ln a ≤ B := by
  have A := adelic_analysis_basis_statement k
  have l := adelic_analysis_logarithm_statement k
  refine hL.induction_on (p := fun L => ∃ B, ∀ a : (Ad k)ˣ, a.val ∈ L → ln a ≤ B) ⟨0, by simp⟩ (fun s t h ⟨B, hB⟩ => ⟨B, fun a ha => hB a (h ha)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun a ha => ha.elim (fun h => le_max_of_le_left (hB a h)) fun h => le_max_of_le_right (hB' a h)⟩) fun x _ => ?_
  obtain ⟨N, hN, hx⟩ := A.den x
  have c : Continuous fun y : Ad k => (N : Ad k) * y := by fun_prop
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem ((isOpen_lt (A.cont.1.comp c).norm continuous_const).mem_nhds (lt_add_one ‖pinf ((N : Ad k) * x)‖))
    ((A.opn.2.preimage c).mem_nhds hx)), Module.finrank ℚ k * Real.log (‖pinf ((N : Ad k) * x)‖ + 1), fun a ha => ?_⟩
  have := l.le (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 N (Nat.cast_ne_zero.2 hN)) * a) (‖pinf ((N : Ad k) * x)‖ + 1) ⟨le_of_lt (by simpa using ha.1), by simpa using ha.2⟩
  rwa [l.mul, l.rat, zero_add] at this

theorem s_finite [AdeleTopologyProperties k] : St_finite k := by
  intro m hm Ω hΩ
  have N := s_nu k (iwahori_eisenstein_cosets k) m hm ∅
  have l := adelic_analysis_logarithm_statement k
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k m).lnd
  obtain ⟨K, c, hK, sie⟩ := s_Rk_siegelSetReduction k m
  have cz := N.zz.2.2.1
  have hK' := (hK.prod hΩ).image (f := fun y => y.1 * (y.2 * (realScalarOfLogDet k m (lnd y.2))⁻¹) * y.1⁻¹) (by fun_prop)
  obtain ⟨B, hB⟩ := exists_ln_le_of_isCompact k (isCompact_iUnion fun p : Fin m × Fin m => hK'.image (f := fun y : G k m => y.val p.1 p.2) (by fun_prop))
  obtain ⟨C, r, cnt⟩ := s_converseTheoremPreliminaries_St_cnt k m _ hK'
  refine ⟨⌈C * Real.exp (r * (|c| + m * |B + 2 * c|))⌉₊, fun g => ?_⟩
  obtain ⟨δ, x, hx, hκ⟩ := sie g
  set t : G k m := dg fun i => zr k (x i) with ht
  have key : ∀ γ s, g⁻¹ * rat γ * g * realScalarOfLogDet k m s ∈ Ω → t⁻¹ * rat (δ * γ * δ⁻¹) * t ∈
      (fun y : G k m × G k m => y.1 * (y.2 * (realScalarOfLogDet k m (lnd y.2))⁻¹) * y.1⁻¹) '' K ×ˢ Ω := fun γ s h => by
    refine ⟨(_, _), ⟨hκ, h⟩, ?_⟩
    have e : lnd g⁻¹ + lnd g = 0 := by rw [← al, inv_mul_cancel, ← map_one rat, rl]
    have : lnd (g⁻¹ * rat γ * g * realScalarOfLogDet k m s) = s := by rw [al, al, al, rl, N.zz.1]; linarith
    simp only [this]; simp [mul_assoc]
  rcases Set.eq_empty_or_nonempty {γ : GL (Fin m) k | Irreducible γ.val.charpoly ∧ ∃ t, g⁻¹ * rat γ * g * realScalarOfLogDet k m t ∈ Ω} with h | ⟨γ, hγ, s, hs⟩
  · simp [h]
  obtain ⟨F, hF, mem⟩ := cnt x _ (by positivity) (spread (B := B) hx fun p i j hi hj => by
    obtain ⟨a, b, ha, hb, e⟩ := irr_entry (A := (δ * γ * δ⁻¹).val) (by rwa [Units.val_mul, Units.val_mul, charpoly_mul_comm, Units.inv_mul_cancel_left]) p hi hj
    have := hB ((zr k (x a))⁻¹ * Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ e) * zr k (x b)) (Set.mem_iUnion.2 ⟨(a, b), _, key γ s hs, by
      change (diagonal _ * _ * diagonal _ : Matrix _ _ _) a b = _
      rw [mul_diagonal, diagonal_mul]; rfl⟩)
    have z := l.mul (zr k (x a))⁻¹ (zr k (x a))
    rw [inv_mul_cancel, ← map_one (Units.map (algebraMap k (Ad k)).toMonoidHom), l.rat, (l.zr _).1] at z
    rw [l.mul, l.mul, l.rat, (l.zr _).1] at this
    exact ⟨a, b, ha, hb, by linarith⟩)
  refine le_trans (Set.encard_le_encard_of_injOn (f := fun γ => δ * γ * δ⁻¹) (t := F) (fun γ h => h.2.elim fun s hs => mem _ (key γ s hs)) fun a _ b _ h => by simpa using h) ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, ← Nat.cast_le (α := ℝ)]
  exact hF.trans (Nat.le_ceil _)

end GeneralLinearForms.TwistedTrace
