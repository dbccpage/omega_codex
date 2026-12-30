import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.SphericalAndToral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.PrincipalSeriesAveraging
set_option autoImplicit false
open Matrix LocalCorrespondence IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem le_mul {a b γ : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ γ) : a * b ≤ γ :=
  (mul_le_mul' ha hb).trans_eq (one_mul γ)

theorem mul_le' {a b γ : WithZero (Multiplicative ℤ)} (ha : a ≤ γ) (hb : b ≤ 1) : a * b ≤ γ :=
  (mul_le_mul' ha hb).trans_eq (mul_one γ)

abbrev EntriesValuationLe (γ : WithZero (Multiplicative ℤ)) (A : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ i j, Valued.v (A i j) ≤ γ

theorem EntriesValuationLe.entriesValuationLe_mul_right {γ} {A B : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe γ A) (hB : EntriesValuationLe 1 B) : EntriesValuationLe γ (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valued.v.map_sum_le fun k _ => by rw [map_mul]; exact mul_le' (hA i k) (hB k j)

theorem EntriesValuationLe.entriesValuationLe_mul_left {γ} {A B : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe 1 A) (hB : EntriesValuationLe γ B) : EntriesValuationLe γ (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valued.v.map_sum_le fun k _ => by rw [map_mul]; exact le_mul (hA i k) (hB k j)

theorem EntriesValuationLe.add {γ} {A B : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe γ A) (hB : EntriesValuationLe γ B) : EntriesValuationLe γ (A + B) := fun i j =>
  (Valued.v.map_add _ _).trans (max_le (hA i j) (hB i j))

theorem EntriesValuationLe.neg {γ} {A : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe γ A) : EntriesValuationLe γ (-A) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hA i j

theorem EntriesValuationLe.one : EntriesValuationLe 1 (1 : Matrix (Fin n) (Fin n) x.K) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · rw [map_one]
  · rw [map_zero]; exact zero_le

def CongruenceSubgroupOfDepth₂ (x : LocalCorrespondence.LF) (n : ℕ) (γ : WithZero (Multiplicative ℤ)) : Subgroup (x.G n) where
  carrier := {k | EntriesValuationLe 1 k.val ∧ EntriesValuationLe 1 k⁻¹.val ∧ EntriesValuationLe γ (k.val - 1)}
  one_mem' := ⟨by rw [Units.val_one]; exact EntriesValuationLe.one, by rw [inv_one, Units.val_one]; exact EntriesValuationLe.one,
    fun i j => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact ha.1.entriesValuationLe_mul_right hb.1,
    by rw [_root_.mul_inv_rev, Units.val_mul]; exact hb.2.1.entriesValuationLe_mul_right ha.2.1,
    by
      have e : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e]; exact (ha.2.2.entriesValuationLe_mul_right hb.1).add hb.2.2⟩
  inv_mem' := fun {a} ha => ⟨ha.2.1, by rw [inv_inv]; exact ha.1, by
    have e : a⁻¹.val - 1 = -(a⁻¹.val * (a.val - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e]; exact (ha.2.1.entriesValuationLe_mul_left ha.2.2).neg⟩

theorem mem_maximalCompact_iff_entriesValuationLe {g : x.G n} : g ∈ RamanujanSelberg.KO x.v n ↔ EntriesValuationLe 1 g.val ∧ EntriesValuationLe 1 g⁻¹.val := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((h⁻¹).val i j).2
  · rintro ⟨a, b⟩
    let A : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨g.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (a i j)⟩
    let B : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨(g⁻¹).val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (b i j)⟩
    have hA : A.map (x.v.adicCompletionIntegers x.F).subtype = g.val := rfl
    have hB : B.map (x.v.adicCompletionIntegers x.F).subtype = (g⁻¹).val := rfl
    have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) =>
        M.map (x.v.adicCompletionIntegers x.F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · show (A * B).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (B * A).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Kg_le_KO (γ) : CongruenceSubgroupOfDepth₂ x n γ ≤ RamanujanSelberg.KO x.v n := fun _ hk => mem_maximalCompact_iff_entriesValuationLe.2 ⟨hk.1, hk.2.1⟩

theorem KO_le_congruenceSubgroup_one : RamanujanSelberg.KO x.v n ≤ CongruenceSubgroupOfDepth₂ x n 1 := fun k hk =>
  ⟨(mem_maximalCompact_iff_entriesValuationLe.1 hk).1, (mem_maximalCompact_iff_entriesValuationLe.1 hk).2, (sub_eq_add_neg k.val 1).symm ▸ (mem_maximalCompact_iff_entriesValuationLe.1 hk).1.add EntriesValuationLe.one.neg⟩

theorem isOpen_ball {γ : WithZero (Multiplicative ℤ)} (hγ : ∃ b : x.K, b ≠ 0 ∧ Valued.v b = γ) :
    IsOpen {a : x.K | Valued.v a ≤ γ} := by
  obtain ⟨b, hb, rfl⟩ := hγ
  have h : IsOpen {a : x.K | Valued.v a ≤ 1} := Valued.isOpen_integer x.K
  convert h.preimage (continuous_id.div_const b) using 1
  ext a
  show Valued.v a ≤ Valued.v b ↔ Valued.v (a / b) ≤ 1
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]

theorem isOpen_Kg {γ : WithZero (Multiplicative ℤ)} (hγ : ∃ b : x.K, b ≠ 0 ∧ Valued.v b = γ) : IsOpen (CongruenceSubgroupOfDepth₂ x n γ : Set (x.G n)) := by
  have h1 : IsOpen {k : x.G n | EntriesValuationLe 1 k.val} := by
    simp only [EntriesValuationLe, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isOpen_ball ⟨1, one_ne_zero, map_one _⟩).preimage (Units.continuous_val.matrix_elem i j)
  have h2 : IsOpen {k : x.G n | EntriesValuationLe 1 k⁻¹.val} := h1.preimage continuous_inv
  have h3 : IsOpen {k : x.G n | EntriesValuationLe γ (k.val - 1)} := by
    simp only [EntriesValuationLe, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isOpen_ball hγ).preimage ((Units.continuous_val.sub continuous_const).matrix_elem i j)
  exact h1.inter (h2.inter h3)

theorem conj_mem_Kg (γ) {g : x.G n} (hg : g ∈ RamanujanSelberg.KO x.v n) {k : x.G n} (hk : k ∈ CongruenceSubgroupOfDepth₂ x n γ) : g * k * g⁻¹ ∈ CongruenceSubgroupOfDepth₂ x n γ := by
  have h := mul_mem (mul_mem hg (Kg_le_KO γ hk)) (inv_mem hg)
  refine ⟨(mem_maximalCompact_iff_entriesValuationLe.1 h).1, (mem_maximalCompact_iff_entriesValuationLe.1 h).2, ?_⟩
  have e : (g * k * g⁻¹).val - 1 = g.val * (k.val - 1) * g⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv, ← Units.val_mul, ← Units.val_mul]
  rw [e]; exact ((mem_maximalCompact_iff_entriesValuationLe.1 hg).1.entriesValuationLe_mul_left hk.2.2).entriesValuationLe_mul_right (mem_maximalCompact_iff_entriesValuationLe.1 hg).2

theorem diag_v {γ} {k : x.G n} (hk : k ∈ CongruenceSubgroupOfDepth₂ x n γ) (hb : k ∈ BorelSubgroup₃) (i : Fin n) :
    Valued.v (k.val i i) = 1 ∧ Valued.v (k.val i i - 1) ≤ γ := by
  refine ⟨?_, by have := hk.2.2 i i; simpa using this⟩
  have e : k.val i i * k⁻¹.val i i = 1 := by
    rw [← diag_mul hb (inv_mem hb), mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  have e' := congrArg Valued.v e
  rw [map_mul, map_one] at e'
  exact le_antisymm (hk.1 i i) (e'.symm.le.trans (mul_le' le_rfl (hk.2.1 i i)))

theorem norm_one_of_v (t : x.K) (a : Valued.v t = 1) : ‖t‖ = 1 :=
  le_antisymm ((Valued.toNormedField.norm_le_one_iff (x := t)).2 a.le)
    ((Valued.toNormedField.one_le_norm_iff (x := t)).2 a.ge)

theorem lvl {C : Fin n → (x.Kˣ →* ℂˣ)} {γ : WithZero (Multiplicative ℤ)} (hγ : ∃ b : x.K, b ≠ 0 ∧ Valued.v b = γ)
    (hC : ∀ (i : Fin n) (u : x.Kˣ), Valued.v (u : x.K) = 1 → Valued.v ((u : x.K) - 1) ≤ γ → C i u = 1) :
    Lvl C (CongruenceSubgroupOfDepth₂ x n γ) := by
  refine ⟨isOpen_Kg hγ, Kg_le_KO γ, fun g hg k hk => conj_mem_Kg γ hg hk, ?_⟩
  intro k hk hb
  unfold fac
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨a, b⟩ := diag_v hk hb i
  have hn := norm_one_of_v (k.val i i) a
  have hc : C i (Units.mk0 (k.val i i) (diag_ne hb i)) = 1 :=
    hC i (Units.mk0 (k.val i i) (diag_ne hb i)) a b
  unfold ArtinGalois.PrincipalSeriesJacquet.cK
  rw [dif_pos (diag_ne hb i), hc, hn, Complex.ofReal_one, Complex.one_cpow, Units.val_one, mul_one]

theorem cg_cases (I : Set x.K) (hI : ∀ b ∈ I, Valued.v b ≤ 1) :
    (∃ γ, γ ≤ 1 ∧ (∃ b ∈ I, b ≠ 0 ∧ Valued.v b = γ) ∧ ArtinGalois.Fam.PrincipalCongruenceSet₂ n I = (CongruenceSubgroupOfDepth₂ x n γ : Set (x.G n))) ∨
      ∀ k ∈ ArtinGalois.Fam.PrincipalCongruenceSet₂ n I, k = 1 := by
  by_cases h : ∃ b ∈ I, Valued.v b ≠ 0
  · left
    obtain ⟨b1, hb1, hb1'⟩ := h
    let S : Set ℤ := {z | ∃ b ∈ I, Valued.v b = WithZero.exp z}
    have hS : S.Nonempty := ⟨_, b1, hb1, (WithZero.exp_log hb1').symm⟩
    have hB : BddAbove S := ⟨0, fun z ⟨b, hb, e⟩ => WithZero.exp_le_exp.1 (by rw [← e, WithZero.exp_zero]; exact hI b hb)⟩
    obtain ⟨b0, hb0, e0⟩ := Int.csSup_mem hS hB
    have hmax : ∀ b ∈ I, Valued.v b ≤ WithZero.exp (sSup S) := fun b hb => by
      by_cases h0 : Valued.v b = 0
      · rw [h0]; exact zero_le'
      · rw [← WithZero.exp_log h0]
        exact WithZero.exp_le_exp.2 (le_csSup hB ⟨b, hb, (WithZero.exp_log h0).symm⟩)
    refine ⟨_, e0 ▸ hI b0 hb0, ⟨b0, hb0, fun h => ?_, e0⟩, Set.ext fun k => ?_⟩
    · rw [h, map_zero] at e0; exact WithZero.exp_ne_zero e0.symm
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, b, fun i j => ?_⟩
      obtain ⟨d, hd, hd'⟩ := c i j
      rw [Matrix.sub_apply, Matrix.one_apply]
      exact hd'.trans (hmax d hd)
    · rintro ⟨a, b, c⟩
      refine ⟨a, b, fun i j => ⟨b0, hb0, ?_⟩⟩
      have := c i j
      rw [Matrix.sub_apply, Matrix.one_apply] at this
      rwa [e0]
  · right
    push_neg at h
    rintro k ⟨-, -, c⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    obtain ⟨d, hd, hd'⟩ := c i j
    rw [h d hd] at hd'
    rw [Units.val_one, Matrix.one_apply]
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hd' zero_le'))

theorem mem_fixedVectors_iff {σ : LocalCorrespondence.Irr x n} {S : Set (x.G n)} {a : σ.V} : a ∈ ArtinGalois.Fam.FixedVectorsOfSet σ S ↔ ∀ k ∈ S, σ.π k a = a := by
  simp [ArtinGalois.Fam.FixedVectorsOfSet, sub_eq_zero]

theorem fix_top {σ : LocalCorrespondence.Irr x n} {S : Set (x.G n)} (h : ∀ k ∈ S, k = 1) : ArtinGalois.Fam.FixedVectorsOfSet σ S = ⊤ :=
  eq_top_iff.2 fun a _ => mem_fixedVectors_iff.2 fun k hk => by simp [h k hk]

end ArtinGaloisProofs.PrincipalSeriesFixedDimension
