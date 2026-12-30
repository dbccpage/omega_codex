import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Freeness
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.ValuationRing
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Idempotent

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

def normLeIdeal (V : Subring ℂ_[p]) (hV : ∀ x : V, ‖x.1‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) : Ideal V where
  carrier := {x | ‖x.1‖ ≤ ε}
  add_mem' {a b} ha hb := by
    have ha' : ‖a.1‖ ≤ ε := ha
    have hb' : ‖b.1‖ ≤ ε := hb
    show ‖a.1 + b.1‖ ≤ ε
    exact (IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le ha' hb')
  zero_mem' := by
    show ‖((0 : V) : ℂ_[p])‖ ≤ ε
    simpa using hε
  smul_mem' c a ha := by
    have ha' : ‖a.1‖ ≤ ε := ha
    show ‖c.1 * a.1‖ ≤ ε
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hV c)).trans ha'

theorem reduction_quotient_normLeIdeal (hk : FiniteDimensional ℚ_[p] k) {r : ℕ} (hr : 0 < r) {V : Subring ℂ_[p]}
    (hV : ∀ x, x ∈ V ↔ x ∈ k ∧ ‖x‖ ≤ 1) (hV1 : ∀ x : V, ‖x.1‖ ≤ 1) (hε : 0 ≤ ((p : ℝ) ^ r)⁻¹) :
    Red k r V (Ideal.Quotient.mk (normLeIdeal V hV1 (((p : ℝ) ^ r)⁻¹) hε)) :=
  ⟨hk, hr, hV, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Iff.rfl⟩

theorem le_log_card_range_pow_smul_div_log_card {r m : ℕ} {V : Subring ℂ_[p]} {O : Type} [CommRing O] {π : V →+* O} (h : Red k r V π) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fintype.card ι * (1 - m / r : ℝ) ≤ Real.log (Nat.card (LinearMap.range ((p : O) ^ m • (1 : Matrix ι ι O)).mulVecLin)) / Real.log (Nat.card O) := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast h.pos
  rcases le_or_gt r m with hm | hm
  · have h1 : (1 : ℝ) ≤ m / r := (one_le_div hr0).2 (by exact_mod_cast hm)
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)) ?_
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨hO, -, -⟩ := card_residueRing_eq_pow_finrank h
  haveI := h.fin
  set d := Module.finrank ℚ_[p] k with hd
  have hd1 : 0 < d := Module.finrank_pos
  have hV1 : ∀ x : V, ‖x.1‖ ≤ 1 := fun x => norm_le_one_of_reduction h x
  have hε : (0 : ℝ) ≤ ((p : ℝ) ^ (r - m))⁻¹ := by positivity
  obtain ⟨hQ, -, -⟩ := card_residueRing_eq_pow_finrank (reduction_quotient_normLeIdeal h.fin (Nat.sub_pos_of_lt hm) h.mem hV1 hε)
  haveI : Finite O := Nat.finite_of_card_ne_zero (by rw [hO]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let f : V →+ O := (AddMonoidHom.mulLeft ((p : O) ^ m)).comp π.toAddMonoidHom
  have hf : ∀ x, f x = (p : O) ^ m * π x := fun _ => rfl
  have hker : f.ker = (normLeIdeal V hV1 (((p : ℝ) ^ (r - m))⁻¹) hε).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hf]
    show _ ↔ ‖x.1‖ ≤ ((p : ℝ) ^ (r - m))⁻¹
    have e1 : (p : O) ^ m * π x = π ((p : V) ^ m * x) := by rw [map_mul, map_pow, map_natCast]
    have e2 : ((p : V) ^ m * x).1 = (p : ℂ_[p]) ^ m * x.1 := by simp
    rw [e1, h.ker, e2, norm_mul, norm_pow, padicComplex_norm_p₂]
    have hpm : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ := by positivity
    have hrr : ((p : ℝ) ^ r)⁻¹ = ((p : ℝ) ^ m)⁻¹ * ((p : ℝ) ^ (r - m))⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hm.le]
    rw [inv_pow, hrr]
    exact ⟨fun h' => le_of_mul_le_mul_left h' hpm, fun h' => mul_le_mul_of_nonneg_left h' hpm.le⟩
  have hcardS : Nat.card f.range = p ^ ((r - m) * d) := by
    rw [← AddSubgroup.index_ker, hker, ← hQ]
    rfl
  set R := LinearMap.range ((p : O) ^ m • (1 : Matrix ι ι O)).mulVecLin with hR
  have hinj : Nat.card (ι → f.range) ≤ Nat.card R := by
    refine Nat.card_le_card_of_injective (fun w => ⟨fun i => (w i).1, ?_⟩) ?_
    · choose y hy using fun i => AddMonoidHom.mem_range.1 (w i).2
      refine LinearMap.mem_range.2 ⟨fun i => π (y i), ?_⟩
      funext i
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← hy i, hf]
    · intro w w' hw
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val hw) i)
  have hRge : (p ^ ((r - m) * d)) ^ Fintype.card ι ≤ Nat.card R := by
    calc (p ^ ((r - m) * d)) ^ Fintype.card ι = Nat.card (ι → f.range) := by
          rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), hcardS]
      _ ≤ _ := hinj
  have hlogR : (Fintype.card ι : ℝ) * ((((r - m) * d : ℕ) : ℝ) * Real.log p) ≤ Real.log (Nat.card R) := by
    have hle : (((p ^ ((r - m) * d)) ^ Fintype.card ι : ℕ) : ℝ) ≤ (Nat.card R : ℝ) := by exact_mod_cast hRge
    have := Real.log_le_log (Nat.cast_pos.2 (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _)) hle
    rwa [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at this
  have hlogO : Real.log (Nat.card O) = (((r * d : ℕ)) : ℝ) * Real.log p := by
    rw [hO, Nat.cast_pow, Real.log_pow]
  have hpos : (0 : ℝ) < (((r * d : ℕ)) : ℝ) * Real.log p :=
    mul_pos (by exact_mod_cast Nat.mul_pos h.pos hd1) (Real.log_pos hp1)
  rw [hlogO, le_div_iff₀ hpos]
  have hmr : (m : ℝ) / r * r = m := div_mul_cancel₀ _ hr0.ne'
  have e : (Fintype.card ι : ℝ) * (1 - m / r) * ((((r * d : ℕ)) : ℝ) * Real.log p) =
      (Fintype.card ι : ℝ) * ((((r - m) * d : ℕ) : ℝ) * Real.log p) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm.le]
    linear_combination (-(Fintype.card ι : ℝ) * (d : ℝ) * Real.log p) * hmr
  rw [e]
  exact hlogR

theorem exists_ideal_residue_quotient [FiniteDimensional ℚ_[p] k] {r : ℕ} (h : 0 < r) {V : Subring ℂ_[p]} (hV : ∀ x, x ∈ V ↔ x ∈ k ∧ ‖x‖ ≤ 1) :
    ∃ J : Ideal V, Red k r V (Ideal.Quotient.mk J) :=
  ⟨_, reduction_quotient_normLeIdeal inferInstance h hV (fun x => ((hV x.1).1 x.2).2) (by positivity)⟩

end MumfordTateTateForms.LU
