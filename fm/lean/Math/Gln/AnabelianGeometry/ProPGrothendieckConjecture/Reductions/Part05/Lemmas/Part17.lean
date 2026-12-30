import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open NumberField Matrix Filter Topology
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix Fr ValuationLiesOverPrime residueFieldSize₂ IntegersInComplex To)
theorem tendsto_one_of_norm_entry_lt {k : Type} [NormedField k] {a : ℕ → M2 k} (h : ∀ n i j, ‖(a n - 1) i j‖ < 1 / ((n : ℝ) + 1)) : Tendsto a atTop (𝓝 1) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n i j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
theorem ck_of_tendsto_one {k : Type} [NormedField k] {a b : ℕ → M2 k} {x y : M2 k} (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) (h : ∀ n, Ck (x * a n) (y * b n)) : Ck x y := by
  have c : Continuous fun q : M2 k × M2 k => q.2 * q.2 - q.1.trace • q.2 + q.1.det • (1 : M2 k) :=
    ((continuous_snd.mul continuous_snd).sub (continuous_fst.matrix_trace.smul continuous_snd)).add (continuous_fst.matrix_det.smul continuous_const)
  have t := (c.tendsto _).comp ((ha.const_mul x).prodMk_nhds (hb.const_mul y))
  rw [mul_one, mul_one] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun n => (h n).symm)
theorem pl_of (ch : CH) (br : BR) (tr : TR) (pw : PW) (pk : PK) : PL := by
  classical
  intro F _ g A E ι l hl a κ ρ j r rm bel ⟨ct, B, cp⟩ nk hj pl
  obtain ⟨r1, rm', cr, -, es⟩ := pk F g A.to E ι l rm j r pl
  obtain ⟨B', hb⟩ := bel.es
  let f := algebraMap (PadicAlgCl l) ℂ_[l]
  let R : ComplexAutomorphismsOver F →* M2 ℂ_[l] := ⟨⟨r, r1⟩, rm'⟩
  let P : ComplexAutomorphismsOver F →* M2 ℂ_[l] := f.mapMatrix.toMonoidHom.comp ρ
  have t : ∀ σ, (P σ).trace = f (ρ σ).trace := fun σ => (AddMonoidHom.map_trace f (ρ σ)).symm
  refine br _ _ P R (tr _ _ _ f ρ P _ trivial (fun _ _ _ _ => trivial) nk fun σ _ => t σ) fun σ => ?_
  have k : ∀ n : ℕ, ∃ u, (∀ i j, ‖(P u - 1) i j‖ < 1 / ((n : ℝ) + 1)) ∧ (∀ i j, ‖(R u - 1) i j‖ < 1 / ((n : ℝ) + 1)) ∧ Ck (P σ * P u) (R σ * R u) := fun n => by
    obtain ⟨S, s⟩ := ct _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨S', s'⟩ := cr _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨v, V, φ, τ, m, b, o, fr, d, x⟩ := ch F σ (S ∪ S') (B + B' + l)
    refine ⟨_, fun i j => ?_, s' _ fun y h => x y (Finset.mem_union_right _ h), ?_⟩
    · have e : ∀ u, (P u - 1) i j = f ((ρ u - 1) i j) := fun u => by
        rw [← map_one f.mapMatrix]
        exact congrFun₂ (map_sub f.mapMatrix _ _).symm i j
      rw [e]
      exact (PadicComplex.norm_extends l _).trans_lt (s _ (fun y h => x y (Finset.mem_union_left _ h)) i j)
    rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    refine pw _ _ P R φ τ m ?_
    obtain ⟨c, c1, c2⟩ := hb v (by omega)
    obtain ⟨p1, p2⟩ := cp v V φ (by omega) o fr
    have e := es φ c (residueFieldSize₂ v) fun k z h => c2 V φ _ o fr (d l k hl.out.ne_zero (by omega)) z h
    have e2 : (P φ).det = residueFieldSize₂ v := by rw [← map_natCast f, ← p2]; exact (f.map_det _).symm
    rw [hj, c1, ← p1, κ.symm_apply_apply] at e
    unfold Ck
    rw [t, e2]
    exact e
  choose u h using k
  exact ck_of_tendsto_one (tendsto_one_of_norm_entry_lt fun n => (h n).1) (tendsto_one_of_norm_entry_lt fun n => (h n).2.1) fun n => (h n).2.2
end ProPGrothendieck.GrothendieckReductions.S
