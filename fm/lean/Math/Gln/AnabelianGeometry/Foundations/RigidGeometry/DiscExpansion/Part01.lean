import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionOnIntegers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem series_ring_hom_holds : RegularSeriesRingHom := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X rd h1 j
  set i := (X.w j).1 with hi
  have hVb : ∀ x ∈ M.V i, ∀ n, ‖S.C.co (X.ex x) j n‖ ≤ 1 := fun x hx n => ((X.xp.2.2 x).2.2.2 j).1.1 hx n
  have hint : ∀ x ∈ M.V i, ∀ n, ∃ c : b.O, b.j c = S.C.co (X.ex x) j n := fun x hx n => by
    obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
    exact residueSeriesEmbedding_int b k' (hk' j n) (hVb x hx n)
  have hrd : ∀ c : b.O, rd (b.j c) = UnitCoefficientShift.psi b B c := fun c => h1 c
  have coadd : ∀ x y : F, ∀ n, S.C.co (X.ex (x + y)) j n = S.C.co (X.ex x) j n + S.C.co (X.ex y) j n := by
    intro x y n; rw [map_add, map_add]; rfl
  have comul : ∀ x y : F, ∀ n, HasSum (fun i' => S.C.co (X.ex x) j i' * S.C.co (X.ex y) j (n - i')) (S.C.co (X.ex (x * y)) j n) := by
    intro x y n; rw [map_mul]; exact S.C.mu _ _ j n
  have reduction_mul₂ : ∀ x ∈ M.V i, ∀ y ∈ M.V i, M.red i (x * y) = M.red i x * M.red i y := fun x hx y hy => by
    unfold GaussModel.red; rw [dif_pos hx, dif_pos hy, dif_pos ((M.V i).mul_mem _ _ hx hy), ← map_mul]; rfl
  have hone : (1 : F) ∈ DiscRegularFunctions X j := by
    refine ⟨(M.V i).one_mem, fun n hn => ?_⟩
    rw [map_one, UnitCoefficientShift.co_one, if_neg hn.ne]; simp
  have hser1 : DiscPowerSeries X rd j 1 = 1 := by
    ext n
    simp only [DiscPowerSeries, PowerSeries.coeff_mk, map_one, UnitCoefficientShift.co_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp [UnitCoefficientShift.reduction_one₅ b h1]
    · rw [if_neg (by exact_mod_cast hn), if_neg hn, UnitCoefficientShift.reduction_zero₆ b h1]
  refine ⟨hone, hser1, fun x hx x' hx' => ?_, fun c x hx => ?_⟩
  · have hxy : x * x' ∈ M.V i := (M.V i).mul_mem _ _ hx.1 hx'.1
    have hsm : ∀ n : ℤ, ∀ i' : ℤ, (i' < 0 ∨ n < i') → ‖S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i')‖ < 1 := by
      intro n i' h
      rw [norm_mul]
      rcases h with h | h
      · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hx.2 i' h) (hVb x' hx'.1 _)
      · calc ‖S.C.co (X.ex x) j i'‖ * ‖S.C.co (X.ex x') j (n - i')‖ ≤ 1 * ‖S.C.co (X.ex x') j (n - i')‖ :=
              mul_le_mul_of_nonneg_right (hVb x hx.1 _) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hx'.2 _ (by omega)
    refine ⟨⟨(M.V i).add_mem _ _ hx.1 hx'.1, fun n hn => ?_⟩, ⟨hxy, fun n hn => ?_⟩, ?_, ?_⟩
    · rw [coadd]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx.2 n hn) (hx'.2 n hn))
    · exact UnitCoefficientShift.sum_lt (comul x x' n) (fun i' => hsm n i' (by omega))
    · ext n
      simp only [DiscPowerSeries, PowerSeries.coeff_mk, map_add, Pi.add_apply]
      obtain ⟨c, hc⟩ := hint x hx.1 n
      obtain ⟨c', hc'⟩ := hint x' hx'.1 n
      rw [← hc, ← hc', UnitCoefficientShift.reduction_add₄ b h1]
    · ext n
      simp only [DiscPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      obtain ⟨c0, hc0⟩ := hint _ hxy (n : ℤ)
      choose cx hcx using hint x hx.1
      choose cy hcy using hint x' hx'.1
      let Pc : b.O := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, cx p.1 * cy p.2
      have hP : b.j (Pc : Ω) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S.C.co (X.ex x) j p.1 * S.C.co (X.ex x') j p.2 := by
        simp only [Pc]; push_cast; rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_mul, hcx, hcy]
      have hind : HasSum (fun i' : ℤ => if 0 ≤ i' ∧ i' ≤ n then S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i') else 0) (b.j Pc) := by
        rw [hP, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := (Finset.range (n + 1)).image (fun m : ℕ => (m : ℤ)))
          (f := fun i' : ℤ => if 0 ≤ i' ∧ i' ≤ n then S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i') else 0) (by
            intro i' hi'
            simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi'
            rw [if_neg]
            rintro ⟨h0, hn⟩
            exact hi' i'.toNat (by omega) (by omega))
        convert hs using 1
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ n := by simp at hm; omega
        rw [if_pos ⟨Nat.cast_nonneg m, by exact_mod_cast hm'⟩, Nat.cast_sub hm']
      have hdiff : HasSum (fun i' : ℤ => if 0 ≤ i' ∧ i' ≤ n then 0 else S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i'))
          (S.C.co (X.ex (x * x')) j n - b.j Pc) := by
        have := (comul x x' n).sub hind
        have e : (fun i' : ℤ => if 0 ≤ i' ∧ i' ≤ n then 0 else S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i')) =
            fun i' : ℤ => S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i') -
              if 0 ≤ i' ∧ i' ≤ n then S.C.co (X.ex x) j i' * S.C.co (X.ex x') j (n - i') else 0 := by
          funext i'
          split_ifs <;> simp
        rw [e]
        exact this
      have hlt : ‖S.C.co (X.ex (x * x')) j n - b.j Pc‖ < 1 := UnitCoefficientShift.sum_lt hdiff (fun i' => by
        split_ifs with h
        · simp
        · exact hsm n i' (by omega))
      rw [← hc0] at hlt ⊢
      rw [UnitCoefficientShift.reduction_eq_of_norm_sub_lt_one b h1 hlt, hrd Pc]
      simp only [Pc, map_sum, map_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hrd, ← hrd, hcx, hcy]
  · obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have hc'V : algebraMap Ω F c' ∈ M.V i := LtL_D1_PtA.const_mem.2 c'.2
    have hco : ∀ n, S.C.co (X.ex (algebraMap Ω F c' * x)) j n = b.j c' * S.C.co (X.ex x) j n := by
      intro n; rw [map_mul, X.xp.1 c']; exact UnitCoefficientShift.co_c_mul_eq_mul_co₂ S.C.toLr _ _ j n
    refine ⟨algebraMap Ω F c' * x, ⟨(M.V i).mul_mem _ _ hc'V hx.1, fun n hn => ?_⟩, ?_, ?_⟩
    · rw [hco, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ((b.ok.2.2.1 _).1 c'.2)) (hx.2 n hn)
    · rw [reduction_mul₂ _ hc'V _ hx.1, LtL_D1_PtA.red_const c'.2, Algebra.smul_def]
    · ext n
      simp only [DiscPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_smul, hco, smul_eq_mul]
      obtain ⟨d, hd⟩ := hint x hx.1 n
      rw [← hd, UnitCoefficientShift.reduction_mul₆ b h1, h1]
end PadicSections.G.LocalCurveModels
