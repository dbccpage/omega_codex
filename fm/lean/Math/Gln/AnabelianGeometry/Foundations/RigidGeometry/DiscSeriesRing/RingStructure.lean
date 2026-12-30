import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.VanishingIdeal
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.FinitelyManyZeros
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem SyP_1_of (hPA : PadicSections.G.LocalCurveModels.ModelPatchingStatement) (hL1 : PadicSections.G.LocalCurveModels.L1) : SyP_1 := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X j
  haveI := isMaximal_discVanishingIdeal S j
  have hkm : ∀ x : S.K, x ∈ RationalSeriesSubring₂ S → ∀ j' n, S.C.co x j' n ∈ k.1 :=
    fun x hx => (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).1 hx
  refine ⟨RationalSeriesSubring₂ S ⧸ DiscVanishingIdeal S j, Ideal.Quotient.field _, Ideal.Quotient.mk _, fun x => ?_,
    fun x hA h0 => ?_, fun x => ?_, Ideal.Quotient.mk_surjective, ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem]; rfl
  · have hI : ∀ n, S.C.co x.1 j n = 0 := Ideal.Quotient.eq_zero_iff_mem.1 h0
    by_contra hne
    have hne' : x.1 ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨hu, -⟩ := hPA l Ω κ F b M k r S.D S.K τ S.C X k (fun _ => x.1) (fun _ j' n => hkm x.1 x.2 j' n) hA hne'
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 : S.C.co (x.1 * y) j 0 = 0 := by
      refine (S.C.mu x.1 y j 0).unique ?_
      simp only [hI, zero_mul]; exact hasSum_zero
    rw [hy, co_one_apply_eq_ite] at h1; simp at h1
  · let fx : LaurentCoefficientFamily r ℂ_[l] := fun j' i => if j' = j then S.C.co x.1 j i else 0
    have hb : ∃ M : ℝ, ∀ j' i, ‖fx j' i‖ ≤ M := ⟨‖x.1‖, fun j' i => by
      simp only [fx]; split_ifs
      · exact norm_co_le_norm S.C.toLr x.1 j i
      · simp⟩
    have ht : ∀ j', Tendsto (fx j') atBot (𝓝 0) := by
      intro j'; by_cases h : j' = j
      · subst h; simp only [fx, if_pos rfl]; exact ((S.C.rg _).1 ⟨x.1, rfl⟩).2 j'
      · simp only [fx, if_neg h]; exact tendsto_const_nhds
    have hco := co_of_eq_of_bounded_of_tendsto S.C.toLr hb ht
    have hmem : S.C.of fx ∈ RationalSeriesSubring₂ S := (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).2 fun j' n => by
      rw [hco]; simp only [fx]; split_ifs
      · exact hkm x.1 x.2 j n
      · exact (CoeffFieldSubring k).zero_mem
    refine ⟨⟨S.C.of fx, hmem⟩, ?_, fun hB => ?_, fun j' hj' n => by rw [hco]; simp [fx, hj']⟩
    · rw [Ideal.Quotient.eq]; intro n
      show S.C.co (S.C.of fx - x.1) j n = 0
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco]; simp [fx]
    · have hB' := ((S.C.ft x.1).2.1).1 hB
      refine ((S.C.ft (S.C.of fx)).2.1).2 ?_
      funext p
      have h3 := congrFun hB' p
      simp only [po, Pi.zero_apply] at h3 ⊢
      rw [hco]; simp only [fx]; split_ifs with h
      · rw [← h]; exact h3
      · rfl
  · have hrng : ∀ (z : {z : Ω // ‖b.j z‖ < 1}) (x : S.K), x ∈ RationalSeriesSubring₂ S → ∃ w : Ω, b.j w = S.C.ev x j (b.j z.1) :=
      fun z x hx => RingHom.mem_range.1 ((b.ok.2.2.2 _).2
        (isAlgebraic_eval_disc_series S j x hx ((b.ok.2.2.2 _).1 (RingHom.mem_range.2 ⟨z.1, rfl⟩)) z.2))
    choose evf hevf using hrng
    have hinj := b.j.injective
    have hev1 : ∀ w : ℂ_[l], S.C.ev 1 j w = 1 := fun w => by simpa using laurentEval_const S.C.toLr 1 j w
    have hev0 : ∀ w : ℂ_[l], S.C.ev 0 j w = 0 := fun w => by simp [Lr.ev]
    let ev : {z : Ω // ‖b.j z‖ < 1} → RationalOnDiscSubring S →+* Ω := fun z =>
      { toFun := fun x => evf z x.1 x.2.2
        map_one' := hinj (by rw [hevf, map_one]; exact hev1 _)
        map_mul' := fun x y => hinj (by
          rw [hevf, map_mul, hevf, hevf]
          exact ((hL1 r ℂ_[l] S.K S.C.toLr).2.2.1 x.1 y.1 j _ (((S.C.ft x.1).2.1).1 x.2.1)
            (((S.C.ft y.1).2.1).1 y.2.1) z.2).2)
        map_zero' := hinj (by rw [hevf, map_zero]; exact hev0 _)
        map_add' := fun x y => hinj (by
          rw [hevf, map_add, hevf, hevf]
          exact laurentEval_add S.C.toLr x.1 y.1 j z.2) }
    refine ⟨ev, fun z x => hevf _ _ _, fun z x x' h => ?_, fun x hx => ?_⟩
    · have h2 := Ideal.Quotient.eq.1 h
      have heq : ∀ n, S.C.co x.1 j n = S.C.co x'.1 j n := fun n => by
        have h3 : S.C.co (x.1 - x'.1) j n = 0 := h2 n
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h3; exact h3
      show evf z x.1 x.2.2 = evf z x'.1 x'.2.2
      refine hinj ?_
      rw [hevf, hevf]; unfold Lr.ev
      exact tsum_congr fun n => by rw [heq]
    · have hpo := ((S.C.ft x.1).2.1).1 x.2.1
      have hneg : ∀ i < 0, S.C.co x.1 j i = 0 := by
        intro i hi
        have h4 := congrFun hpo (j, (-i - 1).toNat)
        simp only [po, Pi.zero_apply] at h4
        rwa [show -(((-i - 1).toNat : ℤ) + 1) = i by omega] at h4
      obtain ⟨N, hN0, hNm, hNl⟩ := exists_least_index_max_norm k (S.C.co x.1 j) (hkm x.1 x.2.2 j)
        ⟨‖x.1‖, norm_co_le_norm S.C.toLr x.1 j⟩ (((S.C.rg _).1 ⟨x.1, rfl⟩).2 j) hx
      have hN : 0 ≤ N := by
        by_contra h; push_neg at h; exact hN0 (hneg N h)
      have hcpos : 0 < ‖S.C.co x.1 j N‖ := norm_pos_iff.2 hN0
      have hZ := finite_zeros_powerSeries_unit_disc N.toNat (fun n => S.C.co x.1 j n * (S.C.co x.1 j N)⁻¹)
        (fun n => by rw [← div_eq_mul_inv, norm_div, div_le_one hcpos]; exact hNm _)
        (by rw [Int.toNat_of_nonneg hN, mul_inv_cancel₀ hN0, norm_one])
        (fun n hn => by rw [← div_eq_mul_inv, norm_div, div_lt_one hcpos]; exact hNl _ (by omega))
      refine (hZ.preimage (f := fun z : {z : Ω // ‖b.j z‖ < 1} => b.j z.1)
        (fun z _ z' _ h => Subtype.ext (hinj h))).subset ?_
      intro z hz
      refine ⟨z.2, ?_⟩
      have h0 := hevf z x.1 x.2.2
      rw [show evf z x.1 x.2.2 = 0 from hz, map_zero] at h0
      unfold Lr.ev at h0
      have e : (fun n : ℕ => S.C.co x.1 j n * (S.C.co x.1 j N)⁻¹ * b.j z.1 ^ n) =
          fun n : ℕ => (S.C.co x.1 j N)⁻¹ * (S.C.co x.1 j (n : ℤ) * b.j z.1 ^ n) := by funext n; ring
      show ∑' n : ℕ, S.C.co x.1 j n * (S.C.co x.1 j N)⁻¹ * b.j z.1 ^ n = 0
      rw [e, tsum_mul_left, ← h0, mul_zero]
end PadicSections.G.LocalCurveModels.Q
