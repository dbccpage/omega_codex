import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.DistinctResidues

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerRootsOfUnity

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT TeichmullerDifferenceDivides TeichmullerDistinctResidues Classical

theorem fs_eq {k : Type} [Field k] {Q : ℕ} (hQ : 1 < Q) :
    (nthRoots (Q - 1) (1 : AlgebraicClosure k)).toFinset = Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q := by
  ext x
  rw [Multiset.mem_toFinset, mem_nthRoots (by omega), Hzk.TeichmullerPowerSums.mem_Fs hQ]
  constructor
  · intro h
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at h
      exact zero_ne_one h
    refine ⟨h0, ?_⟩
    calc x ^ Q = x ^ (Q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = x := by rw [h, one_mul]
  · rintro ⟨h0, h1⟩
    exact Hzk.TeichmullerPowerSums.pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ ((Hzk.TeichmullerPowerSums.mem_Fs hQ).mpr ⟨h0, h1⟩)

theorem fs_sq {k : Type} [Field k] {Q : ℕ} (hQ : 1 < Q) {x : AlgebraicClosure k}
    (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (Q * Q) := by
  obtain ⟨h0, h1⟩ := (Hzk.TeichmullerPowerSums.mem_Fs hQ).mp hx
  rw [Hzk.TeichmullerPowerSums.mem_Fs (by nlinarith)]
  exact ⟨h0, by rw [pow_mul, h1, h1]⟩

theorem mu_holds : PadicSections.G.GeoOfTrT.TruncatedWittRootsOfUnity := by
  intro p _ k _ _ _ om _ q hq n κ f Fs hn hκ hqf h0
  haveI := Fintype.ofFinite k
  have hqc : q = Fintype.card k := by rw [hq, Nat.card_eq_fintype_card]
  have hq2 : 2 ≤ q := by rw [hqc]; exact Fintype.one_lt_card
  have hQ1 : 1 < p ^ f := by
    rw [← hqf]
    calc 1 < q := by omega
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hf : f ≠ 0 := by rintro rfl; simp at hQ1
  have hpQ : p ∣ p ^ f := dvd_pow_self p hf
  have hQQ : q ^ (2 * n) = p ^ f * p ^ f := by rw [mul_comm 2 n, pow_mul, hqf, sq]
  have hQ' : 1 < q ^ (2 * n) := by rw [hQQ]; nlinarith
  have hpQ' : p ∣ q ^ (2 * n) := by rw [hQQ]; exact dvd_mul_of_dvd_left hpQ _
  have sub : ∀ x, x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f) → x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (q ^ (2 * n)) := by
    intro x hx; rw [hQQ]; exact fs_sq hQ1 hx
  set g : AlgebraicClosure k → WittLevelRing om (q ^ (2 * n)) κ :=
    fun x => Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) x) with hg
  have hmu : mu om q n κ = (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f)).image g := by
    unfold mu; rw [hqf, fs_eq hQ1]
  have hinj : Set.InjOn g (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f) : Set _) := by
    intro x hx y hy h
    by_contra hxy
    exact ne_of_ne om hQ' hpQ' hκ (sub x hx) (sub y hy) hxy h
  have hk : ∀ c ∈ Fs, algebraMap k (AlgebraicClosure k) c ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f) := by
    intro c hc
    rw [Hzk.TeichmullerPowerSums.mem_Fs hQ1]
    refine ⟨(_root_.map_ne_zero _).mpr (fun h => h0 (h ▸ hc)), ?_⟩
    rw [← map_pow, ← hqf, hqc, FiniteField.pow_card_pow]
  have hYk : ∀ a ∈ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs, ∃ c ∈ Fs, a = g (algebraMap k (AlgebraicClosure k) c) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨c, hc, rfl⟩
  have gpow : ∀ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), g x ^ (p ^ f - 1) = 1 := by
    intro x hx
    have : tQ om (q ^ (2 * n)) x ^ (p ^ f - 1) = 1 := by
      apply Subtype.ext
      show ((tQ om (q ^ (2 * n)) x : ConstructionWittRing om (q ^ (2 * n))) : PadicAlgCl p) ^ (p ^ f - 1) = 1
      rw [coe_tQ_eq_teichmullerMap om hQ' (sub x hx), ← Hzk.TeichmullerPowerSums.teichmuller_pow, Hzk.TeichmullerPowerSums.pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ1 hx,
        Hzk.TeichmullerPowerSums.teichmuller_one₂]
    rw [hg]; dsimp only; rw [← map_pow, this, map_one]
  have gself : ∀ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), g x ^ (p ^ f) = g x := by
    intro x hx
    calc g x ^ (p ^ f) = g x ^ (p ^ f - 1) * g x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = g x := by rw [gpow x hx, one_mul]
  have unitAt2_function : ∀ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (q ^ (2 * n)), IsUnit (g x) :=
    fun x hx => (isUnit_tQ om hQ' hx).map _
  refine ⟨p_zero om _ κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := hYk a ha
    exact ⟨gself _ (hk c hc), unitAt2_function _ (sub _ (hk c hc))⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := hYk a ha
    rw [hmu]
    exact Finset.mem_image_of_mem _ (hk c hc)
  · rw [hmu, Finset.card_image_of_injOn hinj, Hzk.TeichmullerPowerSums.card_Fs hQ1 hpQ]
  · intro z hz
    rw [hmu] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact gpow x hx
  · intro z hz z' hz' hne
    rw [hmu] at hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    exact unit_sub om hQ' hpQ' κ (sub x hx) (sub y hy) (fun h => hne (by rw [h]))
  · intro i
    rw [hmu, Finset.sum_image hinj]
    have hs : ((∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), tQ om (q ^ (2 * n)) x ^ i : ConstructionWittRing om (q ^ (2 * n))) :
        PadicAlgCl p) = ∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), om.om x ^ i := by
      push_cast
      exact Finset.sum_congr rfl (fun x hx => by rw [coe_tQ_eq_teichmullerMap om hQ' (sub x hx)])
    have hso := Hzk.TeichmullerPowerSums.sum_teichmuller_pow om hQ1 hpQ i
    have e1 : ∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), g x ^ i =
        Ideal.Quotient.mk _ (∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), tQ om (q ^ (2 * n)) x ^ i) := by
      rw [map_sum]; simp only [hg, map_pow]
    rw [e1]
    split_ifs with hd
    · rw [if_pos hd] at hso
      have : (∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), tQ om (q ^ (2 * n)) x ^ i : ConstructionWittRing om (q ^ (2 * n))) =
          ((p ^ f - 1 : ℕ) : ConstructionWittRing om (q ^ (2 * n))) := by
        apply Subtype.ext; rw [hs, hso]; push_cast; rfl
      rw [this, map_natCast]
    · rw [if_neg hd] at hso
      have : (∑ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (p ^ f), tQ om (q ^ (2 * n)) x ^ i : ConstructionWittRing om (q ^ (2 * n))) = 0 := by
        apply Subtype.ext; rw [hs, hso]; rfl
      rw [this, map_zero]
  · set E : (WittLevelRing om (q ^ (2 * n)) κ)[X] := X * ∏ a ∈ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs, (X - C a) with hE
    have Eu : ∀ x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (q ^ (2 * n)),
        (∀ c ∈ Fs, x ≠ algebraMap k (AlgebraicClosure k) c) → IsUnit (evalRingHom (g x) E) := by
      intro x hx hxc
      rw [coe_evalRingHom, hE, eval_mul, eval_X, eval_prod]
      refine (unitAt2_function x hx).mul (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_)
      intro a ha
      obtain ⟨c, hc, rfl⟩ := hYk a ha
      rw [eval_sub, eval_X, eval_C]
      exact unit_sub om hQ' hpQ' κ hx (sub _ (hk c hc)) (hxc c hc)
    obtain ⟨x0, hx0, hx0k⟩ : ∃ x0, x0 ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k (q ^ (2 * n)) ∧
        x0 ∉ Finset.univ.image (algebraMap k (AlgebraicClosure k)) := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      rw [Hzk.TeichmullerPowerSums.card_Fs hQ' hpQ']
      have h1 : (Finset.univ.image (algebraMap k (AlgebraicClosure k))).card ≤ q := by
        rw [hqc]; exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
      have h2 : q ^ 2 ≤ q ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : q + 1 < q ^ (2 * n) := lt_of_lt_of_le (by nlinarith) h2
      generalize q ^ (2 * n) = Q at h3 ⊢
      omega
    have hu0 := Eu x0 hx0 (fun c _ h => hx0k (by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    refine ⟨fun z => if h : IsUnit (evalRingHom z E) then
        IsLocalization.Away.lift (S := A0k om (q ^ (2 * n)) κ Fs) E h
      else IsLocalization.Away.lift (S := A0k om (q ^ (2 * n)) κ Fs) E hu0, ?_⟩
    intro z hz
    rw [Finset.mem_sdiff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [hmu] at hz1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
    have hxc : ∀ c ∈ Fs, x ≠ algebraMap k (AlgebraicClosure k) c := by
      intro c hc h; apply hz2; rw [h]; exact Finset.mem_image_of_mem _ hc
    have hu := Eu x (sub x hx) hxc
    dsimp only
    rw [dif_pos hu]
    refine ⟨?_, fun r => ?_⟩
    · rw [IsLocalization.Away.lift_eq, coe_evalRingHom, eval_X]
    · rw [IsLocalization.Away.lift_eq, coe_evalRingHom, eval_C]

end TeichmullerRootsOfUnity
end G
end PadicSections
