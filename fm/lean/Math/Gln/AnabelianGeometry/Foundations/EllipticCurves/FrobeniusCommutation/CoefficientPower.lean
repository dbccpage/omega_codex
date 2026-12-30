import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.CoefficientPowerStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem isUnit_of_principalUnit₃ (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {u : K} (hu : U1 u) : IsUnit u := by
  obtain ⟨v, _, hv, _⟩ := (hN1 K C).1 u hu
  exact ⟨⟨u, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩

theorem norm_le_one_of_u1 {K : Type} [NormedCommRing K] (C : Ce K) {u : K} (hu : U1 u) : ‖u‖ ≤ 1 := by
  haveI := C.um.1
  have h := IsUltrametricDist.norm_add_le_max (u - 1) 1
  rw [sub_add_cancel] at h
  exact h.trans (max_le (show ‖u - 1‖ < 1 from hu).le C.um.2.2.1)

theorem ultrametric_norm_pow_sub_pow_le {S : Type} [NormedField S] [IsUltrametricDist S] {a b : S} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hb)
  calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

theorem frobeniusCoefficientPower_holds (hN1 : N1) : FrobeniusCoefficientPower := by
  intro l f r _ k ρ R _ P S w n δ u u' hρδ hδ hu hu' hw hc
  haveI := S.C.toCe.um.1
  have hN := hN1 S.K S.C.toCe
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hδ0 : 0 ≤ δ := hρ0.trans hρδ
  obtain ⟨t, -, ht1, htδ, hcl⟩ := ((hN.2.2 δ hδ0).1 _).1 hw
  have hv : U1 (1 + t) := by
    show ‖1 + t - 1‖ < 1
    rwa [add_sub_cancel_left]
  have hvn : ‖1 + t‖ ≤ 1 := norm_le_one_of_u1 S.C.toCe hv
  have hun : ‖u‖ ≤ 1 := norm_le_one_of_u1 S.C.toCe hu
  have huv : U1 (u * (1 + t)) := by
    show ‖u * (1 + t) - 1‖ < 1
    have e : u * (1 + t) - 1 = (u - 1) * (1 + t) + t := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ht1)
    exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hvn).trans_lt hu)
  have hat : S.at w n = S.C.toCe.cl (u * (1 + t)) := by
    rw [((hN.2.1) u (1 + t) (isUnit_of_principalUnit₃ hN1 S.C.toCe hu) (isUnit_of_principalUnit₃ hN1 S.C.toCe hv)).1, ← hcl]
    abel
  have hq : 0 < l ^ (2 * f) := pow_pos (Fact.out : l.Prime).pos _
  have hco1 : ∀ x : S.K, ‖x‖ ≤ 1 → ∀ j i, ‖S.C.co x j i‖ ≤ 1 := fun x hx => (S.C.nr x 1 zero_le_one).1 hx
  obtain ⟨U3, hU3⟩ : ∃ x, S.C.co x = fun j i => S.C.co (u * (1 + t)) j i ^ l ^ (2 * f) := by
    refine (S.C.rg _).2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hco1 _ (norm_le_one_of_u1 S.C.toCe huv) j i)
    · have := ((S.C.rg (S.C.co (u * (1 + t)))).1 ⟨_, rfl⟩).2 j
      simpa [zero_pow hq.ne'] using this.pow (l ^ (2 * f))
  have hL : S.at (S.V.π w) n - S.C.toCe.cl U3 ∈ S.C.toCe.G ρ :=
    S.V.md.2.2.2.1 w n (u * (1 + t)) U3 huv hat (fun j i => by rw [hU3]; simp [hρ0])
  have hUu : ‖U3 - u'‖ ≤ δ := by
    refine (S.C.nr _ δ hδ0).2 fun j i => ?_
    simp only [map_sub, Pi.sub_apply, hU3]
    have e1 : ‖S.C.co (u * (1 + t)) j i ^ l ^ (2 * f) - S.C.co u j i ^ l ^ (2 * f)‖ ≤ δ := by
      refine (ultrametric_norm_pow_sub_pow_le (hco1 _ (norm_le_one_of_u1 S.C.toCe huv) j i) (hco1 _ hun j i) _).trans ?_
      have e3 : S.C.co (u * t) j i = S.C.co (u * (1 + t)) j i - S.C.co u j i := by
        rw [show u * t = u * (1 + t) - u by ring, map_sub]
        rfl
      rw [← e3]
      have hut : ‖u * t‖ ≤ δ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hun).trans htδ)
      exact (S.C.nr _ δ hδ0).1 hut j i
    have e2 := hc j i
    rw [norm_sub_rev] at e2
    have e4 := IsUltrametricDist.norm_add_le_max (S.C.co (u * (1 + t)) j i ^ l ^ (2 * f) - S.C.co u j i ^ l ^ (2 * f))
      (S.C.co u j i ^ l ^ (2 * f) - S.C.co u' j i)
    rw [sub_add_sub_cancel] at e4
    exact e4.trans (max_le e1 e2)
  obtain ⟨v', hv'1, huv', -⟩ := hN.1 u' hu'
  have hv'U : U1 v' := lt_of_le_of_lt hv'1 hu'
  have hv'n : ‖v'‖ ≤ 1 := norm_le_one_of_u1 S.C.toCe hv'U
  have hm1 : ‖U3 * v' - 1‖ ≤ δ := by
    have e : U3 * v' - 1 = (U3 - u') * v' := by rw [sub_mul, huv']
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv'n).trans hUu)
  have hm : U1 (U3 * v') := lt_of_le_of_lt hm1 hδ
  have hU3e : U3 = (U3 * v') * u' := by rw [mul_assoc, mul_comm v', huv', mul_one]
  have hcl3 : S.C.toCe.cl U3 - S.C.toCe.cl u' = S.C.toCe.cl (U3 * v') := by
    conv_lhs => rw [hU3e]
    rw [((hN.2.1) (U3 * v') u' (isUnit_of_principalUnit₃ hN1 S.C.toCe hm) (isUnit_of_principalUnit₃ hN1 S.C.toCe hu')).1]
    abel
  have hG : S.C.toCe.cl (U3 * v') ∈ S.C.toCe.G δ := AddSubgroup.subset_closure ⟨U3 * v', ⟨hm, hm1⟩, rfl⟩
  rw [← hcl3] at hG
  have := add_mem (ringClassFiltration_mono S.C.toCe hρδ hL) hG
  rwa [sub_add_sub_cancel] at this

end PadicSections.G.LocalCurveModels
