import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.NearbyPoints
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem finsupp_sum_sub_smul {X A : Type} [AddCommGroup A] (s t : X →₀ ℤ) (G : X → A) :
    (s - t).sum (fun x m => m • G x) = s.sum (fun x m => m • G x) - t.sum (fun x m => m • G x) :=
  Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)

theorem forall_support_sub_of_forall_support {X : Type} (s t : X →₀ ℤ) (P : X → Prop) (hs : ∀ x ∈ s.support, P x) (ht : ∀ x ∈ t.support, P x) :
    ∀ x ∈ (s - t).support, P x := by
  intro x hx
  rcases Finset.mem_union.1 (Finsupp.support_sub hx) with h | h
  · exact hs x h
  · exact ht x h

set_option maxHeartbeats 1000000 in
theorem U5u_of (hY0 : Y0) (hU0 : U0) (hG1 : G1) (hG4 : G4) (hN1 : N1) (hN2 : N2) (hW1 : W1) (hL1 : L1) : U5u := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X s g σ m gE ζ s' hs hgj hW ht hL hz hmo hmo' h1 h2 h3
    i u j hj
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)) hρl
  have hσ : Iso σ := hW.1
  obtain ⟨i', Φ, hi', hΦred, hΦκ⟩ := exists_residueFieldMap_red_pow M hs hgj hσ hW ht i
  have ha2 : a ^ l ^ 2 = a := E.ok.2.1.2.1
  have hΦa : Φ (algebraMap κ _ a) = algebraMap κ _ a := by rw [hΦκ, pow_pow_two_mul_eq_self₂ a l m ha2]
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  obtain ⟨j', hj', -⟩ := (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i' (LegendrePointMap Φ hΦa u)).2.1
  refine ⟨i', LegendrePointMap Φ hΦa u, j', hj', ?_, fun x hx y hy hco => ⟨?_, (hi' _).2 (by simpa using hx)⟩⟩
  swap
  · rw [hΦred, hΦred]; exact coords_legendrePointMap Φ hΦa hco
  obtain ⟨c, p, δ, hNr⟩ := (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u).1
  obtain ⟨δ1, hδ11, hR1⟩ := hj c p δ hNr
  obtain ⟨hρδ, hδ1, x, hx, y, hy, hco, hdisc⟩ := hNr
  have hreg : ∀ jj, (X.w jj).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) jj n = 0 ∧ S.C.co (X.ex y) jj n = 0 :=
    fun jj hjj => ((hdisc jj).2 hjj).1
  obtain ⟨hLt', hreg', hev⟩ := existsTransportedLifts_holds l f r k ρ R Ω κ F P b a M τ S X s g σ m i i' Φ hΦa hs hgj hσ ht hi' hΦred
    (u + ct a c) x y ⟨hx, hy, hco⟩ hreg
  haveI : CharP κ l := charP_of_algebra_residue (L := κ) b
  haveI : ExpChar κ l := ExpChar.prime (Fact.out)
  have hψ : iterateFrobenius κ l (2 * m) a = a := by rw [iterateFrobenius_def]; exact pow_pow_two_mul_eq_self₂ a l m ha2
  rw [legendrePointMap_add_ct Φ (iterateFrobenius κ l (2 * m)) (fun c => by rw [hΦκ, iterateFrobenius_def]) hψ hΦa u c] at hLt'
  obtain ⟨c₀, hc₀j, hc₀r⟩ := E.ok.2.2.2.2.1
  obtain ⟨p', δ', hNr', hq1⟩ := exists_points_near_values_of_lifts hL1 X (E := E) hc₀j.symm hc₀r hLt' hreg'
  obtain ⟨δ2, hδ21, hR2⟩ := hj' _ p' δ' hNr'
  obtain ⟨hρδ', hδ'1, x'', -, y'', -, -, hdisc'⟩ := hNr'
  have he : PreservesIntegralConstants b M.t s.σ := preservesIntegralConstants_of_OnK_of_Iso hs hgj hσ ht
  have hla : ‖E.la.1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m E.la.1‖ < 1 := by
    refine norm_sub_frobeniusTwistMap_symm_lt_one σ hσ hW (le_of_eq (norm_la_and_sub_one_and_two_eq_one E).1) ?_
    have := congrArg Subtype.val E.ok.2.2.1
    simpa using this
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = max (max ρ δ) (max δ' ‖E.la.1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m E.la.1‖) :=
    ⟨_, rfl⟩
  have hη1 : η < 1 := by rw [hηd]; exact max_lt (max_lt hρ1 hδ1) (max_lt hδ'1 hla)
  have hδ0 : 0 ≤ δ := hρ0.le.trans hρδ
  have hδ'0 : 0 ≤ δ' := hρ0.le.trans hρδ'
  obtain ⟨D1, hD1⟩ : ∃ D : ℝ, D = max δ1 0 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D : ℝ, D = max δ2 0 := ⟨_, rfl⟩
  have hD10 : 0 ≤ D1 := by rw [hD1]; exact le_max_right _ _
  have hD20 : 0 ≤ D2 := by rw [hD2]; exact le_max_right _ _
  have hD11 : D1 < 1 := by rw [hD1]; exact max_lt hδ11 one_pos
  have hD21 : D2 < 1 := by rw [hD2]; exact max_lt hδ21 one_pos
  have h4 := (hG4 l f r k ρ R Ω κ F B P b a ε E Y).1
  refine LinearMap.ext fun z => compatibleSeq_eq_of_sub_mem_filtration hN2 E.C.toCe (Fact.out) (ck_norm_prime_lt_one E.C)
    (le_max_of_le_left (le_max_of_le_left hρ0.le))
    (max_lt (max_lt hρ1 hD21) (max_lt (max_lt hρ1 hD11) hη1)) _ _ fun n => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  obtain ⟨sd, hsd1, hsd2⟩ := exists_algebraic_divisor_sub_mem hW1 hN1 S b ((z.1 n).2) hρ0
  have hsd2' : S.at z n - ∑ q ∈ sd.support, sd q • S.C.toCe.cl (S.C.pt q.1 (b.j q.2)) ∈ S.C.toCe.G ρ := hsd2
  obtain ⟨j1, z1, z0, hprops, hs'⟩ := map_divisor_eq_pushed_places hN1 S X s g σ ζ hs hgj hσ ht hz s' h1 z n sd.support (fun q => sd q)
    (fun q => q.1) (fun q => q.2) hsd1 hρ0.le hρ1 hsd2'
  have hsA := U5Uk_fsupp sd.support (fun q => sd q) (fun q => (q.1, b.j q.2)) (fun x : Fin (r + 1) × ℂ_[l] => ‖x.2‖ < 1)
    (fun q hq => hsd1 q hq)
  have hA := hR2 z n _ hsA (by unfold Sv.dv; rw [frobeniusTwist_fs]; exact hsd2')
  rw [frobeniusTwist_fs] at hA
  have hsB1 := U5Uk_fsupp sd.support (fun q => sd q) (fun q => (j1 q, b.j (z1 q)))
    (fun x : Fin (r + 1) × ℂ_[l] => ‖x.2‖ < 1) (fun q hq => (hprops q hq).1)
  have hsB0 := U5Uk_fsupp sd.support (fun q => sd q) (fun q => (j1 q, b.j (z0 q)))
    (fun x : Fin (r + 1) × ℂ_[l] => ‖x.2‖ < 1) (fun q hq => (hprops q hq).2.1)
  have hdvB : S.at (s' z) n - S.dv ((∑ q ∈ sd.support, sd q • Finsupp.single (j1 q, b.j (z1 q)) (1 : ℤ)) -
      ∑ q ∈ sd.support, sd q • Finsupp.single (j1 q, b.j (z0 q)) (1 : ℤ)) ∈ S.C.toCe.G ρ := by
    unfold Sv.dv
    rw [finsupp_sum_sub_smul, frobeniusTwist_fs, frobeniusTwist_fs, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    exact hs'
  have hB := hR1 (s' z) n _ (forall_support_sub_of_forall_support _ _ _ hsB1 hsB0) hdvB
  rw [finsupp_sum_sub_smul, frobeniusTwist_fs, frobeniusTwist_fs, ← Finset.sum_sub_distrib] at hB
  simp only [← smul_sub, sub_sub_sub_cancel_right] at hB
  have hη0 : 0 ≤ η := by rw [hηd]; exact le_max_of_le_left (le_max_of_le_left hρ0.le)
  have hρη : ρ ≤ η := by rw [hηd]; exact le_max_of_le_left (le_max_left _ _)
  have hδη : δ ≤ η := by rw [hηd]; exact le_max_of_le_left (le_max_right _ _)
  have hδ'η : δ' ≤ η := by rw [hηd]; exact le_max_of_le_right (le_max_left _ _)
  have hlaη : ‖E.la.1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m E.la.1‖ ≤ η := by
    rw [hηd]; exact le_max_of_le_right (le_max_right _ _)
  have hqq := fun q (hq : q ∈ sd.support) => divisor_point_diff_near_zero hG1 S X E σ hσ m s he hi' hx hy hLt'.1 hLt'.2.1 (p := p) (p' := p')
    (fun jj hjj => (hdisc jj).1 hjj) (fun jj hjj w hw => ((hdisc jj).2 hjj).2 w hw) (fun jj hjj => (hdisc' jj).1 hjj)
    hq1 hρl hρη hδη hδ'η hη1 hδ0 hδ'0 hlaη (hsd1 q hq) (hprops q hq).1 (hprops q hq).2.1 (hprops q hq).2.2.1
    (fun hjq => by
      obtain ⟨e0, e1, e2⟩ := hev q.1 (j1 q) q.2 (z1 q) hjq (hsd1 q hq) (hprops q hq).1 (hprops q hq).2.2.1
      obtain ⟨-, e3, e4⟩ := hev q.1 (j1 q) 0 (z0 q) hjq (by simp) (hprops q hq).2.1 (hprops q hq).2.2.2
      rw [map_zero] at e3 e4
      exact ⟨e0, e1, e2, e3, e4⟩)
  exact at_sub_pow_smul_mem_small hN1 hG1 E σ hσ m gE.toAddMonoidHom hL h4 (j' z) (j (s' z)) n sd.support (fun q => sd q)
    (fun q => p' q.1 (b.j q.2) - p' q.1 0) (fun q => p (j1 q) (b.j (z1 q)) - p (j1 q) (b.j (z0 q)))
    (fun q hq => (hqq q hq).1) (fun q hq => (hqq q hq).2.1) hD10 hD11 hD20 hD21 hη0
    (nearOriginSubgroup_mono₃ E.la.1 (by rw [hD2]; exact le_max_left _ _) hA)
    (nearOriginSubgroup_mono₃ E.la.1 (by rw [hD1]; exact le_max_left _ _) hB) (fun q hq => (hqq q hq).2.2)
end PadicSections.G.LocalCurveModels
