import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.EvaluationNonzero
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Main02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem coeff_mul_parameter_pow {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) {t : K}
    (ht : L.co t j = Pi.single 1 1) (y : K) (N : ℕ) (m : ℤ) : L.co (y * t ^ N) j m = L.co y j (m - N) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    have h := L.mu (y * t ^ N) t j m
    have e : (fun i' : ℤ => L.co (y * t ^ N) j i' * L.co t j (m - i')) = fun i' => if i' = m - 1 then L.co (y * t ^ N) j (m - 1) else 0 := by
      funext i'
      rw [ht]
      by_cases h1 : i' = m - 1
      · subst h1; simp
      · simp only [if_neg h1]
        rw [Pi.single_apply, if_neg (by omega), mul_zero]
    rw [e] at h
    rw [pow_succ, ← mul_assoc, h.unique (hasSum_ite_eq _ _), ih]
    push_cast; ring_nf

theorem value_at_disc_point_holds : ValueAtDiscPoint := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X rd h1 j z hz hz0
  obtain ⟨O, σ, hO, hinj, hser⟩ := residue_series_embedding_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j
  haveI : CompleteSpace B := Y.tt.1.ul.1.2.1
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hkb : ∀ c : κ, ‖Y.sh (algebraMap κ B c)‖ = ‖algebraMap κ B c‖ := fun c => (Y.tt.1.iv.1 _).1
  have hk : ∀ c : κ, ‖algebraMap κ B c‖ ≤ 1 := by
    intro c
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have e2 := (Y.tt.1.ul.2.2.2.2 c').1
    have e3 : ‖b.j c'‖ ≤ 1 := (b.ok.2.2.1 c').1 c'.2
    rw [← hkb]
    calc ‖Y.sh (algebraMap κ B (b.r c'))‖ = ‖(Y.sh (algebraMap κ B (b.r c')) - b.j c') + b.j c'‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Y.sh (algebraMap κ B (b.r c')) - b.j c'‖ ‖b.j c'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le e2.le e3
  have hk1 : ∀ c : κ, c ≠ 0 → ‖algebraMap κ B c‖ = 1 := by
    intro c hc
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have e2 := (Y.tt.1.ul.2.2.2.2 c').1
    have e3 : ‖b.j c'‖ = 1 := le_antisymm ((b.ok.2.2.1 c').1 c'.2) (not_lt.1 fun h => hc ((UnitCoefficientShift.r_eq_zero_iff b c').2 h))
    refine le_antisymm (hk _) ?_
    rw [← hkb]
    have : ‖b.j c'‖ ≤ max ‖b.j c' - Y.sh (algebraMap κ B (b.r c'))‖ ‖Y.sh (algebraMap κ B (b.r c'))‖ := by
      have := IsUltrametricDist.norm_add_le_max (b.j c' - Y.sh (algebraMap κ B (b.r c'))) (Y.sh (algebraMap κ B (b.r c')))
      rwa [sub_add_cancel] at this
    rw [e3, norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h
    · exact absurd h (not_le.2 e2)
    · exact h
  let ev := DiscSeriesEvaluation.ev hk hz
  let gR : O →+* B := ev.comp σ.toRingHom
  have hgc : ∀ c : κ, gR (algebraMap κ O c) = algebraMap κ B c := by
    intro c
    simp only [gR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [DiscSeriesEvaluation.ev_apply, tsum_eq_single 0 (fun n hn => by simp [PowerSeries.coeff_C, hn])]
    simp [PowerSeries.coeff_C]
  let g : O →ₐ[κ] B := { gR with commutes' := hgc }
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy0
    have hs : σ y ≠ 0 := fun h0 => hy0 (hinj (h0.trans (map_zero σ).symm))
    exact DiscSeriesEvaluation.ev_ne_zero hk hz hk1 hz0 hs hy
  have hVb : ∀ y ∈ M.V (X.w j).1, ∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1 := fun y hy n => ((X.xp.2.2 y).2.2.2 j).1.1 hy n
  have hVi : ∀ y, (∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1) → y ∈ M.V (X.w j).1 := fun y hy => ((X.xp.2.2 y).2.2.2 j).1.2 hy
  have reduction_mul₂ : ∀ y ∈ M.V (X.w j).1, ∀ y' ∈ M.V (X.w j).1, M.red (X.w j).1 (y * y') = M.red (X.w j).1 y * M.red (X.w j).1 y' :=
    fun y hy y' hy' => by
      unfold GaussModel.red; rw [dif_pos hy, dif_pos hy', dif_pos ((M.V (X.w j).1).mul_mem _ _ hy hy'), ← map_mul]; rfl
  have hta : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have htaV : X.ta j ∈ M.V (X.w j).1 := hVi _ fun m => by
    rw [hta, Pi.single_apply]; split_ifs <;> simp
  have hshift : ∀ (y : F) (N : ℕ) (m : ℤ), S.C.co (X.ex (y * X.ta j ^ N)) j m = S.C.co (X.ex y) j (m - N) := by
    intro y N m; rw [map_mul, map_pow]; exact coeff_mul_parameter_pow S.C.toLr j hta _ N m
  have htaN : ∀ N : ℕ, M.red (X.w j).1 (X.ta j ^ N) ≠ 0 := by
    intro N
    have hu := Voc_unif_ne_zero _ (X.pl.2.2.2.2 j).2.2.1
    have h0 : M.red (X.w j).1 (X.ta j) ≠ 0 := fun h => hu (by rw [h, map_zero])
    have redone : M.red (X.w j).1 1 = 1 := by unfold GaussModel.red; rw [dif_pos (M.V (X.w j).1).one_mem]; exact map_one _
    have hp : ∀ N : ℕ, M.red (X.w j).1 (X.ta j ^ N) = M.red (X.w j).1 (X.ta j) ^ N := by
      intro N
      induction N with
      | zero => simp [redone]
      | succ N ih => rw [pow_succ, reduction_mul₂ _ ((M.V (X.w j).1).pow_mem htaV N) _ htaV, ih, pow_succ]
    rw [hp]
    exact pow_ne_zero _ h0
  have hmemO : ∀ x ∈ DiscRegularFunctions X j, M.red (X.w j).1 x ∈ O := fun x hx => by
    rw [← SetLike.mem_coe, hO]; exact ⟨x, hx, rfl⟩
  have surj : ∀ y : M.Fb (X.w j).1, ∃ a b : O, y = algebraMap O (M.Fb (X.w j).1) a / algebraMap O (M.Fb (X.w j).1) b := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd (X.w j).1).2.2.1 y
    have ht := ((S.C.rg (S.C.co (X.ex x))).1 ⟨_, rfl⟩).2 j
    obtain ⟨N0, hN0⟩ := Filter.eventually_atBot.1 ((Metric.tendsto_nhds.1 ht) 1 one_pos)
    set N : ℕ := (-N0).toNat
    have hxN : x * X.ta j ^ N ∈ DiscRegularFunctions X j := by
      refine ⟨(M.V (X.w j).1).mul_mem _ _ hx ((M.V (X.w j).1).pow_mem htaV N), fun m hm => ?_⟩
      rw [hshift]
      have := hN0 (m - N) (by omega)
      simpa [dist_zero_right] using this
    have hpN : X.ta j ^ N ∈ DiscRegularFunctions X j := by
      refine ⟨(M.V (X.w j).1).pow_mem htaV N, fun m hm => ?_⟩
      have := hshift 1 N m
      rw [one_mul] at this
      rw [this, map_one, UnitCoefficientShift.co_one, if_neg (by omega)]; simp
    refine ⟨⟨_, hmemO _ hxN⟩, ⟨_, hmemO _ hpN⟩, ?_⟩
    show M.R (X.w j).1 ⟨x, hx⟩ = M.red (X.w j).1 (x * X.ta j ^ N) / M.red (X.w j).1 (X.ta j ^ N)
    rw [reduction_mul₂ _ hx _ ((M.V (X.w j).1).pow_mem htaV N), mul_div_assoc, div_self (htaN N), mul_one]
    unfold GaussModel.red; rw [dif_pos hx]
  haveI : FaithfulSMul O (M.Fb (X.w j).1) := ⟨fun {a b} h => Subtype.ext (by simpa [Algebra.smul_def] using h 1)⟩
  haveI : IsFractionRing O (M.Fb (X.w j).1) := IsFractionRing.of_field O (M.Fb (X.w j).1) surj
  refine ⟨IsFractionRing.liftAlgHom (K := M.Fb (X.w j).1) hginj, fun x hx => ?_⟩
  rw [IsFractionRing.liftAlgHom_apply]
  rw [show M.red (X.w j).1 x = algebraMap O (M.Fb (X.w j).1) ⟨_, hmemO x hx⟩ from rfl, IsFractionRing.lift_algebraMap]
  show ev (σ ⟨_, hmemO x hx⟩) = _
  rw [DiscSeriesEvaluation.ev_apply]
  congr 1
  funext n
  rw [← PowerSeries.coeff_map, hser x hx _ rfl]
  simp [DiscPowerSeries]
end PadicSections.G.LocalCurveModels
