import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.FixedConstants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.PointAction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.DivisionTowerUnique
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε}

theorem lift_commutes_quaternion_generator (hM0 : M0) (hN1 : N1) (hLR0 : TiltOfIsometryIsRingHom) (hTI : PointMapCommutesWithRationalMap) (hTU : DivisionTowerUniqueness) (Y : TiltedEllipticCover E B)
    (σ : Au l) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (m : ℕ) (hfix : ∀ c : ℂ_[l], c ^ l ^ 2 = c → σ c ^ l ^ m = c)
    (ψ : E.toSv.Z →+ E.toSv.Z) (hψ : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ ψ) (s : Fin 2) (z : E.toSv.Z) :
    ψ (Y.I s z) = Y.I s (ψ z) := by
  obtain ⟨hch, hκac, hFb⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  have hl2 := E.ok.1
  have hS := E.ok.2.1
  obtain ⟨hΓ, -, -⟩ := E.ok.2.2.2.2.2.1
  have hl : l.Prime := Fact.out
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hUl := Y.tt.1.ul.1
  have hBac := Y.tt.1.ul.2.1
  have hNfl := Y.tt.1.ul.2.2.2.1
  have hiv1 := Y.tt.1.iv.1
  have hiv2 := Y.tt.1.iv.2
  have _u : IsUltrametricDist B := hUl.1
  have _c : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hq0 : l ^ m ≠ 0 := (pow_pos hl.pos m).ne'
  obtain ⟨T, hTn, hTa⟩ := exists_ringHom_norm_pow_approximating hLR0 b Y.sh Y.fl Y.tt.1 hρl hρ1 σ hσ m
  have hfixκ := map_algebraMap_eq_of_pow_sq_eq_self hM0 b Y.sh Y.fl Y.tt.1 hρ1 (fun c => σ c ^ l ^ m) hfix T hTa
  have ht : T (algebraMap κ B a) = algebraMap κ B a := hfixκ a hS.2.1
  obtain ⟨ht1, ht2⟩ := norm_algebraMap_eq_one_and_norm_sub_one (B := B) hS.2.1 hS.1
  have h2n : ‖(2 : B)‖ = 1 := norm_two_eq_one_of_charP hl2
  have h20 : (2 : B) ≠ 0 := fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n
  have ht0 : algebraMap κ B a ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have ht1' : algebraMap κ B a ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at ht2; exact zero_ne_one ht2
  have hNθ := isApproximateHom_comp_isometry (Nh_pow_prime_pow hρl hρ0.le m) σ hσ
  let pm := LegendrePointAddHom T ht h20 ht0 ht1'
  have key : ∀ w : E.toSv.Z, Y.β (ψ w) = fun n => pm (Y.β w n) := by
    intro w
    obtain ⟨hsyw, hebw⟩ := (Y.be.2.1 (Y.β w)).1 ⟨w, rfl⟩
    obtain ⟨hsy', heb'⟩ := (Y.be.2.1 (Y.β (ψ w))).1 ⟨ψ w, rfl⟩
    refine hTU l κ B a ε ρ hl2 hch hUl hBac hS hρ0 hρ1 _ _ hsy' ?_ heb' (fun n => ?_) (fun n => ?_)
    · rw [mem_compatibleSystems_iff]; intro n
      show l • pm (Y.β w (n + 1)) = pm (Y.β w n)
      rw [← map_nsmul, (mem_compatibleSystems_iff _).1 hsyw n]
    · by_cases h0 : Y.β w n = 0
      · show pm (Y.β w n) ∈ _; rw [h0, map_zero]; exact zero_mem _
      · obtain ⟨x, y, hco, hx⟩ := one_lt_norm_x_of_mem_nearOriginSubgroup h2n ht1 ht2 (hebw n) h0
        have hco' := legendrePointMap_coordinates T ht h20 ht0 ht1' hco
        have hTx : 1 < ‖T x‖ := by rw [hTn]; exact one_lt_pow₀ hx hq0
        exact mem_nearOriginSubgroup_of_one_lt_norm₂ ht1.le zero_le_one hco' hTx (by rw [one_pow, one_mul]; exact hTx.le)
    · obtain ⟨u, hu, hwu⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 E.C hΓ ((w.1 n).2)
      obtain ⟨u₂, hu₂, hwu₂⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 E.C hΓ (((ψ w).1 n).2)
      have hB := lift_sub_class_pt_mem_filtration E.C E.C _ hNθ ψ hψ w n hu hwu
      have hθu : ‖σ u ^ l ^ m‖ < 1 := by
        rw [norm_pow, hσ]; exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) hu.le hq0) hu
      have hwu₂' : E.C.toCe.at (ψ w) n = E.C.toCe.cl (E.C.pt 0 u₂) := hwu₂
      rw [hwu₂'] at hB
      have hd := (class_pt_sub_mem_filtration_iff hN1 E.C hΓ hu₂ hθu hρ0.le).1 hB
      have e1 := Y.be.2.2 (ψ w) n u₂ hu₂ hwu₂
      have e2 : ‖Y.fl u₂ - Y.fl (σ u ^ l ^ m)‖ ≤ ρ :=
        (approximateHom_norm_sub_le_max₂ hNfl hu₂.le (hd.trans hρ1.le)).trans (max_le hd le_rfl)
      have e3 : tc (pm (Y.β w n)) = T (tc (Y.β w n)) := local_parameter_legendrePointMap T ht h20 ht0 ht1' _
      have e4 := Y.be.2.2 w n u hu hwu
      have e5 : ‖T (tc (Y.β w n)) - T (Y.fl u)‖ ≤ ρ := by
        rw [← map_sub, hTn]
        exact (pow_le_of_le_one (norm_nonneg _) (e4.trans hρ1.le) hq0).trans e4
      have hflu : ‖Y.fl u‖ ≤ 1 := by rw [← (hiv1 _).1, hiv2]; exact hu.le
      have e6 := hTa (Y.fl u) hflu
      rw [hiv2] at e6
      rw [e3]
      have e : tc (Y.β (ψ w) n) - T (tc (Y.β w n)) = (tc (Y.β (ψ w) n) - Y.fl u₂) + (Y.fl u₂ - Y.fl (σ u ^ l ^ m)) -
          ((T (tc (Y.β w n)) - T (Y.fl u)) + (T (Y.fl u) - Y.fl (σ u ^ l ^ m))) := by ring
      rw [e]
      refine (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 e2)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e5 e6)
  have hRe : IsRationalEndomorphism (algebraMap κ B a) (Set.range (algebraMap κ B)) (Y.I' s) := by
    fin_cases s
    · exact Y.tt.2.1.1
    · exact Y.tt.2.1.2.1
  apply Y.be.1
  funext n
  rw [key, Y.tt.2.2 s (ψ z) n, key]
  show pm (Y.β (Y.I s z) n) = Y.I' s (pm (Y.β z n))
  rw [Y.tt.2.2 s z n]
  exact (hTI l κ B a ε hl2 hch hκac hFb hBac hS T ht h20 ht0 ht1' hfixκ (Y.I' s) hRe (Y.β z n)).symm

end C
end PadicSections.G.LocalCurveModels
