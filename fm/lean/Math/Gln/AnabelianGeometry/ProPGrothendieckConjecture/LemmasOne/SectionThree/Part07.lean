import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.PolarPartCoefficients
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.QuaternionRelations

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

theorem exists_eigenvalue_of_commute_anticommuting {F M : Type} [Field F] [AddCommGroup M] [Module F M] (I J A : Module.End F M) (m n : F) (h2 : (2 : F) ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hI : ∀ x, I (I x) = m • x) (hJ : ∀ x, J (J x) = n • x) (hIJ : ∀ x, I (J x) = -(J (I x))) (hAI : ∀ x, A (I x) = I (A x)) (hAJ : ∀ x, A (J x) = J (A x))
    (V : M → Prop) (h3 : ∀ e : Fin 3 → M, (∀ i, V (e i)) → ¬ LinearIndependent F e) (v : M) (hv0 : v ≠ 0) (hv : V v) (hIv : V (I v)) (hJv : V (J v))
    (hAv : V (A v)) : ∃ c : F, A v = c • v := by
  by_contra hne
  push_neg at hne
  have dep : ∀ u₀ u₁ u₂ : M, V u₀ → V u₁ → V u₂ → ∃ x y z : F, x • u₀ + y • u₁ + z • u₂ = 0 ∧ ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    intro u₀ u₁ u₂ a₀ a₁ a₂
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 (h3 ![u₀, u₁, u₂] (fun i => by fin_cases i <;> assumption))
    refine ⟨g 0, g 1, g 2, by simpa [Fin.sum_univ_three] using hg, fun h => hi ?_⟩
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  obtain ⟨x, y, z, hq, hxyz⟩ := dep v (I v) (J v) hv hIv hJv
  have hqA : x • A v + y • I (A v) + z • J (A v) = 0 := by
    have := congrArg A hq
    simpa only [map_add, map_smul, hAI, hAJ, map_zero] using this
  have span : ∀ u, V u → x • u + y • I u + z • J u = 0 := by
    intro u hu
    obtain ⟨α, β, γ, h, hnz⟩ := dep v (A v) u hv hAv hu
    have hγ : γ ≠ 0 := by
      intro hγ
      rw [hγ, zero_smul, add_zero] at h
      by_cases hβ : β = 0
      · rw [hβ, zero_smul, add_zero] at h
        exact hnz ⟨(smul_eq_zero.1 h).resolve_right hv0, hβ, hγ⟩
      · refine hne (-(β⁻¹ * α)) ?_
        have : β • A v = -(α • v) := eq_neg_of_add_eq_zero_right h
        rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    have hu' : u = -(γ⁻¹ • (α • v + β • A v)) := by
      have : γ • u = -(α • v + β • A v) := eq_neg_of_add_eq_zero_right h
      rw [← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hγ, one_smul]
    have key : x • (α • v + β • A v) + y • I (α • v + β • A v) + z • J (α • v + β • A v) = 0 := by
      have e : x • (α • v + β • A v) + y • I (α • v + β • A v) + z • J (α • v + β • A v)
          = α • (x • v + y • I v + z • J v) + β • (x • A v + y • I (A v) + z • J (A v)) := by
        simp only [map_add, map_smul, smul_add, smul_smul]
        rw [mul_comm x α, mul_comm x β, mul_comm y α, mul_comm y β, mul_comm z α, mul_comm z β]
        abel
      rw [e, hq, hqA, smul_zero, smul_zero, add_zero]
    rw [hu']
    simp only [map_neg, map_smul, smul_neg]
    rw [← neg_add, ← neg_add, smul_comm x, smul_comm y, smul_comm z, ← smul_add, ← smul_add, key, smul_zero, neg_zero]
  have inj : ∀ u : M, J (I u) = 0 → u = 0 := by
    intro u hu
    have h5 : n • I u = 0 := by rw [← hJ, hu, map_zero]
    have h6 : I u = 0 := (smul_eq_zero.1 h5).resolve_left hn
    have h7 : m • u = 0 := by rw [← hI, h6, map_zero]
    exact (smul_eq_zero.1 h7).resolve_left hm
  have hJI : J (I v) ≠ 0 := fun h => hv0 (inj v h)
  have hz : z = 0 := by
    have a1 := span (I v) hIv
    have a2 : x • I v + y • I (I v) + z • I (J v) = 0 := by
      have := congrArg I hq
      simpa only [map_add, map_smul, map_zero] using this
    rw [hIJ, smul_neg] at a2
    have a3 : (2 * z) • J (I v) = 0 := by
      have : (x • I v + y • I (I v) + z • J (I v)) - (x • I v + y • I (I v) + -(z • J (I v))) = 0 := by rw [a1, a2, sub_zero]
      rw [two_mul, add_smul, ← this]
      abel
    exact (mul_eq_zero.1 ((smul_eq_zero.1 a3).resolve_right hJI)).resolve_left h2
  have hy : y = 0 := by
    have a1 := span (J v) hJv
    have a2 : x • J v + y • J (I v) + z • J (J v) = 0 := by
      have := congrArg J hq
      simpa only [map_add, map_smul, map_zero] using this
    rw [hIJ, smul_neg] at a1
    have a3 : (2 * y) • J (I v) = 0 := by
      have : (x • J v + y • J (I v) + z • J (J v)) - (x • J v + -(y • J (I v)) + z • J (J v)) = 0 := by rw [a1, a2, sub_zero]
      rw [two_mul, add_smul, ← this]
      abel
    exact (mul_eq_zero.1 ((smul_eq_zero.1 a3).resolve_right hJI)).resolve_left h2
  rw [hy, hz, zero_smul, zero_smul, add_zero, add_zero] at hq
  exact hxyz ⟨(smul_eq_zero.1 hq).resolve_right hv0, hy, hz⟩

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)

theorem pt_zero_zero_eq_one : E.C.pt 0 (0 : ℂ_[l]) = 1 := by
  have := norm_discPoint_sub_one E.C (0 : ℂ_[l])
  rw [norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

theorem theta_lg_eq_co_lg0 (z : E.toSv.Z) : P.θ (E.V.lg (0, 0) z) = E.C.co (lg0 E.toSv z) 0 (-1) := by
  rw [((E.V.pe (0, 0)).2 z).2.1]
  simp [po]

theorem lg0_eq_zero_iff_theta_lg_eq_zero (z : E.toSv.Z) : lg0 E.toSv z = 0 ↔ P.θ (E.V.lg (0, 0) z) = 0 := by
  rw [theta_lg_eq_co_lg0]
  constructor
  · intro h
    rw [h, map_zero]
    rfl
  · intro h
    obtain ⟨u, hu, hg⟩ := exists_principalUnit_eq_unitClass E.C.toCe Pf.hN1 (E.toSv.at z 0) (z.1 0).2
    have hw : lg0 E.toSv z = E.C.h (lo l u) := by
      show E.V.L (E.toSv.at z 0) = _
      rw [hg]
      exact E.V.md.2.2.1 u hu
    have hh : E.C.h (lg0 E.toSv z) = lg0 E.toSv z := by rw [hw, h_projection_idem]
    have h3 := one_add_eq_discPoint_of_gapPart_eq E.C (gamma_eq_singleton_zero E) hh
    rw [h, neg_zero, pt_zero_zero_eq_one] at h3
    simpa using h3

theorem lg0_galois_eq_zero {σ : Au l} (hσ : IsIsometryFixingField k σ) (z : E.toSv.Z) (h : lg0 E.toSv z = 0) : lg0 E.toSv (E.V.g σ z) = 0 := by
  rw [lg0_eq_zero_iff_theta_lg_eq_zero] at h ⊢
  rw [((E.V.pe (0, 0)).1 z).2.2 σ hσ, ((P.ga σ hσ).2.2.2.2 _).1, h, map_zero]

theorem exists_at_pow_smul_eq_zero_of_lg0_eq_zero (z : E.toSv.Z) (h : lg0 E.toSv z = 0) : ∃ c : ℕ, E.toSv.at (((l : ℚ_[l]) ^ c) • z) 0 = 0 := by
  have hq := bundledCover_splitting_padic_condition Pf.hL3 E.toSv
  obtain ⟨L0, hL0, hb⟩ := (Pf.hN3 l E.K E.C.toCe hq).2.2
  obtain ⟨c, M, hc⟩ := hb ‖levelParameter E z 0‖ (norm_levelParameter_lt_one E z 0)
  have hg := (at_mem_iff_norm_levelParameter_le E z 0 (norm_nonneg _)).2 le_rfl
  have h1 : L0 (E.toSv.at z 0) = 0 := by
    exact (log_eq_of_mem_filtration_one E.C.toCe E.V.L L0 E.V.md.2.2.1 hL0 (z.1 0).2).symm.trans h
  refine ⟨c, ?_⟩
  have h2 := (hc _ hg).2 h1
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact (ce_at_nsmul E.C.toCe _ _ _).trans h2

theorem exists_ne_zero_log_eq_zero : ∃ e : E.toSv.Z, e ≠ 0 ∧ lg0 E.toSv e = 0 := by
  have hp : l.Prime := Fact.out
  have hq := bundledCover_splitting_padic_condition Pf.hL3 E.toSv
  obtain ⟨c, hc⟩ : ∃ c : ℂ_[l], c = algebraMap ℚ_[l] ℂ_[l] ((l : ℚ_[l]) ^ 2) := ⟨_, rfl⟩
  have hcn : ‖c‖ = ((l : ℝ) ^ 2)⁻¹ := by rw [hc, norm_algebraMap', norm_pow, Padic.norm_p, inv_pow]
  have hlp : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hp.pos) 2
  have hc0 : c ≠ 0 := by
    rw [← norm_pos_iff, hcn]
    exact inv_pos.2 hlp
  have hck : c ∈ k.1 := by
    rw [hc]
    exact k.1.algebraMap_mem _
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := (Pf.hN3 l E.K E.C.toCe hq).2.1 (E.C.pt 0 c - 1) (by rw [norm_discPoint_sub_one, hcn])
  rw [norm_discPoint_sub_one, hcn] at hu1
  have hlt : ((l : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hp.one_lt) two_ne_zero)
  have hU : ‖u - 1‖ < 1 := lt_of_le_of_lt hu1 hlt
  obtain ⟨z, hz⟩ := exists_system_level_zero_eq E (g := E.C.toCe.cl u) (AddSubgroup.subset_closure ⟨u, ⟨hU, hU.le⟩, rfl⟩)
  have hlz : lg0 E.toSv z = E.C.pt 0 c - 1 := by
    show E.V.L (E.toSv.at z 0) = _
    rw [hz, E.V.md.2.2.1 u hU, hu2, projection_pt_sub_one E.C (gamma_eq_singleton_zero E)]
  have hθ : P.θ (E.V.lg (0, 0) z) = -c := by
    rw [theta_lg_eq_co_lg0, hlz, coeff_pt_sub_one]
    simp
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hθ
    exact hc0 (neg_eq_zero.1 hθ.symm)
  by_contra hno
  push_neg at hno
  refine hz0 ((Pf.hC2 l f 0 k ρ R E.K P E.D E.C E.V z).1 ⟨k, fun σ hσ _ => ?_⟩)
  by_contra hne
  refine hno (E.V.g σ z - z) (sub_ne_zero.2 hne) ((lg0_eq_zero_iff_theta_lg_eq_zero E _).2 ?_)
  rw [map_sub, map_sub, ((E.V.pe (0, 0)).1 z).2.2 σ hσ, ((P.ga σ hσ).2.2.2.2 _).1, hθ, map_neg, hσ.2 c hck, sub_self]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eq_zero_of_log_eq_zero_of_endo {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
    (hA : ∀ e : Fin 3 → E.toSv.Z, (∀ i, lg0 E.toSv (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) (e : E.toSv.Z) (h : lg0 E.toSv e = 0)
    (hI : ∀ i, lg0 E.toSv (Y.I i e) = 0) : e = 0 := by
  by_contra he
  obtain ⟨m, n, hm, hn, r0, r1, r2, -⟩ := quaternion_relations_on_cover (Y := Y)
  obtain ⟨c, hc⟩ := exists_at_pow_smul_eq_zero_of_lg0_eq_zero E e h
  have hl0 : ((l : ℚ_[l]) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  refine no_galois_stable_line E Y (((l : ℚ_[l]) ^ c) • e) (smul_ne_zero hl0 he) hc (fun σ hσ => ?_)
  have hcm := fun s => (Pf.hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).2.2.2.1 σ s hσ
  obtain ⟨d, hd⟩ := exists_eigenvalue_of_commute_anticommuting (Y.I 0) (Y.I 1) (E.V.g σ) (m : ℚ_[l]) (n : ℚ_[l]) two_ne_zero (Int.cast_ne_zero.2 hm) (Int.cast_ne_zero.2 hn)
    (fun x => by
      rw [Int.cast_smul_eq_zsmul]
      exact (LinearMap.congr_fun r0 x).trans (Module.End.intCast_apply (R := ℚ_[l]) m x))
    (fun x => by
      rw [Int.cast_smul_eq_zsmul]
      exact (LinearMap.congr_fun r1 x).trans (Module.End.intCast_apply (R := ℚ_[l]) n x))
    (fun x => LinearMap.congr_fun r2 x) (fun x => LinearMap.congr_fun (hcm 0).eq x) (fun x => LinearMap.congr_fun (hcm 1).eq x)
    (fun x => lg0 E.toSv x = 0) hA e he h (hI 0) (hI 1) (lg0_galois_eq_zero E hσ e h)
  exact ⟨d, by rw [map_smul, hd, smul_comm]⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas
