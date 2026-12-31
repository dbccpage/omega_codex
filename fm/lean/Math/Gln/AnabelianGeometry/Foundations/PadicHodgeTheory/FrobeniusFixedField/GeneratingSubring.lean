import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.TeichmullerConstants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeneratorPowerNorms
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.WittApproximation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace LtL_P4_R
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K LtL_P4_S LtL_P4_T
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

def S0 (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) : Subring R :=
  Subring.closure (insert (D.al (l : k.1)⁻¹) (Set.range fun b => (te b : R)))

theorem teichmuller_mem_generatingSubring (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (b : O) : (te b : R) ∈ S0 D te :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, rfl⟩)

theorem al_prime_inv_mem_generatingSubring (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) : D.al (l : k.1)⁻¹ ∈ S0 D te :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem norm_al_sub_al (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a b : k.1) :
    ‖D.al a - D.al b‖ = ‖((a - b : k.1) : ℂ_[l])‖ * ‖(1 : R)‖ := by
  rw [← (D.nr 1).1 (a - b), mul_one, map_sub]

theorem l_ne (k : FinitePadicSubfield l) : (l : k.1) ≠ 0 := by
  intro h
  have h' : ((l : k.1) : ℂ_[l]) = 0 := by rw [h]; rfl
  push_cast at h'
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h')

theorem tendsto_appr_al (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (u : ℤ_[l]) :
    Tendsto (fun N => ((PadicInt.appr u N : ℕ) : R)) atTop (𝓝 (D.al (algebraMap ℚ_[l] k.1 (u : ℚ_[l])))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ N, ‖((PadicInt.appr u N : ℕ) : R) - D.al (algebraMap ℚ_[l] k.1 (u : ℚ_[l]))‖ ≤
      ((l : ℝ) ^ N)⁻¹ * ‖(1 : R)‖ := by
    intro N
    have e : ((PadicInt.appr u N : ℕ) : R) = D.al ((PadicInt.appr u N : ℕ) : k.1) := by simp
    rw [e, norm_al_sub_al]
    gcongr
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr (PadicInt.appr_spec N u)
    have e2 : ((((PadicInt.appr u N : ℕ) : k.1) - algebraMap ℚ_[l] k.1 (u : ℚ_[l]) : k.1) : ℂ_[l]) =
        -(algebraMap ℚ_[l] ℂ_[l] ((u - (PadicInt.appr u N : ℤ_[l]) : ℤ_[l]) : ℚ_[l])) := by
      rw [PadicInt.coe_sub, map_sub]
      have e4 : (((PadicInt.appr u N : ℕ) : k.1) : ℂ_[l]) = ((PadicInt.appr u N : ℕ) : ℂ_[l]) := by simp
      have e5 : ((algebraMap ℚ_[l] k.1 (u : ℚ_[l]) : k.1) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (u : ℚ_[l]) := rfl
      rw [show ((((PadicInt.appr u N : ℕ) : k.1) - algebraMap ℚ_[l] k.1 (u : ℚ_[l]) : k.1) : ℂ_[l]) =
        (((PadicInt.appr u N : ℕ) : k.1) : ℂ_[l]) - ((algebraMap ℚ_[l] k.1 (u : ℚ_[l]) : k.1) : ℂ_[l]) from rfl, e4, e5]
      simp
    rw [e2, norm_neg]
    have e3 : ‖algebraMap ℚ_[l] ℂ_[l] ((u - (PadicInt.appr u N : ℤ_[l]) : ℤ_[l]) : ℚ_[l])‖ =
        ‖u - (PadicInt.appr u N : ℤ_[l])‖ := by
      rw [PadicInt.norm_def]; exact PadicComplex.norm_extends' (p := l) _
    rw [e3]
    simpa [_root_.zpow_neg, zpow_natCast] using h
  refine squeeze_zero (fun N => norm_nonneg _) hb ?_
  have : Tendsto (fun N : ℕ => ((l : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    exact (tendsto_pow_atTop_atTop_of_one_lt hl).inv_tendsto_atTop
  simpa using this.mul_const ‖(1 : R)‖

theorem al_padicInt_mem_closure (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (u : ℤ_[l]) :
    D.al (algebraMap ℚ_[l] k.1 (u : ℚ_[l])) ∈ (S0 D te).topologicalClosure :=
  mem_closure_of_tendsto (tendsto_appr_al D u) (Eventually.of_forall fun _ => natCast_mem _ _)

theorem exists_eq_prime_inv_pow_mul_padicInt (_k : FinitePadicSubfield l) (c : ℚ_[l]) : ∃ (m : ℕ) (u : ℤ_[l]), c = ((l : ℚ_[l])⁻¹) ^ m * (u : ℚ_[l]) := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hu : ‖(l : ℚ_[l]) ^ m * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hm.le
  refine ⟨m, ⟨_, hu⟩, ?_⟩
  show c = _ * ((l : ℚ_[l]) ^ m * c)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl0, one_pow, one_mul]

theorem al_padic_mem_closure (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (c : ℚ_[l]) :
    D.al (algebraMap ℚ_[l] k.1 c) ∈ (S0 D te).topologicalClosure := by
  obtain ⟨m, u, rfl⟩ := exists_eq_prime_inv_pow_mul_padicInt k c
  rw [map_mul, map_mul, map_pow, map_pow, map_inv₀, map_natCast]
  refine Subring.mul_mem _ (Subring.pow_mem _ (Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te)) _) (al_padicInt_mem_closure D te u)

theorem ringHom_fixes_al_prime_inv (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (F : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure)
    (h : D.al (l : k.1)⁻¹ ∈ (S0 D te).topologicalClosure) : F ⟨_, h⟩ = ⟨_, h⟩ := by
  have h1 : ((l : ℕ) : (S0 D te).topologicalClosure) * ⟨_, h⟩ = 1 := by
    apply Subtype.ext
    push_cast
    rw [show ((l : ℕ) : R) = D.al (l : k.1) by simp, ← map_mul, mul_inv_cancel₀ (l_ne k), map_one]
  have h2 : ((l : ℕ) : (S0 D te).topologicalClosure) * F ⟨_, h⟩ = 1 := by
    rw [← map_natCast F, ← map_mul, h1, map_one]
  calc F ⟨_, h⟩ = F ⟨_, h⟩ * (((l : ℕ) : (S0 D te).topologicalClosure) * ⟨_, h⟩) := by rw [h1, mul_one]
    _ = (((l : ℕ) : (S0 D te).topologicalClosure) * F ⟨_, h⟩) * ⟨_, h⟩ := by ring
    _ = ⟨_, h⟩ := by rw [h2, one_mul]

theorem continuous_ringHom_fixes_padicInt (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (F : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure)
    (hF : Continuous F) (u : ℤ_[l]) : F ⟨_, al_padicInt_mem_closure D te u⟩ = ⟨_, al_padicInt_mem_closure D te u⟩ := by
  have ht : Tendsto (fun N => ((PadicInt.appr u N : ℕ) : (S0 D te).topologicalClosure)) atTop
      (𝓝 ⟨_, al_padicInt_mem_closure D te u⟩) := by
    rw [tendsto_subtype_rng]
    simpa using tendsto_appr_al D u
  have h2 := (hF.tendsto _).comp ht
  simp only [Function.comp_def, map_natCast] at h2
  exact tendsto_nhds_unique h2 ht

theorem continuous_ringHom_fixes_padic (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (F : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure)
    (hF : Continuous F) (c : ℚ_[l]) : F ⟨_, al_padic_mem_closure D te c⟩ = ⟨_, al_padic_mem_closure D te c⟩ := by
  obtain ⟨m, u, hc⟩ := exists_eq_prime_inv_pow_mul_padicInt k c
  have hli := Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te)
  have e : (⟨_, al_padic_mem_closure D te c⟩ : (S0 D te).topologicalClosure) = (⟨_, hli⟩ : (S0 D te).topologicalClosure) ^ m *
      ⟨_, al_padicInt_mem_closure D te u⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀, map_natCast]
  rw [e, map_mul, map_pow, ringHom_fixes_al_prime_inv D te F hli, continuous_ringHom_fixes_padicInt D te F hF u]

theorem bdd (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (F : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure)
    (hF : Continuous F) : ∃ C > (0 : ℝ), ∀ y : (S0 D te).topologicalClosure, ‖(F y : R)‖ ≤ C * ‖(y : R)‖ := by
  have hc0 := (Metric.continuous_iff.mp hF) 0 1 one_pos
  obtain ⟨δ, hδ, hδF⟩ := hc0
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  refine ⟨l / δ, by positivity, fun y => ?_⟩
  rcases eq_or_ne (y : R) 0 with hy | hy
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero]; simp
  have hyp : 0 < ‖(y : R)‖ := norm_pos_iff.mpr hy
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (div_pos hyp hδ) hl
  set m : ℤ := n + 1 with hm
  set c : ℚ_[l] := (l : ℚ_[l]) ^ m with hc
  set z : (S0 D te).topologicalClosure := ⟨_, al_padic_mem_closure D te c⟩ * y with hz
  have hcn : ‖((algebraMap ℚ_[l] k.1 c : k.1) : ℂ_[l])‖ = ((l : ℝ) ^ m)⁻¹ := by
    rw [LtL_P2_E.coe_alg]
    have : ‖algebraMap ℚ_[l] ℂ_[l] c‖ = ‖c‖ := PadicComplex.norm_extends' (p := l) c
    rw [this, hc, norm_zpow, Padic.norm_p, inv_zpow]
  have hzn : ‖(z : R)‖ = ((l : ℝ) ^ m)⁻¹ * ‖(y : R)‖ := by
    rw [hz, Subring.coe_mul, (D.nr _).1, hcn]
  have hlm : (0 : ℝ) < (l : ℝ) ^ m := zpow_pos (by positivity) m
  have hzδ : dist z 0 < δ := by
    rw [dist_zero_right]
    show ‖(z : R)‖ < δ
    rw [hzn, inv_mul_lt_iff₀ hlm]
    rw [div_lt_iff₀ hδ] at hn2
    exact hn2
  have hFz := hδF z hzδ
  rw [map_zero, dist_zero_right] at hFz
  have hFz' : ‖(F z : R)‖ = ((l : ℝ) ^ m)⁻¹ * ‖(F y : R)‖ := by
    rw [hz, map_mul, continuous_ringHom_fixes_padic D te F hF c, Subring.coe_mul, (D.nr _).1, hcn]
  have h1 : ‖(F z : R)‖ < 1 := hFz
  rw [hFz', inv_mul_lt_iff₀ hlm, mul_one] at h1
  have h2 : (l : ℝ) ^ m ≤ l / δ * ‖(y : R)‖ := by
    rw [hm, zpow_add_one₀ (by positivity)]
    rw [le_div_iff₀ hδ] at hn1
    calc (l : ℝ) ^ n * l = l * (l ^ n) := mul_comm _ _
      _ ≤ l * (‖(y : R)‖ / δ) := by gcongr; rw [le_div_iff₀ hδ]; exact hn1
      _ = l / δ * ‖(y : R)‖ := by ring
  linarith

theorem te_mem_topologicalClosure (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (b : O) : (te b : R) ∈ (S0 D te).topologicalClosure :=
  Subring.le_topologicalClosure _ (teichmuller_mem_generatingSubring D te b)

theorem eq_cl (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (F G : (S0 D te).topologicalClosure →+* R)
    (hF : Continuous F) (hG : Continuous G)
    (h1 : F ⟨_, Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te)⟩ = G ⟨_, Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te)⟩)
    (h2 : ∀ b, F ⟨_, te_mem_topologicalClosure D te b⟩ = G ⟨_, te_mem_topologicalClosure D te b⟩) (y : (S0 D te).topologicalClosure) : F y = G y := by
  have hS : ∀ x ∈ S0 D te, ∀ h : x ∈ (S0 D te).topologicalClosure, F ⟨x, h⟩ = G ⟨x, h⟩ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      intro h
      rcases hx with rfl | ⟨b, rfl⟩
      · exact h1
      · exact h2 b
    | zero => intro h; exact (map_zero F).trans (map_zero G).symm
    | one => intro h; exact (map_one F).trans (map_one G).symm
    | add x y hx hy ihx ihy =>
      intro h
      have e : (⟨x + y, h⟩ : (S0 D te).topologicalClosure) = ⟨x, Subring.le_topologicalClosure _ hx⟩ + ⟨y, Subring.le_topologicalClosure _ hy⟩ := rfl
      rw [e, map_add, map_add, ihx, ihy]
    | neg x hx ihx =>
      intro h
      have e : (⟨-x, h⟩ : (S0 D te).topologicalClosure) = -⟨x, Subring.le_topologicalClosure _ hx⟩ := rfl
      rw [e, map_neg, map_neg, ihx]
    | mul x y hx hy ihx ihy =>
      intro h
      have e : (⟨x * y, h⟩ : (S0 D te).topologicalClosure) = ⟨x, Subring.le_topologicalClosure _ hx⟩ * ⟨y, Subring.le_topologicalClosure _ hy⟩ := rfl
      rw [e, map_mul, map_mul, ihx, ihy]
  set T : Set (S0 D te).topologicalClosure := {z | F z = G z} with hT
  have hTc : IsClosed T := isClosed_eq hF hG
  set S' : Set (S0 D te).topologicalClosure := Subtype.val ⁻¹' (S0 D te : Set R) with hS'
  have hS'T : S' ⊆ T := fun z hz => by
    have := hS z.1 hz z.2
    exact this
  have hy : y ∈ closure S' := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have : Subtype.val '' S' = (S0 D te : Set R) := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, Subring.le_topologicalClosure _ hx⟩, hx, rfl⟩
    rw [Set.mem_preimage]
    have h' : y.1 ∈ closure (S0 D te : Set R) := y.2
    convert h' using 2
  exact closure_minimal hS'T hTc hy
end LtL_P4_R
end PadicSections.G.LocalCurveModels
