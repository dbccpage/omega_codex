import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem base_gauss_nonneg (S : W4Base p Cp G) (f : S.PS) : 0 ≤ S.gauss f :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a

theorem base_gauss_zero (S : W4Base p Cp G) : S.gauss 0 = 0 :=
  MvPowerSeries.gaussNorm_zero _ _ norm_zero

theorem gauss_classComponent_le_mul_snorm {S : W4Base p Cp G} (N : W4Norm S) (hnf : componentNormalForm S) (hexp : gaussNormMulExpEq S)
    {F : Subfield Cp} (hF : IsClosed (F : Set Cp)) (hF' : S.F' ≤ F) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {CF0 : ℝ}
    (hDec : ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (f a) ≤ CF0 * S.snorm (∑ b ∈ s, S.mono b (f b)))
    {z : S.Ainf} (hz : z ∈ S.A n F) (b : padicRationalSpace p S.h) :
    S.gauss (limitAlgebraClassComponent S b z) ≤ max CF0 0 * S.snorm z := by
  classical
  obtain ⟨s, u, hsu, hdist, rfl⟩ := hnf N F hF hF' n hT z hz
  have hsn0 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S (∑ c ∈ s, S.mono c (u c))
  have hsum : limitAlgebraClassComponent S b (∑ c ∈ s, S.mono c (u c)) =
      ∑ c ∈ s, (if c - b ∈ AddSubgroup.closure S.T then u c * S.expLin (S.lin (c - b)) else 0) := by
    rw [← classComponentHom_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [classComponentHom_apply, limitAlgebraClassComponent_mono]
  rw [hsum]
  by_cases hex : ∃ c ∈ s, c - b ∈ AddSubgroup.closure S.T
  · obtain ⟨c, hc, hcb⟩ := hex
    rw [Finset.sum_eq_single c]
    · rw [if_pos hcb, hexp N _ hcb _ (OP_le_OP_of_le S le_top (hsu c hc).2)]
      exact (hDec s u hsu hdist c hc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsn0)
    · intro c' hc' hne
      rw [if_neg]
      intro hc'b
      apply hne
      refine hdist c' hc' c hc ?_
      have : c' - c = (c' - b) - (c - b) := by abel
      rw [this]
      exact sub_mem hc'b hcb
    · intro h; exact absurd hc h
  · rw [Finset.sum_eq_zero, base_gauss_zero]
    · exact mul_nonneg (le_max_right _ _) hsn0
    · intro c hc
      rw [if_neg]
      exact fun h => hex ⟨c, hc, h⟩

theorem invariantComponentsBound_thm {S : W4Base p Cp G} {D : LeafData S} (hDesc : almostInvariantDescent D)
    (hDec : gaussFieldComponentBound S) (hR : gaussFieldCharacterEstimate S) (hK : KummerSupNormMultiplicative S) (hfix : fixedFieldFinite S)
    (hsn : supNormProperties D) (hnf : componentNormalForm S) (hexp : gaussNormMulExpEq S) (hactT : galoisPreservesSmallSubgroup S)
    (hactPS : actionPreservesGaussNorm S) (hactFix : subgroupPreservesFixedAlgebra D) (hord : orderModSmallSubgroup S)
    (hlow : lowOrderMemLattice S) : invariantComponentsBound D := by
  classical
  intro N hmono H hH
  obtain ⟨hFcl, hF'le, hFfin⟩ := hfix H hH
  obtain ⟨ν0, cR, hRH⟩ := hR N hmono H hH
  obtain ⟨CF0, hDecF⟩ := hDec N hmono (S.fix H) hFcl hF'le hFfin
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow : ∀ x y : ℝ, (p : ℝ) ^ x * (p : ℝ) ^ y = (p : ℝ) ^ (x + y) :=
    fun x y => (Real.rpow_add hp0 x y).symm
  set CF : ℝ := max CF0 1 with hCFdef
  have hCF1 : 1 ≤ CF := le_max_right _ _
  have hCF0 : 0 < CF := by linarith
  refine ⟨D.n0 + ν0, Nat.le_add_right _ _, CF, max 4 (cR + 4 + Real.logb p CF), ?_⟩
  intro b hb n hn x hx hx1 hσx
  have hb4 : 4 ≤ b := le_trans (le_max_left _ _) hb
  have hbR : cR + 4 + Real.logb p CF ≤ b := (le_max_right _ _).trans hb
  have hn0 : D.n0 ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn0 (D.n0_T ha)
  have hcl : IsClosed ((⊤ : Subfield Cp) : Set Cp) := by
    rw [Subfield.coe_top]; exact isClosed_univ
  have hKt := hK N ⊤ hcl le_top n hT
  set β : ℝ := (p : ℝ) ^ 2 * (p : ℝ) ^ (-b) with hβdef
  have hp2 : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := by norm_cast
  have hβe : β = (p : ℝ) ^ (2 + -b) := by rw [hβdef, hp2, hpow]
  have hβpos : 0 < β := by rw [hβe]; positivity
  have hβ2 : β ≤ (p : ℝ) ^ (-2 : ℝ) := by
    rw [hβe]; exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hβ1 : β ≤ 1 := hβ2.trans (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num))
  have hpb : (p : ℝ) ^ (-b) ≤ β := by
    rw [hβe]; exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hRb : (p : ℝ) ^ cR * (CF * β) ≤ (p : ℝ) ^ (-2 : ℝ) := by
    have hCFe : CF = (p : ℝ) ^ (Real.logb p CF) := (Real.rpow_logb hp0 (ne_of_gt hp1) hCF0).symm
    rw [hCFe, hβe, hpow, hpow]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  obtain ⟨k, hk, hk0, u, hu, hku⟩ := hDesc N hmono H hH n hn0 x hx hx1 ((p : ℝ) ^ (-b))
    (by positivity) hσx β hβpos
  rw [max_self] at hku
  have hgk := base_gauss_nonneg S k
  have hkt : k ∈ S.PolydiscTateAlgebra ⊤ := OP_le_OP_of_le S le_top hk
  set K0 := S.mono 0 k with hK0def
  have hK0F : K0 ∈ S.A n (S.fix H) := mono_mem_A S (zero_mem _) hk
  have hK0 : K0 ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hK0F
  have hut : u ∈ S.A n ⊤ := S.levelAlgebra_mono_subfield n le_top hu
  set err := K0 * x - u with herrdef
  have herr : err ∈ S.A n ⊤ := sub_mem (mul_mem hK0 hx) hut
  have hsnK0 : S.snorm K0 = S.gauss k := hKt.2.1 k hkt
  have hsnu : S.snorm u ≤ S.gauss k := by
    have : u = K0 * x - err := by rw [herrdef]; ring
    rw [this]
    refine (supNormProperties_sub_le hsn N hn0 (mul_mem hK0 hx) herr).trans (max_le ?_ ?_)
    · rw [hKt.1 _ hK0 _ hx, hsnK0]
      exact (mul_le_mul_of_nonneg_left hx1 hgk).trans (by rw [mul_one])
    · exact hku.trans ((mul_le_mul_of_nonneg_left hβ1 hgk).trans (by rw [mul_one]))
  obtain ⟨s, uc, hsu, hdist, hurep⟩ := hnf N (S.fix H) hFcl hF'le n hT u hu
  have hsn0 : ∀ z, 0 ≤ S.snorm z := fun z => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S z
  have hhigh : ∀ a ∈ s, (p : ℚ_[p]) ^ (ν0 - 1) • a ∉ S.T →
      S.gauss (uc a) ≤ (p : ℝ) ^ cR * (CF * β) * S.gauss k := by
    intro a ha hha
    obtain ⟨ν, hν0, hνT, hνT'⟩ := hord N a ν0 hha
    refine hRH a ν hν0 hνT hνT' (uc a) (hsu a ha).2 k hk hk0 (CF * β) ?_
    intro σ hσH hσa
    set K1 := S.mono 0 (S.semilinearActPowerSeries σ k) with hyp195
    have hK1 : D.actA σ K0 = K1 := by rw [hK0def, D.actA_mono, map_zero]
    have hK1t : K1 ∈ S.A n ⊤ := hK1 ▸ (hsn N n hn0).2.2.2.2.2 K0 hK0 σ
    have hgσk : S.gauss (S.semilinearActPowerSeries σ k) = S.gauss k := hactPS.1 σ k hkt
    have hσkt : S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra ⊤ := hactPS.2 σ ⊤ hcl (fun y _ => Subfield.mem_top _) k hkt
    have hsnK1 : S.snorm K1 = S.gauss k := by rw [hyp195, hKt.2.1 _ hσkt, hgσk]
    have hσu : D.actA σ u = ∑ b ∈ s, S.mono (S.act σ b) (S.semilinearActPowerSeries σ (uc b)) := by
      rw [hurep, map_sum]
      exact Finset.sum_congr rfl fun b _ => D.actA_mono σ b (uc b)
    have hwF : K0 * D.actA σ u - K1 * u ∈ S.A n (S.fix H) := by
      refine sub_mem (mul_mem hK0F (hactFix H σ hσH n u hu)) (mul_mem ?_ hu)
      rw [← hK1]; exact hactFix H σ hσH n K0 hK0F
    have hcomp : limitAlgebraClassComponent S a (K0 * D.actA σ u - K1 * u) =
        k * (S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a))) - S.semilinearActPowerSeries σ k * uc a := by
      rw [← classComponentHom_apply, map_sub, classComponentHom_apply, classComponentHom_apply, hK0def, hyp195,
        limitAlgebraClassComponent_mul0, limitAlgebraClassComponent_mul0, hurep, limitAlgebraClassComponent_sum S hdist ha, ← hurep, hσu,
        ← classComponentHom_apply, map_sum]
      congr 2
      rw [Finset.sum_eq_single a]
      · rw [classComponentHom_apply, limitAlgebraClassComponent_mono]
        split_ifs with h0
        · rfl
        · exact absurd (AddSubgroup.subset_closure hσa) h0
      · intro c hc hca
        rw [classComponentHom_apply, limitAlgebraClassComponent_mono]
        split_ifs with hc'
        swap; · rfl
        exfalso
        apply hca
        refine hdist c hc a ha ?_
        have h1 : S.act σ (c - a) ∈ AddSubgroup.closure S.T := by
          have : S.act σ (c - a) = (S.act σ c - a) - (S.act σ a - a) := by rw [map_sub]; abel
          rw [this]; exact sub_mem hc' (AddSubgroup.subset_closure hσa)
        have h2 := hactT σ⁻¹ _ h1
        have h3 : S.act σ⁻¹ (S.act σ (c - a)) = c - a := by
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rwa [h3] at h2
      · intro h; exact absurd ha h
    have hσx' : D.actA σ x ∈ S.A n ⊤ := (hsn N n hn0).2.2.2.2.2 x hx σ
    have hσerr : D.actA σ err ∈ S.A n ⊤ := (hsn N n hn0).2.2.2.2.2 err herr σ
    have hweq : K0 * D.actA σ u - K1 * u =
        K0 * (K1 * (D.actA σ x - x)) - K0 * D.actA σ err + K1 * err := by
      have : u = K0 * x - err := by rw [herrdef]; ring
      rw [this, map_sub, map_mul, hK1]; ring
    have hsnerr : S.snorm err ≤ S.gauss k * β := hku
    have hw : S.snorm (K0 * D.actA σ u - K1 * u) ≤ S.gauss k * S.gauss k * β := by
      rw [hweq]
      have m1 : K0 * (K1 * (D.actA σ x - x)) ∈ S.A n ⊤ :=
        mul_mem hK0 (mul_mem hK1t (sub_mem hσx' hx))
      have m2 : K0 * D.actA σ err ∈ S.A n ⊤ := mul_mem hK0 hσerr
      have m3 : K1 * err ∈ S.A n ⊤ := mul_mem hK1t herr
      refine ((hsn N n hn0).1 _ (sub_mem m1 m2) _ m3).trans (max_le ?_ ?_)
      · refine (supNormProperties_sub_le hsn N hn0 m1 m2).trans (max_le ?_ ?_)
        · rw [hKt.1 _ hK0 _ (mul_mem hK1t (sub_mem hσx' hx)), hKt.1 _ hK1t _ (sub_mem hσx' hx),
            hsnK0, hsnK1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hσx σ hσH).trans hpb) (mul_nonneg hgk hgk)
        · rw [hKt.1 _ hK0 _ hσerr, hsnK0, (hsn N n hn0).2.2.2.1 err herr σ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsnerr hgk
      · rw [hKt.1 _ hK1t _ herr, hsnK1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsnerr hgk
    have hdc := gauss_classComponent_le_mul_snorm N hnf hexp hFcl hF'le hT (hDecF n hT) hwF a
    rw [hcomp] at hdc
    have heq : S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a)) * k - uc a * S.semilinearActPowerSeries σ k =
        k * (S.semilinearActPowerSeries σ (uc a) * S.expLin (S.lin (S.act σ a - a))) - S.semilinearActPowerSeries σ k * uc a := by ring
    rw [heq, hgσk]
    calc _ ≤ max CF0 0 * S.snorm (K0 * D.actA σ u - K1 * u) := hdc
      _ ≤ CF * (S.gauss k * S.gauss k * β) :=
          mul_le_mul (max_le_max le_rfl zero_le_one) hw (hsn0 _) hCF0.le
      _ = CF * β * S.gauss k * S.gauss k := by ring
  set sl := s.filter (fun a => (p : ℚ_[p]) ^ (ν0 - 1) • a ∈ S.T) with hsl
  set sh := s.filter (fun a => ¬ (p : ℚ_[p]) ^ (ν0 - 1) • a ∈ S.T) with hsh
  have hsplit : u = ∑ a ∈ sl, S.mono a (uc a) + ∑ a ∈ sh, S.mono a (uc a) := by
    rw [hurep, hsl, hsh, Finset.sum_filter_add_sum_filter_not]
  have hshm : ∑ a ∈ sh, S.mono a (uc a) ∈ S.A n ⊤ :=
    sum_mono_mem_A S sh uc fun a ha =>
      ⟨(hsu a (Finset.mem_filter.mp ha).1).1, OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2⟩
  refine ⟨k, hk, hk0, ∑ a ∈ sl, S.mono a (uc a), ?_, ?_, ?_⟩
  · exact sum_mono_mem_A S sl uc fun a ha =>
      ⟨hlow D.n0 ν0 a D.n0_T (Finset.mem_filter.mp ha).2,
        OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2⟩
  · have e : K0 * x - ∑ a ∈ sl, S.mono a (uc a) = err + ∑ a ∈ sh, S.mono a (uc a) := by
      rw [herrdef, hsplit]; ring
    rw [e]
    refine ((hsn N n hn0).1 _ herr _ hshm).trans (max_le ?_ ?_)
    · exact hku.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hβ2 hgk)
    · have hM : 0 ≤ (p : ℝ) ^ cR * (CF * β) * S.gauss k := by positivity
      refine ((hsn N n hn0).2.2.2.2.1 sh uc
        (fun a ha => OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2) _ hM
        (fun a ha => hhigh a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)).trans ?_
      exact mul_le_mul_of_nonneg_right hRb hgk
  · have hM : 0 ≤ CF * S.gauss k := by positivity
    refine (hsn N n hn0).2.2.2.2.1 sl uc
      (fun a ha => OP_le_OP_of_le S le_top (hsu a (Finset.mem_filter.mp ha).1).2) _ hM ?_
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).1
    have h1 := hDecF n hT s uc hsu hdist a ha'
    rw [← hurep] at h1
    calc S.gauss (uc a) ≤ CF0 * S.snorm u := h1
      _ ≤ CF * S.snorm u := mul_le_mul_of_nonneg_right (le_max_left _ _) (hsn0 u)
      _ ≤ CF * S.gauss k := mul_le_mul_of_nonneg_left hsnu hCF0.le

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
