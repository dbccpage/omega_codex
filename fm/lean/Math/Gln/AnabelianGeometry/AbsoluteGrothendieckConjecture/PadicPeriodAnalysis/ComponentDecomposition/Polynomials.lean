import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ModuleProjectorStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentialSumProjectorModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem mono_mul_mono (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  simp only [W4Base.mono, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem gauss_C_eq_norm (c : Cp) : S.gauss (MvPowerSeries.C c) = ‖c‖ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C S.rad c

theorem C_mem_OP (c : Cp) : (MvPowerSeries.C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  ⟨MvPowerSeries.isRestricted_C S.rad c, fun _ => Subfield.mem_top _⟩

theorem mono_mem_levelAlgebra_top {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) {f : S.PS}
    (hf : f ∈ S.PolydiscTateAlgebra ⊤) : S.mono a f ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem scaledLatticeVector_mem (n : ℕ) (m : Fin S.h → ℤ) : scaledLatticeVector S n m ∈ S.lat n := by
  intro i
  have hp : p.Prime := Fact.out
  simp only [scaledLatticeVector, norm_mul, norm_zpow]
  have h1 : ‖(m i : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
  have h2 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  rw [h2, inv_zpow', neg_neg, zpow_natCast]
  calc (p : ℝ) ^ n * ‖(m i : ℚ_[p])‖ ≤ (p : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

theorem scaledLatticeVector_sub₄ (n : ℕ) (m m' : Fin S.h → ℤ) :
    scaledLatticeVector S n m - scaledLatticeVector S n m' = scaledLatticeVector S n (m - m') := by
  funext i; simp [scaledLatticeVector, mul_sub]

theorem scaledLatticeVector_injective (n : ℕ) : Function.Injective (scaledLatticeVector S n) := by
  intro m m' h
  funext i
  have hp : p.Prime := Fact.out
  have h1 := congrFun h i
  simp only [scaledLatticeVector] at h1
  have hne : (p : ℚ_[p]) ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact_mod_cast mul_left_cancel₀ hne h1

def levelScalarHom (C1 : Subfield Cp) (n : ℕ) : C1 →+* S.A n ⊤ where
  toFun c := ⟨S.mono 0 (MvPowerSeries.C (c : Cp)), mono_mem_levelAlgebra_top S (S.lat n).zero_mem
    (C_mem_OP S _)⟩
  map_one' := by
    apply Subtype.ext
    simp only [Subring.coe_one, map_one, W4Base.mono]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' a b := by
    apply Subtype.ext
    simp only [Subring.coe_mul, Subfield.coe_mul, map_mul]
    rw [mono_mul_mono, add_zero]
  map_zero' := by
    apply Subtype.ext
    simp [W4Base.mono]
  map_add' a b := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subfield.coe_add, map_add, W4Base.mono,
      AddMonoidAlgebra.single_add]

theorem scaledLatticeVector_scale (n k : ℕ) (hk : k ≤ n) (z : Fin S.h → ℤ) :
    scaledLatticeVector S n (fun i => (p : ℤ) ^ k * z i) = scaledLatticeVector S (n - k) z := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  funext i
  simp only [scaledLatticeVector]
  push_cast
  rw [← mul_assoc, ← zpow_natCast (p : ℚ_[p]) k, ← zpow_add₀ hp0]
  congr 2
  omega

theorem componentBoundIntExponents_of (h0 : spectralNormBasicProps S) (h2 : smallTranslationIsometry S) (h3 : fixedLevelComponentBound S)
    (h4a : charactersNearOneAreExp S) : componentBoundIntExponents S := by
  classical
  intro hW hmono
  obtain ⟨hnn, hadd, hsmul, _⟩ := h0 hW
  obtain ⟨m', hm'⟩ := h4a hW hmono
  obtain ⟨K3, hK3⟩ := h3 hW m'
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ S.h := one_le_pow₀ (by exact_mod_cast hp.one_le)
  refine ⟨|K3| * (p : ℝ) ^ S.h, ?_⟩
  intro C1 hC1 hCC1 hC1F hmo n hTn s cf hcf hdist m hm
  set x0 := ∑ m1 ∈ s, S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1)) with hx0
  have hx0n : 0 ≤ S.snorm x0 := hnn x0
  have hinj := scaledLatticeVector_injective S n
  have hinv : ∀ m1, Function.invFun (scaledLatticeVector S n) (scaledLatticeVector S n m1) = m1 :=
    fun m1 => Function.leftInverse_invFun hinj m1
  have hF3 : ∀ (s' : Finset (Fin S.h → ℤ)) (m0 : Fin S.h → ℤ), s' ⊆ s → m0 ∈ s' →
      (∀ m1 ∈ s', scaledLatticeVector S n m1 - scaledLatticeVector S n m0 ∈ S.lat m') →
      ‖cf m0‖ ≤ |K3| *
        S.snorm (∑ m1 ∈ s', S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1))) := by
    intro s' m0 hs' hm0 hcl
    have h := hK3 (s'.image (scaledLatticeVector S n))
      (fun b => MvPowerSeries.C (cf (Function.invFun (scaledLatticeVector S n) b))) (scaledLatticeVector S n m0)
      (by
        intro b hb
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hb
        exact hcl m1 hm1)
      (by
        intro b hb b' hb' hbb
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hb'
        rw [hdist m1 (hs' hm1) m2 (hs' hm2) hbb])
      (fun b _ => C_mem_OP S _) (scaledLatticeVector S n m0) (Finset.mem_image_of_mem _ hm0)
    rw [Finset.sum_image (fun a _ b _ h => hinj h), hinv, gauss_C_eq_norm] at h
    simp only [hinv] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self K3) (hnn _)
  by_cases hn : m' ≤ n
  swap
  ·
    have h := hF3 s m (Finset.Subset.refl _) hm (fun m1 _ =>
      S.lat_mono (by omega) (sub_mem (scaledLatticeVector_mem S n m1) (scaledLatticeVector_mem S n m)))
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx0n hp1) (abs_nonneg _)
  · set k := n - m' with hk
    obtain ⟨c0, hc00, hcn0⟩ := C_root S k
    set c : C1 := ⟨(c0 : Cp), hCC1 c0.2⟩ with hcdef
    have hc0 : c ≠ 0 := by
      intro h; apply hc00; apply Subtype.ext
      have := congrArg (fun z : C1 => (z : Cp)) h
      simpa [hcdef] using this
    have hcn : ‖c‖ ^ (p ^ k) = (p : ℝ)⁻¹ := hcn0
    letI := subfieldNontriviallyNormed S C1 hCC1
    letI : Module C1 (S.A n ⊤) := Module.compHom _ (levelScalarHom S C1 n)
    have hsm : ∀ (a : C1) (x : S.A n ⊤),
        ((a • x : S.A n ⊤) : S.Ainf) = S.mono 0 (MvPowerSeries.C (a : Cp)) * x := fun a x => rfl
    have hcnorm : ‖(c : Cp)‖ = (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) :=
      eq_rpow_neg_div_of_pow_eq_inv (norm_nonneg _) hcn
    have hc1 : ‖c‖ < 1 := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ ‖c‖ ^ (p ^ k) := one_le_pow₀ hge
      rw [hcn] at this
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      linarith
    have hpnC : ‖((p : ℕ) : C1)‖ = (p : ℝ)⁻¹ := by
      show ‖(((p : ℕ) : C1) : Cp)‖ = _
      push_cast; exact S.norm_p
    set φ : (Fin S.h → ℤ) → S.A n ⊤ := fun m1 =>
      ⟨S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1)),
        mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n m1) (C_mem_OP S _)⟩ with hφ
    have hY : ∀ Y : Fin S.h → C1, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
        S.snorm ((∑ m1 ∈ s, (∏ i, Y i ^ m1 i) • φ m1 : S.A n ⊤) : S.Ainf) ≤ S.snorm x0 := by
      intro Y hYc
      have hy : ∀ i, ‖((Y i : Cp)) - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - m')) := by
        intro i
        have := hYc i
        rw [← hcnorm]
        exact_mod_cast this
      obtain ⟨δ, δ', hδC, hδ'C, hδr, hδ'r, Yc, hYmul, hYT, hYvec⟩ :=
        hm' C1 hC1 hCC1 hC1F n hn hTn (fun i => (Y i : Cp)) (fun i => (Y i).2) hy
      have hF2 := h2 hW C1 hC1 hCC1 hC1F hmo n hTn δ δ' hδC hδ'C hδr hδ'r Yc hYmul hYT
        (s.image (scaledLatticeVector S n)) (fun b => cf (Function.invFun (scaledLatticeVector S n) b))
        (by
          intro b hb
          obtain ⟨m1, _, rfl⟩ := Finset.mem_image.mp hb
          exact scaledLatticeVector_mem S n m1)
        (by
          intro b hb
          obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hb
          rw [hinv]; exact hcf m1 hm1)
      rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_image (fun a _ b _ h => hinj h)]
        at hF2
      simp only [hinv, hYvec] at hF2
      apply le_of_eq
      rw [hx0, ← hF2]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [hsm, hφ]
      simp only
      rw [mono_mul_mono, zero_add, ← map_mul]
      congr 2
      push_cast
      rfl
    have key := classProjectorBoundModule_thm C1 (S.A n ⊤) (fun x => S.snorm (x : S.Ainf))
      (fun x => hnn _) (fun x y => hadd n x x.2 y y.2)
      (fun a x => by
        show S.snorm ((a • x : S.A n ⊤) : S.Ainf) ≤ ‖a‖ * S.snorm x
        rw [hsm, hsmul n x x.2 (a : Cp)]; rfl)
      (exists_residue_avoiding_finset_of_le S C1 hCC1) p hp hpnC k S.h c hc0 hc1 (le_of_eq hcn.symm) s φ (S.snorm x0) hY m
    have hsub : ∀ m1 ∈ s.filter (fun m1 => ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m1 i - m i),
        scaledLatticeVector S n m1 - scaledLatticeVector S n m ∈ S.lat m' := by
      intro m1 hm1
      rw [Finset.mem_filter] at hm1
      choose z hz using hm1.2
      have : m1 - m = fun i => (p : ℤ) ^ k * z i := by
        funext i; rw [Pi.sub_apply, hz i]; push_cast; ring
      rw [scaledLatticeVector_sub₄, this, scaledLatticeVector_scale S n k (by omega)]
      have : n - k = m' := by omega
      rw [this]; exact scaledLatticeVector_mem S m' z
    have h := hF3 _ m (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨hm, fun i => by simp⟩) hsub
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : (∑ m1 ∈ s.filter (fun m1 => ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m1 i - m i),
        S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1))) =
        ((∑ m1 ∈ s.filter (fun m1 => ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m1 i - m i), φ m1 : S.A n ⊤) :
          S.Ainf) := by
      rw [AddSubmonoidClass.coe_finsetSum]
    rw [e]
    exact key

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
