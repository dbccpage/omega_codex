import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementSections
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.LocalIntegral
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaussianPairInduction
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.G4 ArchimedeanWhittakerTheory.GodementSections.G1 MvPolynomial
variable {n : ℕ} {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ}
theorem e_add {f f' : Fn n} (h : E l μ f) (h' : E l μ f') : E l μ (f + f') := by
  obtain ⟨hs, d, p, -, hp⟩ := h
  obtain ⟨hs', d', p', -, hp'⟩ := h'
  refine ⟨⟨hs.1.add hs'.1, fun b g hb => ?_⟩, _, p + p', le_rfl, fun k hk => ?_⟩
  · show f _ + f' _ = _ * (f g + f' g)
    rw [hs.2 b g hb, hs'.2 b g hb]; ring
  · show f k + f' k = _
    rw [hp k hk, hp' k hk, ev_add]
theorem e_smul (c : ℂ) {f : Fn n} (h : E l μ f) : E l μ (c • f) := by
  obtain ⟨hs, d, p, -, hp⟩ := h
  refine ⟨⟨continuous_const.mul hs.1, fun b g hb => ?_⟩, _, C c * p, le_rfl, fun k hk => ?_⟩
  · show c * f _ = _ * (c * f g)
    rw [hs.2 b g hb]; ring
  · show c * f k = _
    rw [hp k hk, ev_mul, ev_C]
theorem e_zero : E l μ (0 : Fn n) :=
  ⟨⟨continuous_const, fun b g hb => by simp⟩, _, 0, le_rfl, fun k hk => by simp [ev]⟩
theorem whittaker_gauge_add {W W' : Fn n} (h : WhittakerWithSharpGauge b α W) (h' : WhittakerWithSharpGauge b α W') : WhittakerWithSharpGauge b α (W + W') :=
  ⟨h.cont.add h'.cont, fun u hu g => by
    show W _ + W' _ = _ * (W g + W' g)
    rw [h.ne u hu, h'.ne u hu]; ring, fun ε hε N => by
    obtain ⟨c, hc⟩ := h.bd ε hε N
    obtain ⟨c', hc'⟩ := h'.bd ε hε N
    exact ⟨c + c', fun g => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hc g) (hc' g))⟩⟩
theorem whittaker_gauge_smul (a : ℂ) {W : Fn n} (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge b α (a • W) :=
  ⟨continuous_const.mul h.cont, fun u hu g => by
    show a * W _ = _ * (a * W g)
    rw [h.ne u hu]; ring, fun ε hε N => by
    obtain ⟨c, hc⟩ := h.bd ε hε N
    exact ⟨‖a‖ * c, fun g => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc g) (norm_nonneg _)⟩⟩
theorem whittaker_gauge_zero : WhittakerWithSharpGauge b α (0 : Fn n) :=
  ⟨continuous_const, fun u hu g => by simp, fun ε hε N => ⟨0, fun g => by simp⟩⟩
def IsInductivePair (b : Bool) (l : ℕ → ℤ) (μ : ℕ → ℂ) (α : ℝ) (n : ℕ) (u : Fn n × Fn n) : Prop :=
  E l μ u.1 ∧ WhittakerWithSharpGauge b α u.2 ∧ ∀ k ∈ MaximalCompactGL ℂ n, (rt k u.1, rt k u.2) ∈ S b l μ n
theorem isInductivePair_add {u v : Fn n × Fn n} (h : IsInductivePair b l μ α n u) (h' : IsInductivePair b l μ α n v) : IsInductivePair b l μ α n (u + v) :=
  ⟨e_add h.1 h'.1, whittaker_gauge_add h.2.1 h'.2.1, fun k hk => (S b l μ n).add_mem (h.2.2 k hk) (h'.2.2 k hk)⟩
theorem isInductivePair_smul (c : ℂ) {u : Fn n × Fn n} (h : IsInductivePair b l μ α n u) : IsInductivePair b l μ α n (c • u) :=
  ⟨e_smul c h.1, whittaker_gauge_smul c h.2.1, fun k hk => (S b l μ n).smul_mem c (h.2.2 k hk)⟩
theorem isInductivePair_zero : IsInductivePair b l μ α n 0 :=
  ⟨e_zero, whittaker_gauge_zero, fun k hk => (S b l μ n).zero_mem⟩
theorem isInductivePair_rank_zero : IsInductivePair b l μ α 0 (1, 1) := by
  have : IsEmpty (NP 0) := ⟨fun p => p.1.1.elim0⟩
  refine ⟨⟨⟨continuous_const, fun b g hb => by simp⟩, 0, 1, by simp, fun k hk => by simp [ev]⟩,
    ⟨continuous_const, fun u hu g => by simp [supA, ps], fun ε hε N => ⟨1, fun g => by simp [gg]⟩⟩, fun k hk => ?_⟩
  exact Submodule.subset_span rfl
theorem augmentedMatrix_mul_right (h : G ℂ n) (y) (g k : G ℂ (n + 1)) : hy h y (g * k) = (of (hy h y g) * k.val : Matrix _ _ ℂ) := by
  unfold hy
  rw [Units.val_mul]
  exact (Matrix.mul_assoc _ _ _).symm
theorem rt_godementSection_eq_smul (hP : PGF) {χ : ℂ → ℂ} (hq : IsQuasiCharacter₂ χ) (f W : Fn n) {Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ} (hΦ : PG Φ)
    {k : G ℂ (n + 1)} (hk : k ∈ MaximalCompactGL ℂ (n + 1)) : ∃ Φ', PG Φ' ∧ ∃ c : ℂ,
      (rt k (GodementSection χ f Φ), rt k (God b χ W Φ)) = c • (GodementSection χ f Φ', God b χ W Φ') := by
  have h1 := ((hP.2 n (n + 1)).1 Φ hΦ).2.1 1 (one_mem _) k hk
  have e0 : ∀ x : Fin n → Fin (n + 1) → ℂ, ((1 : G ℂ n).val * of x * k.val : Matrix _ _ ℂ) = (of x * k.val : Matrix _ _ ℂ) := fun x => by
    rw [Units.val_one, Matrix.one_mul]
  simp only [e0] at h1
  let Φ' : (Fin n → Fin (n + 1) → ℂ) → ℂ := fun x => Φ (of x * k.val : Matrix _ _ ℂ)
  have e : ∀ (h : G ℂ n) y (g : G ℂ (n + 1)), Φ (hy h y (g * k)) = Φ' (hy h y g) := fun h y g => by
    show Φ _ = Φ _
    rw [augmentedMatrix_mul_right]
  let c : ℂ := χ (dt k) * ab (dt k) (n / 2)
  have sc : ∀ g : G ℂ (n + 1), χ (dt (g * k)) * ab (dt (g * k)) (n / 2) = c * (χ (dt g) * ab (dt g) (n / 2)) := fun g => by
    show _ = χ (dt k) * ab (dt k) (n / 2) * _
    rw [dt_map_mul, hq.mul _ _ (determinant_ne_zero g) (determinant_ne_zero k), ab_mul]; ring
  have A : rt k (GodementSection χ f Φ) = c • GodementSection χ f Φ' := funext fun g => by
    show GodementSection χ f Φ (g * k) = c * GodementSection χ f Φ' g
    unfold GodementSection
    simp only [e]
    rw [sc g]; ring
  have B : rt k (God b χ W Φ) = c • God b χ W Φ' := funext fun g => by
    show God b χ W Φ (g * k) = c * God b χ W Φ' g
    unfold God
    simp only [e]
    rw [sc g]; ring
  exact ⟨Φ', h1, c, by rw [A, B]; rfl⟩
theorem isInductivePair_godementSection (hI : IwasawaMeasureFormula) (hP : PGF) (hG : GS) (hS : Sm α μ (n + 1)) {u : Fn n × Fn n} (hu : u ∈ S b l μ n) (hp : IsInductivePair b l μ α n u)
    {Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ} (hΦ : PG Φ) :
    IsInductivePair b l μ α (n + 1) (GodementSection (chC (l n) (μ n)) u.1 Φ, God b (chC (l n) (μ n)) u.2 Φ) := by
  obtain ⟨T, hT⟩ := ((hP.2 n (n + 1)).1 Φ hΦ).1
  refine ⟨⟨?_, exists_pk_godementSection hI hP hS hp.1.1 hΦ⟩, ?_, fun k hk => ?_⟩
  · rw [← hT]; exact (hG n l μ α _ T hS hp.1.1).1
  · have := ArchimedeanWhittakerTheory.GaugeTorusIntegral.Wh_God_of_Wh hI (ArchimedeanWhittakerTheory.GaugeTorusIntegral.XC_ch_re GindikinKarpelevichCone.cfC (l n) (μ n)) (hS.2.2 n (by omega)) hp.2.1 T
    rw [hT] at this
    exact this
  · obtain ⟨Φ', h', c, e⟩ := rt_godementSection_eq_smul (b := b) hP (GindikinKarpelevichCone.cfC.qc (l n) (μ n)) u.1 u.2 hΦ hk
    show (rt k (GodementSection (chC (l n) (μ n)) u.1 Φ), rt k (God b (chC (l n) (μ n)) u.2 Φ)) ∈ S b l μ (n + 1)
    erw [e]
    exact (S b l μ (n + 1)).smul_mem c (Submodule.subset_span ⟨u, hu, Φ', h', rfl⟩)
theorem sB0 (hI : IwasawaMeasureFormula) (hP : PGF) (hG : GS) : SB := by
  intro b l μ α n
  induction n with
  | zero =>
    intro hS u hu
    rw [S] at hu
    refine Submodule.span_induction (p := fun x _ => IsInductivePair b l μ α 0 x) (fun x hx => ?_) isInductivePair_zero
      (fun x y _ _ hx hy => isInductivePair_add hx hy) (fun c x _ hx => isInductivePair_smul c hx) hu
    rw [Set.mem_singleton_iff.1 hx]
    exact isInductivePair_rank_zero
  | succ n ih =>
    intro hS u hu
    have hS' : Sm α μ n := ⟨hS.1, hS.2.1, fun a ha => hS.2.2 a (by omega)⟩
    rw [S] at hu
    refine Submodule.span_induction (p := fun x _ => IsInductivePair b l μ α (n + 1) x) (fun x hx => ?_) isInductivePair_zero
      (fun x y _ _ hx hy => isInductivePair_add hx hy) (fun c x _ hx => isInductivePair_smul c hx) hu
    obtain ⟨v, hv, Φ, hΦ, rfl⟩ := hx
    exact isInductivePair_godementSection hI hP hG hS hv (ih hS' v hv) hΦ
end CyclicBaseChange.I.GaussianPairInduction
end
end
section
namespace CyclicBaseChange.I
theorem gS (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : GS := GaussianPairInduction.gS0 hI
theorem sB (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hG : GS) : SB := GaussianPairInduction.sB0 hI hP hG
end CyclicBaseChange.I
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.IntegralRepresentationProducts
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections GaussianPairInduction
open SymplecticTransfer (rt)
variable {n m : ℕ}
theorem s_congr {b : Bool} {l l2 : ℕ → ℤ} {μ μ2 : ℕ → ℂ} : ∀ n, (∀ a < n, l a = l2 a ∧ μ a = μ2 a) → S b l μ n = S b l2 μ2 n
  | 0, _ => by simp only [S]
  | n + 1, h => by
    have e := s_congr (b := b) n fun a ha => h a (by omega)
    have := h n (by omega)
    simp only [S, e, this.1, this.2]
theorem godementWhittaker_add (hI : IwasawaMeasureFormula) {b : Bool} {χ : ℂ → ℂ} {ν α : ℝ} {W W' : Fn n} (hχ : ArchimedeanWhittakerTheory.GaugeTorusIntegral.IsQuasiCharacterOfExponent χ ν) (a : WhittakerWithSharpGauge b α W) (a' : WhittakerWithSharpGauge b α W')
    (Φ : SchwartzMatrixSpace ℂ n (n + 1)) : God b χ (W + W') Φ = God b χ W Φ + God b χ W' Φ := by
  funext g
  obtain ⟨c, -, hc⟩ := ArchimedeanWhittakerTheory.GaugeTorusIntegral.godement_integral_unfolding hI ℂ n
  have h := hc b χ ν α W Φ g hχ a
  have h' := hc b χ ν α W' Φ g hχ a'
  rw [Pi.add_apply, (hc b χ ν α (W + W') Φ g hχ (whittaker_gauge_add a a')).2, h.2, h'.2, ← mul_add, ← mul_add, ← integral_add h.1 h'.1]
  congr 3
  funext t
  simp only [Pi.add_apply]; ring
theorem godementWhittaker_smul (b : Bool) (χ : ℂ → ℂ) (c : ℂ) (W : Fn n) (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) :
    God b χ (c • W) Φ = c • God b χ W Φ := by
  funext g
  simp only [God, Pi.smul_apply, smul_eq_mul]
  rw [show (fun h => (∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * (c * W h⁻¹) * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) =
    fun h => c * ((∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) from funext fun h => by ring,
    integral_const_mul]
  ring
theorem godementWhittaker_zero (b : Bool) (χ : ℂ → ℂ) (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) : God b χ (0 : Fn n) Φ = 0 := by
  have := godementWhittaker_smul b χ 0 (0 : Fn n) Φ
  simpa using this
theorem pad_congr (u : ℕ → ℝ) (w : Fn m) {Φ Φ' : ∀ j, (Fin j → Fin (j + 1) → ℂ) → ℂ} : ∀ d, (∀ j < m + d, Φ j = Φ' j) →
    pad u w Φ d = pad u w Φ' d
  | 0, _ => rfl
  | d + 1, h => by
    simp only [pad]
    rw [pad_congr u w d fun j hj => h j (by omega), h (m + d) (by omega)]
def gen (u : ℕ → ℝ) (l : ℕ → ℤ) (μ : ℕ → ℂ) (m d : ℕ) : Set (Fn (m + d)) :=
  {f | (∃ p ∈ S false l μ (m + d), p.2 = f) ∧ ∃ (w : Fn m × Fn m) (Φ : Tw ℂ), w ∈ S false l μ m ∧ f = pad u w.2 (fun j => Φ j) d}
theorem s_span (hI : IwasawaMeasureFormula) (hP : PGF) (hB : SB) {u : ℕ → ℝ} {l : ℕ → ℤ} {μ : ℕ → ℂ} (hS : ∀ d, Sm (u d) μ (m + d))
    (hl : ∀ j, l (m + j) = 0) (hμ : ∀ j, μ (m + j) = u j) :
    ∀ d, ∀ v ∈ S false l μ (m + d), v.2 ∈ Submodule.span ℂ (gen u l μ m d) := by
  intro d
  induction d with
  | zero =>
    intro v hv
    exact Submodule.subset_span ⟨⟨v, hv, rfl⟩, v, 0, hv, rfl⟩
  | succ d ih =>
    intro v hv
    change v ∈ S false l μ ((m + d) + 1) at hv
    rw [S] at hv
    refine Submodule.span_induction (p := fun x _ => x.2 ∈ Submodule.span ℂ (gen u l μ m (d + 1))) (fun x hx => ?_)
      (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) (fun c x _ hx => Submodule.smul_mem _ c hx) hv
    obtain ⟨q, hq, Φ, hΦ, rfl⟩ := hx
    obtain ⟨T, rfl⟩ := ((hP.2 (m + d) (m + d + 1)).1 Φ hΦ).1
    have hχ : ArchimedeanWhittakerTheory.GaugeTorusIntegral.IsQuasiCharacterOfExponent (chC (l (m + d)) (μ (m + d))) (μ (m + d)).re := ArchimedeanWhittakerTheory.GaugeTorusIntegral.XC_ch_re GindikinKarpelevichCone.cfC _ _
    have L := ih q hq
    refine (Submodule.span_induction (p := fun f _ => WhittakerWithSharpGauge false (u d) f ∧
      God false (chC (l (m + d)) (μ (m + d))) f T ∈ Submodule.span ℂ (gen u l μ m (d + 1))) (fun f hf => ?_) ⟨whittaker_gauge_zero, ?_⟩
      (fun x y _ _ hx hy => ⟨whittaker_gauge_add hx.1 hy.1, ?_⟩) (fun c x _ hx => ⟨whittaker_gauge_smul c hx.1, ?_⟩) L).2
    · obtain ⟨⟨p, hp, rfl⟩, w, Φ', hw, e⟩ := hf
      refine ⟨(hB false l μ (u d) (m + d) (hS d) p hp).2.1, Submodule.subset_span ⟨⟨(GodementSection (chC (l (m + d)) (μ (m + d))) p.1 T, God false (chC (l (m + d)) (μ (m + d))) p.2 T), ?_, rfl⟩, w,
        fun j => if h : j = m + d then h ▸ T else Φ' j, ?_, ?_⟩⟩
      · exact Submodule.subset_span ⟨p, hp, _, hΦ, rfl⟩
      · exact (s_congr m fun a _ => ⟨rfl, rfl⟩).le hw
      · show _ = God false (chC 0 (u d)) _ _
        rw [pad_congr (Φ' := fun j => Φ' j) u w.2 d fun j hj => by simp [hj.ne], ← e, hl, hμ]
        simp
    · rw [godementWhittaker_zero]; exact Submodule.zero_mem _
    · rw [godementWhittaker_add hI hχ hx.1 hy.1]; exact Submodule.add_mem _ hx.2 hy.2
    · rw [godementWhittaker_smul]; exact Submodule.smul_mem _ c hx.2
theorem integrable_pairing_integrand_succ (hI : IwasawaMeasureFormula) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn (n + 1)} {w : Fn n} (hW : WhittakerWithSharpGauge true α W) (hw : WhittakerWithSharpGauge false α' w)
    {s : ℂ} (hs : α + α' < s.re) : Integrable (fun h => W (em h) * w h * ab (dt h) (s - 1 / 2)) (νS ℂ n) := by
  have ε0 : 0 < (s.re - α - α') / 3 := by linarith
  generalize hε : (s.re - α - α') / 3 = ε at ε0
  obtain ⟨N, i, -⟩ := (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hI ℂ n (α + ε) (α' + ε) s.re (by linarith) (by linarith)).1 (by linarith)
  obtain ⟨C, hC⟩ := hW.bd ε ε0 N
  obtain ⟨C', hC'⟩ := hw.bd ε ε0 0
  have cE : Continuous (em : Gc n → Gc (n + 1)) := RankinSelbergTheory.PoleAnalysis.emb_cont' _
  have cA := ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont (𝕜 := ℂ) (n := n) (s - 1 / 2)
  refine (i.const_mul (C * C')).mono' (((hW.cont.comp cE).mul hw.cont).mul cA).aestronglyMeasurable (.of_forall fun h => ?_)
  rw [norm_mul, norm_mul, ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_norm (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ h)]
  have := mul_le_mul (hC (em h)) (hC' h) (norm_nonneg _) ((norm_nonneg _).trans (hC _))
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  rw [e]
  calc _ ≤ C * gg (α + ε) N (em h) * (C' * gg (α' + ε) 0 h) * ‖dt h‖ ^ (dk ℂ * (s.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
end CyclicBaseChange.I.IntegralRepresentationProducts
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.IntegralRepresentationProducts
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections GaussianPairInduction
open SymplecticTransfer (rt)
variable {n m : ℕ}
def uu (j : ℕ) : ℝ := 1 / 2 - 1 / (5 + j)
theorem strictMono_uu : StrictMono uu := strictMono_nat_of_lt_succ fun j => by
  unfold uu
  push_cast
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have := one_div_lt_one_div_of_lt (a := 5 + (j : ℝ)) (b := 5 + ((j : ℝ) + 1)) (by positivity) (by linarith)
  linarith
theorem uu0 : 1 / 4 < uu 0 := by norm_num [uu]
theorem exponentBound_lt_one_half (j : ℕ) : uu j < 1 / 2 := by
  unfold uu
  have : 0 < 1 / (5 + (j : ℝ)) := by positivity
  linarith
theorem one_div_four_lt_uu (j : ℕ) : 1 / 4 < uu j := uu0.trans_le (strictMono_uu.monotone (Nat.zero_le j))
def lP (m : ℕ) (l' : ℕ → ℤ) (c : ℕ) : ℤ := if c < m then l' c else 0
def μP (m : ℕ) (μ' : ℕ → ℂ) (c : ℕ) : ℂ := if c < m then μ' c else ((uu (c - m) : ℝ) : ℂ)
theorem small_exponents_extend {μ' : ℕ → ℂ} (h : Sm (1 / 4) μ' m) (d : ℕ) : Sm (uu d) (μP m μ') (m + d + 1) := by
  refine ⟨by linarith [one_div_four_lt_uu d], exponentBound_lt_one_half d, fun a ha => ?_⟩
  unfold μP
  split_ifs with c
  · exact (h.2.2 a c).trans (one_div_four_lt_uu d).le
  · rw [Complex.ofReal_re, abs_of_pos (by linarith [one_div_four_lt_uu (a - m)])]
    exact strictMono_uu.monotone (by omega)
theorem differentiable_inv_archimedean_LFactor (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m : ℕ) : Differentiable ℂ (iL l μ n l' μ' m) := by
  unfold iL iZ
  refine Differentiable.fun_finsetProd fun c _ => Differentiable.fun_finsetProd fun a _ => ?_
  exact (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp (by fun_prop)
theorem continuation_unique {x : ℝ} {F G G' : ℂ → ℂ} (h : Ct x F G) (h' : Ct x F G') : G = G' := by
  have ev : G =ᶠ[𝓝 (((x + 1 : ℝ)) : ℂ)] G' := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < (((x + 1 : ℝ)) : ℂ).re by rw [Complex.ofReal_re]; linarith)] with s hs
    rw [h.2 s hs, h'.2 s hs]
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z) (fun z _ => h'.1.analyticAt z) ev
theorem ext_half {x : ℝ} {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 1 / 2 < s.re}) (hG : Ct x F G) :
    ∀ s : ℂ, 1 / 2 < s.re → G s = F s := by
  have oU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have zr : (((max x 1 + 1 : ℝ)) : ℂ).re = max x 1 + 1 := Complex.ofReal_re _
  have hz : (((max x 1 + 1 : ℝ)) : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
    rw [Set.mem_ofPred_eq, zr]; linarith [le_max_right x 1]
  have ev : G =ᶠ[𝓝 (((max x 1 + 1 : ℝ)) : ℂ)] F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < (((max x 1 + 1 : ℝ)) : ℂ).re by rw [zr]; linarith [le_max_left x 1])] with s hs using hG.2 s hs
  have := (hG.1.differentiableOn.analyticOnNhd oU).eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd oU)
    (convex_halfSpace_re_gt _).isPreconnected hz ev
  exact fun s hs => this hs
theorem place (hI : IwasawaMeasureFormula) (hP : PGF) (hB : SB) (hL : Loc) (hD : PadL) {l l' : ℕ → ℤ} {μ μ' : ℕ → ℂ} {d : ℕ}
    (h1 : Sm (1 / 4) μ (m + d + 1)) (h2 : Sm (1 / 4) μ' m) :
    ∃ (W : Fn (m + d + 1) × Fn (m + d + 1)) (w : Fn m × Fn m) (Φ : Tw ℂ) (G : ℂ → ℂ), W ∈ S true l μ (m + d + 1) ∧ w ∈ S false l' μ' m ∧
      Differentiable ℂ G ∧ G (1 / 2) ≠ 0 ∧ ∀ s : ℂ, 1 / 2 < s.re →
        G s = iL l μ (m + d + 1) (lP m l') (μP m μ') (m + d) s * AdjacentRankRankinSelbergIntegral s W.2 (pad uu w.2 (fun j => Φ j) d) := by
  have sB := small_exponents_extend h2 d
  have L := hL (m + d) l μ (1 / 4) (lP m l') (μP m μ') (uu d) h1 sB
  obtain ⟨W, hW, wp, hwp, G, ct, ne⟩ := L.1.2 (1 / 2)
  have WW : WhittakerWithSharpGauge true (1 / 4) W.2 := (hB true l μ (1 / 4) _ h1 W hW).2.1
  have hμ : ∀ j, μP m μ' (m + j) = uu j := fun j => by simp [μP]
  have hl : ∀ j, lP m l' (m + j) = 0 := fun j => by simp [lP]
  have hS : ∀ e, Sm (uu e) (μP m μ') (m + e) := fun e => by
    have := small_exponents_extend h2 e
    exact ⟨this.1, this.2.1, fun a ha => this.2.2 a (by omega)⟩
  have hsp := s_span hI hP hB hS hl hμ d wp hwp
  by_contra hc
  have a0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have b0 : 0 ≤ uu d := by linarith [one_div_four_lt_uu d]
  have key : ∀ f ∈ Submodule.span ℂ (gen uu (lP m l') (μP m μ') m d), WhittakerWithSharpGauge false (uu d) f ∧
      ∃ G', Ct (1 / 4 + uu d) (fun s => iL l μ (m + d + 1) (lP m l') (μP m μ') (m + d) s * AdjacentRankRankinSelbergIntegral s W.2 f) G' ∧ G' (1 / 2) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨p, hp, rfl⟩, w, Φ, hw, e⟩ := hf
      refine ⟨(hB false _ _ (uu d) (m + d) (hS d) p hp).2.1, ?_⟩
      obtain ⟨G', ct'⟩ := L.1.1 W hW p hp
      refine ⟨G', ct', ?_⟩
      by_contra z
      have hw' : w ∈ S false l' μ' m := (s_congr m fun a ha => ⟨by simp [lP, ha], by simp [μP, ha]⟩).le hw
      have ww : WhittakerWithSharpGauge false (1 / 4) w.2 := (hB false l' μ' (1 / 4) m h2 w hw').2.1
      have dP := (hD m d uu W.2 w.2 Φ strictMono_uu uu0 (exponentBound_lt_one_half d) WW ww).1
      rw [e] at ct'
      exact hc ⟨W, w, Φ, G', hW, hw', ct'.1, z, ext_half ((differentiable_inv_archimedean_LFactor _ _ _ _ _ _).differentiableOn.mul dP) ct'⟩
    | zero => exact ⟨whittaker_gauge_zero, 0, ⟨differentiable_const 0, fun s _ => by
        have : AdjacentRankRankinSelbergIntegral s W.2 (0 : Fn (m + d)) = 0 := by simp only [AdjacentRankRankinSelbergIntegral, Pi.zero_apply, mul_zero, zero_mul, integral_zero]
        simp only [this, mul_zero, Pi.zero_apply]⟩, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨wx, Gx, cx, zx⟩ := hx
      obtain ⟨wy, Gy, cy, zy⟩ := hy
      refine ⟨whittaker_gauge_add wx wy, fun s => Gx s + Gy s, ⟨cx.1.add cy.1, fun s hs => ?_⟩, by show Gx (1 / 2) + Gy (1 / 2) = 0; rw [zx, zy, add_zero]⟩
      have : AdjacentRankRankinSelbergIntegral s W.2 (x + y) = AdjacentRankRankinSelbergIntegral s W.2 x + AdjacentRankRankinSelbergIntegral s W.2 y := by
        unfold AdjacentRankRankinSelbergIntegral
        rw [← integral_add (integrable_pairing_integrand_succ hI a0 b0 WW wx hs) (integrable_pairing_integrand_succ hI a0 b0 WW wy hs)]
        congr 1
        funext h
        simp only [Pi.add_apply]; ring
      have ex := cx.2 s hs
      have ey := cy.2 s hs
      dsimp only at ex ey ⊢
      rw [ex, ey, this]; ring
    | smul c x _ hx =>
      obtain ⟨wx, Gx, cx, zx⟩ := hx
      refine ⟨whittaker_gauge_smul c wx, fun s => c * Gx s, ⟨cx.1.const_mul c, fun s hs => ?_⟩, by show c * Gx (1 / 2) = 0; rw [zx, mul_zero]⟩
      have : AdjacentRankRankinSelbergIntegral s W.2 (c • x) = c * AdjacentRankRankinSelbergIntegral s W.2 x := by
        unfold AdjacentRankRankinSelbergIntegral
        rw [← integral_const_mul]
        congr 1
        funext h
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      have ex := cx.2 s hs
      dsimp only at ex ⊢
      rw [ex, this]; ring
  obtain ⟨-, G', ct', z⟩ := key _ hsp
  exact ne (by rw [continuation_unique ct ct']; exact z)
end CyclicBaseChange.I.IntegralRepresentationProducts
end
end
