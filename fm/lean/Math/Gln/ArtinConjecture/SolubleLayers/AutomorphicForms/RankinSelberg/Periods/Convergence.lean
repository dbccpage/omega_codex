import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.KernelWhittakerBounds
import Gln.Functoriality.SmallRank.LFunctions.Asai.Main
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

namespace Cv
open RankinSelbergTheory.UnfoldingMajorant (dA be CompactRightFactors)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ideleToAdele jG)

theorem hCmp : CMBaseChange.Cmp := cmp
theorem hConj : CMBaseChange.Conj := conj

def Dec (W : G K n → ℂ) (i : Fin n) : Prop :=
  (∀ j : ℕ, ∃ C, ∀ τ, ∀ c ∈ CompactRightFactors K n, ‖W (dA τ * c)‖ * ‖(ideleToAdele (be τ i)).1‖ ^ j ≤ C) ∧
    ∃ M : ℕ, 0 < M ∧ ∀ τ, ∀ c ∈ CompactRightFactors K n, W (dA τ * c) ≠ 0 → (M : FiniteAdeles₄ K) * (ideleToAdele (be τ i)).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K

theorem Dec.mul {W V : G K n → ℂ} {i} (h : Dec W i) {B} (b : ∀ g, ‖V g‖ ≤ B) : Dec (W * V) i := by
  refine ⟨fun j => (h.1 j).elim fun C k => ⟨C * B, fun τ c m => ?_⟩, h.2.imp fun M k => ⟨k.1, fun τ c m n => k.2 τ c m (left_ne_zero_of_mul n)⟩⟩
  rw [Pi.mul_apply, norm_mul, mul_right_comm]
  exact mul_le_mul (k τ c m) (b _) (norm_nonneg _) (le_trans (by positivity) (k τ c m))

theorem gauge {W : G K (n + 1) → ℂ} (hc : Continuous W) (hN : ∀ u, SymplecticTransfer.UniT (jG u) → ∀ g, ‖W (u * g)‖ = ‖W g‖) (d : ∀ i, Dec W i)
    (μ : Measure (G K (n + 1))) [μ.IsHaarMeasure] {DN} (h : IsRationalFundamentalDomain 0 μ DN) :
    ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → IntegrableOn (fun g => W g * (ad g : ℂ) ^ s) DN μ := by
  obtain ⟨x₀, H⟩ := UnfoldingMajorant.gauge_abs (F := K) n.succ_pos 0
  refine ⟨x₀, fun s hs => ⟨(hc.mul (EqualRankIntegral.ad_cpow_cont s)).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun g => ?_)
    (H _ hs.le h (φ' := fun _ => 1) (B := 1) hc.measurable hN (fun N => ?_) ?_ ⟨continuous_const, fun _ _ => rfl⟩ fun _ => by simp).lt_top⟩⟩
  · have : Nonempty {u : G K (n + 1) // SymplecticTransfer.UniT (jG u)} := ⟨1, by rw [map_one]; exact fun _ _ _ => rfl⟩
    rw [UnfoldingMajorant.Lam, iSup_const, enorm_one, mul_one, enorm_mul, ← Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), ofReal_norm]
  · choose C hC using fun i => (d i).1
    obtain ⟨B, hB⟩ := Finite.exists_le fun i => 2 ^ ((n + 1) * N) * (C i 0 + C i ((n + 1) * N))
    refine ⟨|B|, abs_nonneg _, fun τ c m => ?_⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => 1 + ‖(ideleToAdele (be τ i)).1‖
    have : UnfoldingMajorant.SimpleRootProduct₂ τ ≤ (1 + ‖(ideleToAdele (be τ i)).1‖) ^ (n + 1) := (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hi j).trans (by simp)
    replace := (pow_le_pow_left₀ (zero_le_one.trans (UnfoldingMajorant.one_le_simpleRootProduct τ)) this N).trans ((pow_mul ..).ge.trans (UnfoldingMajorant.pow_two_bd _ (norm_nonneg _) _))
    refine (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (le_trans ?_ ((hB i).trans (le_abs_self _)))
    rw [mul_left_comm, mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (by simpa only [pow_zero] using hC i 0 τ c m) (hC i _ τ c m)) (by positivity)
  · choose M M0 hM using fun i => (d i).2
    refine ⟨∏ i, M i, Finset.prod_pos fun i _ => M0 i, fun τ c m ne i => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ _) (hM i τ c m ne)

theorem dec_last {Φ : AdelicRowVector K (Fin (n + 1)) → ℂ} (hΦ : Rap Φ) {i : Fin (n + 1)} (l : ¬ i.1 + 1 < n + 1) : Dec (fun g => Φ (lr g)) i := by
  obtain ⟨a, M, a1, M0, h⟩ := UnfoldingMajorant.last_bd (F := K) n.succ_pos
  obtain ⟨-, N, N0, bd⟩ := hΦ
  choose C bd using bd
  simp only [Dec, be, dif_neg l]
  refine ⟨fun j => ⟨a ^ j * C j, fun τ c m => ?_⟩, N * M, Nat.mul_pos N0 M0, fun τ c m ne => (h τ c m i l).2 N ((bd 0 _).2 ne)⟩
  have b := (bd j (lr (dA τ * c))).1
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀ (by positivity)] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((h τ c m i l).1.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))) _) (norm_nonneg _)

theorem exists_idele (E : Emb K L) : ∃ j : IdeleGroup₃ K →* IdeleGroup₃ L, ∀ t, ideleToAdele (j t) = E.A (ideleToAdele t) :=
  let e : (AdeleRingProduct L)ˣ ≃* IdeleGroup₃ L := MulEquiv.prodUnits.trans ((MulEquiv.prodUnits.trans (MulEquiv.piUnits.prodCongr MulEquiv.piUnits)).prodCongr (.refl _))
  ⟨e.toMonoidHom.comp (E.A.toMonoidHom.comp ideleToAdele).toHomUnits, fun _ => rfl⟩

theorem dec_root (E : Emb K L) {φ : G L n → ℂ} (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) {i : Fin n} (l : i.1 + 1 < n) : Dec (fun g => PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g)) i := by
  obtain ⟨j, hj⟩ := exists_idele E
  obtain ⟨cont, -, -, -, -, lev, -⟩ := hCmp K L E n
  have comm (τ) : E.D n * E.ι (dA τ) = dA (j ∘ τ) * E.D n := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (by
    rw [map_mul, map_mul, show jG (E.ι (dA τ)) = _ from LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _, UnfoldingMajorant.toAdelicGL_diagonal, UnfoldingMajorant.toAdelicGL_diagonal, Emb.D, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    change (diagonalPowerMatrix₂ E.δ n).val.map (LocalHarmonicAnalysis.FlathNumberField.φK L) * (diagonal _).map E.A = diagonal _ * (diagonalPowerMatrix₂ E.δ n).val.map (LocalHarmonicAnalysis.FlathNumberField.φK L)
    rw [diagonalPowerMatrix₂, SymplecticTransfer.diagonalGL_val, diagonal_map (map_zero _), diagonal_map (map_zero _)]
    simp only [Function.comp_apply, hj]
    exact commute_diagonal _ _))
  have e (τ c) : PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι (dA τ * c)) = PartialWhittakerCoefficient (χb L true) 1 φ (dA (j ∘ τ) * (E.D n * E.ι c)) := by
    rw [← mul_assoc, ← comm, mul_assoc, ← map_mul]
    exact (hConj L E.δ).2.1 n φ hφ.cont (by rintro _ ⟨γ, -, rfl⟩; exact hφ.inv γ) _
  have r (τ) : ideleToAdele (UnfoldingMajorant.rt l (j ∘ τ)) = E.A (ideleToAdele (be τ i)) := by
    rw [← hj, be, dif_pos l, j.map_mul, j.map_inv]; rfl
  have cpt := (UnfoldingMajorant.isCompact_Sn (F := K) (n := n)).image (f := fun c => E.D n * E.ι c) (continuous_const.mul cont)
  simp only [Dec, e]
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨κ, -, h⟩ := UnfoldingMajorant.root_W (cpt.image continuous_fst) l true
    obtain ⟨B, hB⟩ := hφ.bd k
    refine ⟨B * κ ^ k, fun τ c m => ?_⟩
    have := h φ hφ k B hB (j ∘ τ) _ ⟨_, ⟨c, m, rfl⟩, rfl⟩
    rw [r] at this
    rwa [← E.R_norm]
  · obtain ⟨U, o, fix⟩ := hφ.lev
    obtain ⟨M, M0, h⟩ := UnfoldingMajorant.root_L (cpt.image continuous_snd) l true o
    refine ⟨M, M0, fun τ c m ne => by_contra fun no => ?_⟩
    have := h φ hφ.toAu fix (j ∘ τ) _ ⟨_, ⟨c, m, rfl⟩, rfl⟩ ne
    rw [r] at this
    have w := lev M 0 fun _ => ideleToAdele (be τ i)
    rw [wt, if_pos, wt, if_neg] at w
    exacts [by simp at w, fun h => no (h i), fun _ => this]
end Cv

theorem integrableOn_whittaker_unfolded (E : Emb K L) {φ : G L (n + 1) → ℂ} (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) {Φ : AdelicRowVector K (Fin (n + 1)) → ℂ} (hΦ : Rap Φ)
    (μ : Measure (G K (n + 1))) [μ.IsHaarMeasure] {DN} (h : IsRationalFundamentalDomain 0 μ DN) : ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun g => PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g) * (Φ (lr g) * (ad g : ℂ) ^ s)) DN μ := by
  have ps := (Cv.hConj L E.δ).1
  simp only [← mul_assoc]
  refine Cv.gauge (W := (fun g => PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g)) * fun g => Φ (lr g))
    (((C2.W_cont ps hφ.cont 1).comp (Cv.hCmp K L E _).1).mul (hΦ.1.comp C2.lr_cont)) (fun u hu g => ?_) (fun i => ?_) μ h
  · simp only [Pi.mul_apply, norm_mul]
    rw [C2.lr_N n.succ_pos u hu g, map_mul, UnfoldingMajorant.W_norm ps (C2.pa_of_au hφ.toAu)]
    rw [show LocalHarmonicAnalysis.FlathNumberField.jG (E.ι u) = _ from LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _]; exact hu.map _
  by_cases l : i.1 + 1 < n + 1
  · obtain ⟨-, N, -, b⟩ := hΦ
    obtain ⟨C, b⟩ := b 0
    exact (Cv.dec_root E hφ l).mul (B := C) fun g => by simpa using (b (lr g)).1
  · obtain ⟨B, b⟩ := hφ.bd 0
    rw [mul_comm]
    exact (Cv.dec_last hΦ l).mul fun g => C2.norm_partialWhittakerCoefficient_le ps fun _ => A1.RightDerivativesBounded.norm b _

end ArtinSoluble.X.A12.Per
