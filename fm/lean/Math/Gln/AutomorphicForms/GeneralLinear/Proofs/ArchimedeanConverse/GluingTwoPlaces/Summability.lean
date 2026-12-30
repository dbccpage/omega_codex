import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.AdditiveCharacterProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Reindexing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem wd_congr [IsTotallyReal k] {S : Finset (Pl k)} {sh : G k n → ℂ}
    (hK : ∀ κ g, (∀ v ∉ S, gv v κ ∈ KO v n) → sh (g * κ) = sh g) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) {a b : G k n}
    (h0 : glInfiniteComponent a = glInfiniteComponent b) (h1 : ∀ v ∉ S, (gv v b)⁻¹ * gv v a ∈ KO v n) : WhittakerProduct₂ w sh a = WhittakerProduct₂ w sh b := by
  unfold ArchimedeanConverse.WhittakerProduct₂
  have e : sh a = sh b := by
    have := hK (b⁻¹ * a) b (fun v hv => by rw [map_mul, map_inv]; exact h1 v hv)
    rwa [mul_inv_cancel_left] at this
  rw [e]
  congr 1
  exact Finset.prod_congr rfl fun τ _ => by rw [GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation.gr_eq τ h0]

structure IsGluedAtTwoPlaces (u u' : Pl k) (g : G k (m + 1)) (z : G k m) (t : G k (m + 1)) : Prop where
  inf : glInfiniteComponent t = glInfiniteComponent g
  off : ∀ v, v ≠ u → v ≠ u' → gv v t = gv v g
  at1 : gv u t = gv u (uh z)
  at2 : gv u' t = gv u' (uh z)

theorem tt_ex (C : AdelicGLComponentProperties k (m + 1)) (u u' : Pl k) (g : G k (m + 1)) (z : G k m) : ∃ t, IsGluedAtTwoPlaces u u' g z t := by
  obtain ⟨t, h0, h1⟩ := C.ex (glInfiniteComponent g) (fun v => if v = u ∨ v = u' then gv v (uh z) else gv v g) (by
    filter_upwards [C.ae g, C.ae (uh z)] with v a b
    split_ifs
    · exact b
    · exact a)
  refine ⟨t, h0, fun v a b => ?_, ?_, ?_⟩
  · rw [h1, if_neg (by tauto)]
  · rw [h1, if_pos (Or.inl rfl)]
  · rw [h1, if_pos (Or.inr rfl)]

def tt (C : AdelicGLComponentProperties k (m + 1)) (u u' : Pl k) (g : G k (m + 1)) (z : G k m) : G k (m + 1) := (tt_ex C u u' g z).choose
theorem tt_spec (C : AdelicGLComponentProperties k (m + 1)) (u u' : Pl k) (g : G k (m + 1)) (z : G k m) : IsGluedAtTwoPlaces u u' g z (tt C u u' g z) :=
  (tt_ex C u u' g z).choose_spec

theorem key [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) {g : G k (m + 1)} {z : G k m} {t : G k (m + 1)} (ht : IsGluedAtTwoPlaces u u' g z t) (P : G k (m + 1)) :
    WhittakerProduct₂ w shT (P * g) * ω (P * uh z) = WhittakerProduct₂ w sh (P * t) := by
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [hS.mul (P * t), hS.hT.dep (P * t) (P * g) (fun v hv => by
      simp only [Finset.mem_insert, not_or] at hv
      rw [map_mul, map_mul, ht.off v hv.1 hv.2.1]),
    hS.dep (P * t) (P * uh z) (by rw [map_mul, map_mul, ht.at1]) (by rw [map_mul, map_mul, ht.at2])]
  have : ∀ τ, gr τ (P * t) = gr τ (P * g) := fun τ => GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation.gr_eq τ (by rw [map_mul, map_mul, ht.inf])
  simp only [this]
  ring

theorem swap {ι α : Type} (m₀ : α →₀ ℂ) (F : ι → α → ℂ) (hs : ∀ y, Summable fun γ => F γ y) :
    ∑' γ, m₀.sum (fun y c => c * F γ y) = m₀.sum fun y c => c * ∑' γ, F γ y := by
  simp only [Finsupp.sum]
  rw [Summable.tsum_finsetSum (fun y _ => (hs y).mul_left _)]
  exact Finset.sum_congr rfl fun y _ => tsum_mul_left

theorem uw_eq_tsum (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) :
    uw a W g = ∑' γ : RationalUnipotentCosets k m, W (uh (rat γ.out) * g) * a (rat γ.out) := by
  simp only [uw, sumOverUnipotentCosets, rs, mul_one]

theorem ub_eq_tsum (b : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) :
    ub b W g = ∑' γ : RationalUnipotentCosets k m, W (wl (m + 1) * transposeInverse₃ (uh (rat γ.out)) * g) * b (rat γ.out) := by
  simp only [ub, sumOverUnipotentCosets, rs, mul_one, du]

theorem termA [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (a₁ : G k m → ℂ) (m₀ : G k m →₀ ℂ) (x₀ : G k m) (g : G k (m + 1)) (t : G k m → G k (m + 1))
    (ht : ∀ y, IsGluedAtTwoPlaces u u' g (x₀ * y) (t y)) (γ : G k m) :
    WhittakerProduct₂ w shT (uh γ * g) * aT a₁ ω m₀ x₀ γ = m₀.sum fun y c => c * (WhittakerProduct₂ w sh (uh γ * t y) * a₁ (γ * x₀)) := by
  simp only [aT, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← key hS w (ht y) (uh γ), mul_assoc γ, map_mul]
  ring

theorem termB [IsTotallyReal k] (hwl : InverseTransposeLongWeylRules) {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (b₁ : G k m → ℂ) (m₀ : G k m →₀ ℂ) (x₀ : G k m) (g : G k (m + 1)) (t : G k m → G k (m + 1))
    (ht : ∀ y, IsGluedAtTwoPlaces u u' g (x₀ * y) (t y)) (γ : G k m) :
    WhittakerProduct₂ w shT (wl (m + 1) * transposeInverse₃ (uh γ) * g) * bT b₁ ω m₀ x₀ γ =
      m₀.sum fun y c => c * (WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh γ) * t y) * b₁ (γ * transposeInverse₃ x₀)) := by
  simp only [bT, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have H := hwl (Ad k) (m + 1)
  have e : du ω (uh (γ * transposeInverse₃ (x₀ * y))) = ω (wl (m + 1) * transposeInverse₃ (uh γ) * uh (x₀ * y)) := by
    unfold du
    rw [map_mul, (H.1 _ _).1, mul_assoc]
    congr 2
    show transposeInverse₃ (up m.le_succ γ) * transposeInverse₃ (up m.le_succ (transposeInverse₃ (x₀ * y))) = _
    rw [H.2.2.2.2.1 m _ (transposeInverse₃ (x₀ * y)), ((hwl (Ad k) m).1 (x₀ * y) 1).2.1]
  rw [← key hS w (ht y) (wl (m + 1) * transposeInverse₃ (uh γ)), e]
  ring

theorem summable_of_tsum_iSup_ne_top {ι H : Type} [Monoid H] (f : ι → H → ℂ) (Ω : Set H) (h1 : (1 : H) ∈ Ω) (g : H)
    (hs : ∑' i, (⨆ o ∈ Ω, ‖f i (g * o)‖ₑ) ≠ ⊤) : Summable fun i => f i g := by
  refine Summable.of_norm_bounded (ENNReal.summable_toReal hs) fun i => ?_
  have hle : ‖f i g‖ₑ ≤ ⨆ o ∈ Ω, ‖f i (g * o)‖ₑ := by
    have := le_iSup₂ (f := fun o (_ : o ∈ Ω) => ‖f i (g * o)‖ₑ) 1 h1
    simpa using this
  have := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs i) hle
  simpa using this

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
