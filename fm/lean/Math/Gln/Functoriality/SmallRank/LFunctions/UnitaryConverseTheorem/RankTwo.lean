import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
section
noncomputable section
namespace SolubleTowers.UnitaryConverseRankTwo
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
section
open BaseChangeAndInduction BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
variable {k : Fld} [NumberField k]
structure Dat (k : Fld) [NumberField k] where
  S : Finset (AutomorphicTensorProduct.Pl k)
  φ : CD S 2
  ω : Hecke k
  α : ℝ
  x₀ : ℝ
  𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)
  𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)
  γR : RP k → ℕ → ℝ → ℂ → ℂ
  γC : CP k → ℤ → ℝ → ℂ → ℂ
  ne : S.Nonempty
  a0 : 0 ≤ α
  a1 : α < 1 / 2
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ SolubleTowers.Cv.IsUnitaryLocalCharacter (ccM ((φ.D v).bind supp))
  re : ∀ w, LocW (ω.re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)
  co : ∀ w, LocW (ω.co w) α (𝒲C w) ∧ ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)
  nice : Nice2 φ α x₀ γR γC
  WR : RP k → GL (Fin 2) ℝ → ℂ
  WC : CP k → GL (Fin 2) ℂ → ℂ
  hWR : ∀ w, WR w ∈ 𝒲R w ∧ WR w 1 ≠ 0
  hWC : ∀ w, WC w ∈ 𝒲C w ∧ WC w 1 ≠ 0
def RankTwoWhittakerProduct (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ((∏ w, D.WR w (g.1.1 w)) * ∏ w, D.WC w (g.1.2 w)) * ξ g.2
def U (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ∑' a : SU D.S, RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)
def Phi (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ :=
  U D ξ ((rationalToAdelicGL₄ k (Fin 2) (Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2))⁻¹ * g)
def RankTwoSeriesConvergence : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ),
  (∀ g, Summable fun a : SU D.S => ‖RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧ Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)
def LowerUnipotentInvariance : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ c : k,
  InP D.S r c → ∀ g, U D ξ (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = U D ξ g
def RankTwoAutomorphicFamily : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∃ Ψ : (UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) →ₗ[ℂ] (G2 k → ℂ),
  (∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), Continuous (Ψ ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Ψ ξ) ∧ (∀ γ a, Ψ ξ (rationalToAdelicGL₄ k _ γ * a) = Ψ ξ a) ∧
    (∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2, Ψ (SymplecticTransfer.rt h ξ) = SymplecticTransfer.rt ((1, h) : G2 k) (Ψ ξ)) ∧ ∀ g, InCongruenceSubgroup D.S r g.2 → Ψ ξ g = U D ξ g)
def NzD : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), ∃ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∃ g : G2 k, g.2 = 1 ∧ U D ξ g ≠ 0
def ClassE : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), UnitaryConverseTheorem.Concl (WhittakerSpan D.φ) →
  ∃ A : Isob k, rank A = 2 ∧ ∀ v ∉ D.S, isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def RankTwoLocalFamily : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k), UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)
end
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rankTwoWhittakerProduct_upperUnipotent_mul (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (q : k) (hq : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u q‖ ≤ 1)
    (h : G2 k) : RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h) = RankTwoWhittakerProduct D ξ h := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ)) * D.WR w (h.1.1 w) := fun w => by
    show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (nU q) * h.1.1 w) = _
    rw [map_upperUnipotent]; exact ((D.re w).1.wh _ (D.hWR w).1 _ _)
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ)) * D.WC w (h.1.2 w) := fun w => by
    show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (nU q) * h.1.2 w) = _
    rw [map_upperUnipotent]; exact ((D.co w).1.wh _ (D.hWC w).1 _ _)
  have hf : ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h).2 = _ := whittaker_apply_ratG_unipotent_mul_eq_finprod_character_mul D.φ hξ q h.2
  rw [RankTwoWhittakerProduct, RankTwoWhittakerProduct, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have g := psi_glob (S := D.S) q hq
  rw [psiInf] at g
  calc _ = ((∏ w : RP k, cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ))) *
        (∏ w : CP k, cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ))) *
        ∏ᶠ v : SymplecticTransfer.Pf k D.S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) *
        (((∏ w, D.WR w (h.1.1 w)) * ∏ w, D.WC w (h.1.2 w)) * ξ h.2) := by ring
    _ = _ := by rw [g, one_mul]
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rankTwoSeries_upperUnipotent_mul (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (b : k) (hb : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u b‖ ≤ 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (nU b) * g) = U D ξ g := by
  unfold U
  refine tsum_congr fun a => ?_
  have ha : ((a : kˣ) : k) ≠ 0 := (a : kˣ).ne_zero
  rw [← mul_assoc, ← map_mul, diagOne_mul_upperUnipotent ha, map_mul, mul_assoc, rankTwoWhittakerProduct_upperUnipotent_mul D hξ _ (fun u hu => by
    rw [map_mul, norm_mul, a.2 u hu, one_mul]; exact hb u hu)]
theorem rankTwoSeries_diagonal_unit_mul (D : Dat k) (ξ) (a : k) (ha : a ≠ 0) (hu : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u a‖ = 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * g) = U D ξ g := by
  unfold U
  refine (tsum_congr fun x => ?_).trans ((mulSUnitEquiv D.S (Units.mk0 a ha) hu).tsum_eq
    (fun x : SU D.S => RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((x : kˣ) : k)) * g)))
  rw [← mul_assoc, ← map_mul, diagOne_mul (x : kˣ).ne_zero ha]; rfl
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
def LowAt (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) : Prop :=
  ∀ c : k, InP D.S r c → ∀ g, U D ξ (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = U D ξ g
theorem U_gam (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (hγ : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) γ).2) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) γ * g) = U D ξ g :=
  inv_gen hr D.ne (U D ξ) (fun b hb => rankTwoSeries_upperUnipotent_mul D hξ b hb) hL (fun a ha hu => rankTwoSeries_diagonal_unit_mul D ξ a ha hu) γ
    ((inCongruenceSubgroup_rational_iff_entries γ).1 hγ) g
theorem phi_eq (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (g : G2 k) (hγ : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) :
    Phi D r ξ g = U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 :=
    Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g = rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ)).2 := by
    have := inCongruenceSubgroup_mul_inv hr h0 hγ
    convert this using 1
    rw [map_mul, map_inv]
    simp only [Prod.snd_mul, Prod.snd_inv, mul_inv_rev, inv_inv]
    group
  show U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [e, U_gam D hξ hr hL _ hd]
theorem phi_eq_rankTwoSeries (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (g : G2 k) (hg : InCongruenceSubgroup D.S r g.2) : Phi D r ξ g = U D ξ g := by
  rw [phi_eq D hξ hr hL 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem phi_rat (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (η : GL (Fin 2) k) (g : G2 k) : Phi D r ξ (rationalToAdelicGL₄ k (Fin 2) η * g) = Phi D r ξ g := by
  obtain ⟨γ, hγ⟩ := hW g.2
  have e : (rationalToAdelicGL₄ k (Fin 2) (η * γ))⁻¹ * (rationalToAdelicGL₄ k (Fin 2) η * g) = (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq D hξ hr hL γ g hγ, phi_eq D hξ hr hL (η * γ) _ (by rw [e]; exact hγ), e]
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rankTwoSeries_rightTranslate (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (x : G2 k) :
    U D (SymplecticTransfer.rt h ξ) x = U D ξ (x * ((1, h) : G2 k)) := by
  unfold U RankTwoWhittakerProduct
  refine tsum_congr fun a => ?_
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, mul_one, mul_assoc]
theorem rankTwo_phi_rightTranslate (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2) (g : G2 k) :
    Phi D r (SymplecticTransfer.rt h ξ) g = Phi D r ξ (g * ((1, h) : G2 k)) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 := by
    obtain ⟨γ, hγ⟩ := hW g.2
    exact Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have h1 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * (g * ((1, h) : G2 k))).2 := by
    rw [← mul_assoc, Prod.snd_mul]; exact inCongruenceSubgroup_mul_awayFromS h0 hh
  show U D (SymplecticTransfer.rt h ξ) ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [rankTwoSeries_rightTranslate, phi_eq D hξ hr hL γ0 _ h1, mul_assoc]
end
end
section
open NumberField Filter Complex Topology Metric
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem phi_cont (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hU : Continuous (U D ξ)) : Continuous (Phi D r ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := wAt (S := D.S) hr g0.2
  have hc : Continuous fun g : G2 k => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G2 k | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2} ∈ 𝓝 g0 :=
    ((isOpen_inCongruenceSubgroup D.S r).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq D hξ hr hL γ g hg).symm
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem moderateGrowth_phi_of_rankTwoSeries (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi D r ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin 2) k, IsOpen {x : UnitaryConverseTheorem.GLFiniteAdeles k 2 | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x)} := fun γ =>
    (isOpen_inCongruenceSubgroup D.S r).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => Set.mem_iUnion.2 (wAt (S := D.S) hr x)
  have hb : ∀ γ : GL (Fin 2) k, ∃ C A : ℝ, ∀ b : G2 k, b.2 ∈ (fun x => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x) '' Ω →
      ‖U D ξ b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin 2) k → ℝ := fun γ => 1 + 2 * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ + 2 * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := archNorm_nonneg₂ (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹; have := archNorm_nonneg₂ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹; simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * a.2) := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * a
  have hΦ : Phi D r ξ a = U D ξ b := phi_eq D hξ hr hL γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := hI_ge b
  have ha1 := hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖U D ξ b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)
end
end
end SolubleTowers.UnitaryConverseRankTwo
end
end
section
noncomputable section
namespace SolubleTowers.UnitaryConverseRankTwo
section
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rankTwoWhittakerProduct_add (D : Dat k) (ξ η : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : RankTwoWhittakerProduct D (ξ + η) g = RankTwoWhittakerProduct D ξ g + RankTwoWhittakerProduct D η g := by
  simp only [RankTwoWhittakerProduct, Pi.add_apply, mul_add]
theorem rankTwoWhittakerProduct_smul (D : Dat k) (c : ℂ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : RankTwoWhittakerProduct D (c • ξ) g = c * RankTwoWhittakerProduct D ξ g := by
  simp only [RankTwoWhittakerProduct, Pi.smul_apply, smul_eq_mul]; ring
theorem rankTwoAutomorphicFamily_of_convergence (hA : RankTwoSeriesConvergence) (hB : LowerUnipotentInvariance) : RankTwoAutomorphicFamily := by
  intro k _ D
  obtain ⟨r₀, hr₀⟩ := hB k D
  refine ⟨max r₀ 1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hL : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), LowAt D r ξ := fun ξ hξ => hr₀ r (le_trans (le_max_left _ _) hr) ξ hξ
  have hsum : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ g, Summable fun a : SU D.S => RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) :=
    fun ξ hξ g => Summable.of_norm ((hA k D ξ hξ).1 g)
  have hUadd : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ η ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ g, U D (ξ + η) g = U D ξ g + U D η g :=
    fun ξ hξ η hη g => by
      unfold U; simp only [rankTwoWhittakerProduct_add]; exact (hsum ξ hξ g).tsum_add (hsum η hη g)
  have hUsmul : ∀ (c : ℂ) ξ g, U D (c • ξ) g = c * U D ξ g := fun c ξ g => by
    unfold U; simp only [rankTwoWhittakerProduct_smul]; exact tsum_mul_left
  let L : UnitaryConverseTheorem.Pif (WhittakerSpan D.φ) →ₗ[ℂ] (G2 k → ℂ) :=
    { toFun := fun ξ => Phi D r ξ.1
      map_add' := fun ξ η => funext fun g => hUadd ξ.1 ξ.2 η.1 η.2 _
      map_smul' := fun c ξ => funext fun g => hUsmul c ξ.1 _ }
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L
  have hΨξ : ∀ ξ (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)), Ψ ξ = Phi D r ξ := fun ξ hξ =>
    congrArg (fun f => f ⟨ξ, hξ⟩) hΨ
  refine ⟨Ψ, fun ξ hξ => ?_⟩
  have hW := wAt (S := D.S) hr1
  rw [hΨξ ξ hξ]
  refine ⟨phi_cont D hξ hr1 (hL ξ hξ) (hA k D ξ hξ).2.1, moderateGrowth_phi_of_rankTwoSeries D hξ hr1 (hL ξ hξ) (hA k D ξ hξ).2.2,
    fun γ a => phi_rat D hξ hr1 (hL ξ hξ) hW γ a, fun h hh => ?_, fun g hg => phi_eq_rankTwoSeries D hξ hr1 (hL ξ hξ) g hg⟩
  rw [hΨξ _ (rightTranslate_mem_finiteTensor D.φ h hξ)]
  funext g
  rw [rankTwo_phi_rightTranslate D hξ hr1 (hL ξ hξ) hW h hh g, SymplecticTransfer.rightTranslate_apply₂]
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section
open BaseChangeAndInduction BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem maj (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (A₀ : ℝ) (d : 𝓞 k), d ≠ 0 ∧
    (∀ x, ∀ g ∈ Ω, UnitaryConverseTheorem.productOutside W (dA x * g) ≠ 0 → ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖ev v x.val‖ ≤ 1) ∧
    ∀ A, A₀ ≤ A → ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ (a : IdeleGroup₃ k) (g : G2 k), g.2 ∈ Ω →
      ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * (∏ w, mj A N ‖(a.1.1 w : ℝ)‖) * (∏ w, mj A N ‖(a.1.2 w : ℂ)‖) *
        nS D.S a.2 ^ (-A) := by
  choose AR hR using fun w => arch_bd (D.re w).1 (D.hWR w).1
  choose AC hC using fun w => arch_bd (D.co w).1 (D.hWC w).1
  obtain ⟨AF, d, d0, hs, hf⟩ := exists_bound_finite_whittaker_product D.φ hF hW hΩ
  have sR : 0 ≤ ∑ w, |AR w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sC : 0 ≤ ∑ w, |AC w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ w, |AR w|) + (∑ w, |AC w|) + |AF|, d, d0, hs, fun A hA N => ?_⟩
  have lR : ∀ w, AR w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AR w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lC : ∀ w, AC w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AC w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lF : AF ≤ A := by
    have := le_abs_self AF
    linarith
  choose CR BR cR bR using fun w => hR w A (lR w) N
  choose CC BC cC bC using fun w => hC w A (lC w) N
  obtain ⟨CF, cF, bF⟩ := hf A lF
  refine ⟨(∏ w, CR w) * (∏ w, CC w) * CF * 4 ^ ((∑ w, BR w) + ∑ w, BC w), (∑ w, BR w) + ∑ w, BC w,
    mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ => cR w) (Finset.prod_nonneg fun w _ => cC w)) cF)
      (by positivity), fun a g hg => ?_⟩
  have H0 := hI_one_le g
  have pR := prod_bd (f := fun w => ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) (C := CR) (B := BR)
    (m := fun w => mj A N ‖(a.1.1 w : ℝ)‖) (h := fun w => hG (g.1.1 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cR
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.1 w)]) (hG_re g) fun w => bR w _ _
  have pC := prod_bd (f := fun w => ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) (C := CC) (B := BC)
    (m := fun w => mj A N ‖(a.1.2 w : ℂ)‖) (h := fun w => hG (g.1.2 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cC
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.2 w)]) (hG_co g) fun w => bC w _ _
  have pF := bF a.2 g.2 hg
  have e : ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ = (∏ w, ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) *
      (∏ w, ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) * ‖UnitaryConverseTheorem.productOutside W (dA a.2 * g.2)‖ := by
    simp only [RankTwoWhittakerProduct, norm_mul, norm_prod]; rfl
  rw [e]
  have n0 : 0 ≤ nS D.S a.2 ^ (-A) := Real.rpow_nonneg (finprod_nonneg fun _ => norm_nonneg _) _
  have mR : 0 ≤ ∏ w, mj A N ‖(a.1.1 w : ℝ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have mC : 0 ≤ ∏ w, mj A N ‖(a.1.2 w : ℂ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have c1 : 0 ≤ ∏ w, CR w := Finset.prod_nonneg fun w _ => cR w
  have c2 : 0 ≤ ∏ w, CC w := Finset.prod_nonneg fun w _ => cC w
  have H1 : 0 ≤ 4 * UnitaryConverseTheorem.hI g := by linarith
  calc _ ≤ ((∏ w, CR w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BR w) * ∏ w, mj A N ‖(a.1.1 w : ℝ)‖) *
        ((∏ w, CC w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BC w) * ∏ w, mj A N ‖(a.1.2 w : ℂ)‖) * (CF * nS D.S a.2 ^ (-A)) := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section
open BaseChangeAndInduction BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k]
theorem norm_rankTwoWhittakerProduct_diagonal_le (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (t : SU D.S → ℝ) (C : ℝ) (B : ℕ), Summable t ∧ (∀ a, 0 ≤ t a) ∧ 0 ≤ C ∧
      ∀ (a : SU D.S) (g : G2 k), g.2 ∈ Ω →
        ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * t a := by
  obtain ⟨A₀, d, d0, hs, hm⟩ := maj D hF hW hΩ
  obtain ⟨A, hA₀, hA⟩ : ∃ A : ℝ, A₀ ≤ A ∧ 0 ≤ A := ⟨max A₀ 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hMk⟩ : ∃ M : ℝ, M = (Module.finrank ℚ k : ℝ) + 1 := ⟨_, rfl⟩
  have hM : (Module.finrank ℚ k : ℝ) < M := by linarith
  have M0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM.le
  obtain ⟨C, B, c0, hb⟩ := hm A hA₀ ⌈M + A⌉₊
  let cond : SU D.S → Prop := fun a => ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖AdelicSymplecticBasics.toV v ((a : kˣ) : k)‖ ≤ 1
  let t : SU D.S → ℝ := fun a => if cond a then Pw ((a : kˣ) : k) ^ (-M) else 0
  have t0 : ∀ a, 0 ≤ t a := fun a => by
    simp only [t]; split_ifs
    · exact Real.rpow_nonneg (by linarith [one_le_Pw ((a : kˣ) : k)]) _
    · exact le_rfl
  refine ⟨t, C, B, ?_, t0, c0, fun a g hg => ?_⟩
  · have int : ∀ a : {a // cond a}, ∃ z : 𝓞 k, (z : k) = d * ((a.1 : kˣ) : k) := fun a => by
      refine LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => ?_
      by_cases hv : v ∈ D.S
      · rw [map_mul, norm_mul, show ‖AdelicSymplecticBasics.toV v ((a.1 : kˣ) : k)‖ = 1 from a.1.2 v hv, mul_one]
        exact SymplecticTransfer.norm_toCompletion_integer_le_one d
      · rw [map_mul, norm_mul]; exact a.2 v hv
    choose z hz using int
    have s := summable_rpow_neg_of_finrank_lt d (fun a : {a // cond a} => ((a.1 : kˣ) : k)) z hz d0 (fun a => Units.ne_zero _)
      (fun a b e => Subtype.ext (Subtype.ext (Units.ext e))) hM
    rw [← (Subtype.val_injective (p := cond)).summable_iff (f := t) fun x hx => by
      have : ¬ cond x := fun c => hx ⟨⟨x, c⟩, rfl⟩
      simp only [t, if_neg this]]
    refine s.congr fun a => ?_
    simp only [Function.comp, t, if_pos a.2]
  · rw [rationalPoint_diagOne]
    by_cases e : RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (dI (principalIdele₂ k (a : kˣ)) * g) = 0
    · rw [e, norm_zero]
      exact mul_nonneg (mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)) (t0 a)
    have hx : UnitaryConverseTheorem.productOutside W (dA (principalIdele₂ k (a : kˣ)).2 * g.2) ≠ 0 := right_ne_zero_of_mul e
    have c : cond a := fun v hv => hs _ _ hg hx v hv
    have ht : t a = Pw ((a : kˣ) : k) ^ (-M) := if_pos c
    rw [ht]
    have l := hb (principalIdele₂ k (a : kˣ)) g hg
    have T := T_le (S := D.S) (A := A) (M := M) (N := ⌈M + A⌉₊) a.2 hA (Nat.le_ceil _) M0
    have p : 0 ≤ C * UnitaryConverseTheorem.hI g ^ B := mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)
    refine l.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left T p))
    ring
theorem continuous_rankTwoWhittakerProduct (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) : Continuous (RankTwoWhittakerProduct D ξ) := by
  refine ((continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)).mul ?_
  · exact ((D.re w).1.cont _ (D.hWR w).1).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  · exact ((D.co w).1.cont _ (D.hWC w).1).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  · exact (UnitaryConverseTheorem.fsmooth_Pif hF hξ).isLocallyConstant.continuous.comp continuous_snd
theorem cont_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    Continuous (U D (UnitaryConverseTheorem.productOutside W)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_rankTwoWhittakerProduct_diagonal_le D hF hW (isCompact_singleton (x := g₀.2))
  have hs : SymplecticTransfer.FSmooth (UnitaryConverseTheorem.productOutside W) := UnitaryConverseTheorem.fsmooth_Pif hF hW.mem
  let O : Set (G2 k) := {g | SymplecticTransfer.rt (g₀.2⁻¹ * g.2) (UnitaryConverseTheorem.productOutside W) = UnitaryConverseTheorem.productOutside W} ∩ {g | UnitaryConverseTheorem.hI g < UnitaryConverseTheorem.hI g₀ + 1}
  have oO : IsOpen O := (hs.preimage (continuous_const.mul continuous_snd)).inter (isOpen_lt hI_cont continuous_const)
  have mO : g₀ ∈ O := ⟨by simp, by simp⟩
  have bd : ∀ (a : SU D.S) g, g ∈ O →
      ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * (UnitaryConverseTheorem.hI g₀ + 1) ^ B * t a := fun a g hg => by
    have e : RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) =
        RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * (g.1, g₀.2)) := by
      have := congrFun hg.1 ((rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k))).2 * g₀.2)
      rw [SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_inv_cancel_left] at this
      simp only [RankTwoWhittakerProduct]
      congr 1
    have h1 : UnitaryConverseTheorem.hI ((g.1, g₀.2) : G2 k) = UnitaryConverseTheorem.hI g := hI_congr rfl
    rw [e]
    refine (hb a (g.1, g₀.2) rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 a))
    rw [h1]
    exact pow_le_pow_left₀ (by linarith [hI_one_le g]) hg.2.le _
  have co : ContinuousOn (U D (UnitaryConverseTheorem.productOutside W)) O := continuousOn_tsum
    (fun a => ((continuous_rankTwoWhittakerProduct D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    (ts.mul_left _) bd
  exact co.continuousAt (oO.mem_nhds mO)
theorem moderateGrowth_rankTwoSeries_of_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D (UnitaryConverseTheorem.productOutside W)) := by
  intro Ω hΩ
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_rankTwoWhittakerProduct_diagonal_le D hF hW hΩ
  refine ⟨C * ∑' a, t a, B, fun g hg => ?_⟩
  have l := tsum_of_norm_bounded (ts.mul_left (C * UnitaryConverseTheorem.hI g ^ B)).hasSum fun a => hb a g hg
  rw [tsum_mul_left] at l
  rw [Real.rpow_natCast]
  calc ‖U D (UnitaryConverseTheorem.productOutside W) g‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * ∑' a, t a := l
    _ = C * (∑' a, t a) * UnitaryConverseTheorem.hI g ^ B := by ring
theorem sum_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (g : G2 k) :
    Summable fun a : SU D.S => ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ := by
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_rankTwoWhittakerProduct_diagonal_le D hF hW (isCompact_singleton (x := g.2))
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hb a g rfl) (ts.mul_left _)
end
end
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section
open BaseChangeAndInduction BaseChangeAndInduction.LocalWhittakerBounds₃
open BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)

variable {k : Fld} [NumberField k]
theorem rankTwoWhittakerProduct_add_apply (D : Dat k) (x y : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : RankTwoWhittakerProduct D (x + y) g = RankTwoWhittakerProduct D x g + RankTwoWhittakerProduct D y g := by
  simp [RankTwoWhittakerProduct, mul_add]
theorem rankTwoWhittakerProduct_smul_apply (D : Dat k) (c : ℂ) (x : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : RankTwoWhittakerProduct D (c • x) g = c * RankTwoWhittakerProduct D x g := by
  simp [RankTwoWhittakerProduct]; ring
theorem rankTwoWhittakerProduct_zero (D : Dat k) (g) : RankTwoWhittakerProduct D 0 g = 0 := by simp [RankTwoWhittakerProduct]
theorem conv_of (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) :
    (∀ g, Summable fun a : SU D.S => ‖RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ) := by
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => (∀ g, Summable fun a : SU D.S => ‖RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)) (fun W hW => ⟨sum_pure D hF hW, cont_pure D hF hW, moderateGrowth_rankTwoSeries_of_pure D hF hW⟩)
    ?_ ?_ ?_ hξ
  · have e : U D 0 = 0 := funext fun g => by simp [U, rankTwoWhittakerProduct_zero]
    refine ⟨fun g => by simp [rankTwoWhittakerProduct_zero, summable_zero], by rw [e]; exact continuous_zero, ?_⟩
    rw [e]
    exact fun Ω _ => ⟨0, 0, fun a _ => by simp⟩
  · rintro x - y - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have e : U D (x + y) = fun g => U D x g + U D y g := funext fun g => by
      simp only [U, rankTwoWhittakerProduct_add_apply]
      exact (a1 g).of_norm.tsum_add (b1 g).of_norm
    refine ⟨fun g => ?_, by rw [e]; exact a2.add b2, by rw [e]; exact moderateGrowth_add a3 b3⟩
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) ((a1 g).add (b1 g))
    rw [rankTwoWhittakerProduct_add_apply]; exact norm_add_le _ _
  · rintro c x - ⟨a1, a2, a3⟩
    have e : U D (c • x) = fun g => c * U D x g := funext fun g => by
      simp only [U, rankTwoWhittakerProduct_smul_apply]
      exact tsum_mul_left
    refine ⟨fun g => ?_, by rw [e]; exact continuous_const.mul a2, by rw [e]; exact moderateGrowth_smul c a3⟩
    simpa only [rankTwoWhittakerProduct_smul_apply, norm_mul] using (a1 g).mul_left ‖c‖
end
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
theorem rankTwoSeriesConvergence_of_localFamily (hF : RankTwoLocalFamily) : RankTwoSeriesConvergence := fun k _ D _ hξ => conv_of D (hF k D) hξ
end
end
end SolubleTowers.UnitaryConverseRankTwo
end
end
section
noncomputable section
namespace SolubleTowers.UnitaryConverseRankTwo
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La lR QuotientZetaIntegral Cv emb)
set_option backward.isDefEq.respectTransparency false
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}
theorem sides (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {χ : Hecke k} (u : UH χ) (ur : ∀ v ∈ D.S, χ.Unr v) :
    ∃ P Pd ε, D.φ.LE χ.cusp P Pd ε ∧ ∃ e e' : AutomorphicTensorProduct.Pl k → ℂ → ℂ,
      (∀ v ∉ D.S, Differentiable ℂ (e v) ∧ RankinSelbergTheory.Poly (e v) ∧ Differentiable ℂ (e' v) ∧ RankinSelbergTheory.Poly (e' v) ∧
        ∀ s, e' v (1 - s) = χ.loc v (-1) * ((D.φ.D v).map fun a => ε v a s).prod * e v s) ∧
      (∀ᶠ v in cofinite, ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧
      (∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => ψv v) (extendByZeroWhittaker W) χ (fun v => ((D.φ.D v).map (P v)).prod) e E) ∧
      ∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => (ψv v)⁻¹) (fun v => tilde (extendByZeroWhittaker W v)) (χ.pow (-1)) (fun v => ((D.φ.D v).map (Pd v)).prod) e' E := by
  have G := fun v : AutomorphicTensorProduct.Pl k => CuspFormLocalComponents₂.psi_good v
  have gχ := fun v => (LocalCoefficients.BaseChangeRankOne.one_loc χ v).good (χ.loc_cont v)
  have wχ : ∀ v ψ, Generic (χ.cusp.loc v) ψ := fun v ψ => ⟨_, charCompDet_mem_whittaker χ ψ, fun e => by simpa [cg] using congrFun e 1⟩
  have cχ : ∀ v, 0 < dm (localComponentClass χ.cusp v) ∧ IsGenericClass (ψv v) (localComponentClass χ.cusp v) := fun v =>
    ⟨by rw [CuspFormLocalComponents₂.rank_localComponent]; exact one_pos, (generic_class_iff_generic (gχ v)).2 (wχ v _)⟩
  choose! P Pd ε hP using fun v (a : Cl (ptV k v)) (h : 0 < dm a ∧ IsGenericClass (ψv v) a) => exists_classRankinSelbergData (G v) (cχ v).1 h.1 (cχ v).2 h.2
  have L : ∀ v ∉ D.S, HasPairLAndEpsilonFactors (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    obtain ⟨Q, Qd, η, q⟩ := exists_classRankinSelbergData (G v) (a := cl (rho D.φ v)) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp) (cχ v).1 ((generic_class_iff_generic g).2 w) (cχ v).2
    obtain ⟨rfl, rfl, rfl⟩ := gammaData_irreducible_product (G v) (D.φ.gen v h).1 (D.loc v h).1 sp (fun a m => hP v a ((D.φ.gen v h).1 a m)) q
    exact q.any g (gχ v)
  have gw : ∀ v ∉ D.S, RankinSelbergTheory.IsIrreducibleGeneric₂ (rho D.φ v) (ψv v) := fun v h =>
    RankinSelbergTheory.isIrreducibleGeneric_of_generic (LocalWhittakerBounds₃.rho_spec D.φ h).1 (G v).1 (G v).2 (LocalWhittakerBounds₃.rho_spec D.φ h).2.1
  have gw' : ∀ v, RankinSelbergTheory.IsIrreducibleGeneric₂ (χ.cusp.loc v) (ψv v) := fun v => RankinSelbergTheory.isIrreducibleGeneric_of_generic (gχ v) (G v).1 (G v).2 (wχ v _)
  have wh : ∀ v ∉ D.S, extendByZeroWhittaker W v ∈ Wh (rho D.φ v) (ψv v) := fun v h => by
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 ⟨v, h⟩)
    rw [extendByZeroWhittaker, dif_neg h, e]; exact ⟨Λ, S.w, y, rfl⟩
  have lt : ∀ v ∉ D.S, LEpsilonFactorsOfLt (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    rcases L v h with a | a | ⟨a, -⟩
    · exact a.2
    · exact absurd a.1 (by norm_num)
    · exact absurd a (by norm_num)
  choose! e e' q1 q2 q3 using fun v (h : v ∉ D.S) => RankinSelbergTheory.feJ (gw v h) one_lt_two (lt v h) (wh v h) (charCompDet_mem_whittaker χ _)
  have wd : ∀ v ∉ D.S, tilde (extendByZeroWhittaker W v) ∈ Wh (RankinSelbergTheory.tR (rho D.φ v)) (ψv v)⁻¹ := fun v h => (gw v h).tilde.2 ⟨_, wh v h, rfl⟩
  obtain ⟨b, hb⟩ := D.φ.unr
  have gd : ∀ᶠ v in cofinite, ∃ α, SymplecticTransfer.IsCasselmanShalika (ψv v) α (extendByZeroWhittaker W v) ∧ (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ SymplecticTransfer.qv v ^ max b 0 ∧ ‖α⁻¹ i‖ ≤ SymplecticTransfer.qv v ^ max b 0) ∧
      ((D.φ.D v).map (P v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ)) ∧
      ((D.φ.D v).map (Pd v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹ ∧
      ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1 := by
    have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (W ⟨v, h⟩) := by
      refine eventually_cofinite.2 (((eventually_cofinite.1 hW.2).image Subtype.val).subset fun v hv => ?_)
      push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
    filter_upwards [hb, s, D.S.eventually_cofinite_notMem, RankinSelbergTheory.psi_unr k, LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v a s h c d
    obtain ⟨g, w, -⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    have s' : SymplecticTransfer.IsNormalizedSphericalGL (extendByZeroWhittaker W v) := by rw [extendByZeroWhittaker, dif_neg h]; exact s h
    have hK : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, extendByZeroWhittaker W v (g * k₀) = extendByZeroWhittaker W v g := fun k₀ hk g => congrFun (s'.2 k₀ hk) g
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (Submodule.subset_span (wh v h))
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, fun z => by simpa [e, z, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using s'.1, fun k₀ hk =>
      sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero S fun x => by
        have := hK k₀ hk x
        simp only [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
        rw [map_sub, map_sub, this, sub_self])⟩
    have a' : ∀ x ∈ D.φ.D v, ∃ z : ℂ, |z.re| ≤ max b 0 ∧ x = ch (nu _ z) := fun x m =>
      (a x m).imp fun z p => ⟨p.1.trans (le_max_left _ _), p.2⟩
    obtain ⟨r1, r2, r3⟩ := RankinSelbergTheory.le_unr two_pos one_pos g (gχ v) hα (((LocalCoefficients.BaseChangeRankOne.one_loc χ v).hecke (χ.loc_cont v) fun _ => (χ.loc v (SymplecticTransfer.unif v) : ℂ)).2 ⟨d, rfl⟩)
      (G v).1 (G v).2 w (wχ v _) (L v h)
    exact ⟨α, RankinSelbergTheory.cs_of_fix ⟨Λ, S⟩ hα c (wh v h) s'.1 hK, fun i => ⟨RankinSelbergTheory.hecke_ne hα i, LocalWhittakerBounds₃.sat_bd _ h hα a' i, sat_bd' _ h hα a' i⟩,
      r1, r2, congrFun (r3 c)⟩
  have li : ∀ v x, (χ.pow (-1)).loc v x = (χ.loc v x)⁻¹ := fun v x => by simp [Hecke.loc_apply, Hecke.pow]
  refine ⟨P, Pd, ε, fun v h a m => ?_, e, e', fun v h => ⟨(RankinSelbergTheory.quot_ent (q1 v h)).1, (RankinSelbergTheory.quot_ent (q1 v h)).2,
    (RankinSelbergTheory.quot_ent (q2 v h)).1, (RankinSelbergTheory.quot_ent (q2 v h)).2, fun s => by simpa [sgn_loc] using q3 v h s⟩,
    gd.mono fun v ⟨_, a⟩ => a.2.2.2.2, fun E hE => ⟨u, ur, fun v h => ⟨(gw v h).cont (wh v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α, a.1, fun i => ⟨(a.2.1 i).1, (a.2.1 i).2.1⟩, a.2.2.1⟩⟩, ?_⟩,
    fun E hE => ⟨fun a => by simp [Hecke.pow, u a], fun v h x n => by rw [li, ur v h x n, inv_one],
      fun v h => ⟨(gw v h).contragredient_inv.cont (wd v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α⁻¹, RankinSelbergTheory.cs_tilde a.1 fun i => (a.2.1 i).1,
        fun i => ⟨inv_ne_zero (a.2.1 i).1, (a.2.1 i).2.2⟩, by rw [a.2.2.2.1]; congr 1; funext; simp [li]⟩⟩, ?_⟩⟩
  · exact IsClassRankinSelbergData.any (gχ v) (out_good ((D.φ.gen v h).1 a m).1).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact hP v a ((D.φ.gen v h).1 a m))
  · have := RankinSelbergTheory.cvJ (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _)
    rwa [fj0 (wh v h)] at this
  · exact fun z => by simpa [z] using (lt v h).1.1
  · have := q1 v h
    rw [RankinSelbergTheory.psiJ_eq_zeta_integrand, fj0 (wh v h)] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)
  · have := RankinSelbergTheory.converges_dual_zetaIntegrand (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _) 1
    rwa [SymplecticTransfer.rightTranslate_one₃, fj0 (wd v h), tilde_cg_eq_cg_inv] at this
  · exact fun z => by simpa [z] using (lt v h).2.1.1
  · have := q2 v h
    rw [weylElement_two_one, SymplecticTransfer.rightTranslate_one₃, RankinSelbergTheory.psiJ_eq_zeta_integrand, show 2 - 1 - 1 = 0 from rfl, fj0 (wd v h), tilde_cg_eq_cg_inv] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
section
open BaseChangeAndInduction BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
variable (D : Dat k) (W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2) (A : RP k → GL (Fin 2) ℝ → ℂ) (B : CP k → GL (Fin 2) ℂ → ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ)
def RankTwoTorusWhittakerFunction : G k 1 → ℂ := pW (fA (fun w x => A w (d1 x)) fun w x => B w (d1 x)) (HS D.S 0 (extendByZeroWhittaker W))
def Pd : G k 1 → ℂ := pW (fA (fun w x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) fun w x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹))
  (HS D.S (-f) fun v => tilde (extendByZeroWhittaker W v))
set_option maxHeartbeats 400000 in
theorem functionalEquation_gaussian_integral (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (η : Measure (G k 1)) [η.IsHaarMeasure]
    [η.IsInvInvariant] [SFinite η] : ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ A B, (∀ w, A w ∈ D.𝒲R w) →
    (∀ w, B w ∈ D.𝒲C w) → ∀ χ : Hecke k, UH χ → (∀ v ∈ D.S, χ.Unr v) →
    Integrable (fun x => RankTwoTorusWhittakerFunction D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    Integrable (fun x => Pd D W A B f x⁻¹ * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    ∫ x, RankTwoTorusWhittakerFunction D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2) ∂η =
      ∫ x, c * (Pd D W A B f x⁻¹ * χ.χ (adelicDet x)) * cexp (-(lg x : ℂ) ^ 2) ∂η := by
  obtain ⟨c₀, f, nice⟩ := D.nice
  obtain ⟨ν, hν, N⟩ := ex_nu k giMeas
  obtain ⟨c, -, C⟩ := euler_ex RankinSelbergTheory.Eu.euler inferInstance (fd_univ η) (sec_of ν)
  refine ⟨c₀ * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u, f, fun W hW A B hA hB χ u ur => ?_⟩
  generalize hc' : c₀ * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u = c'
  obtain ⟨e₀, t, l, r, ai⟩ := tg χ u
  obtain ⟨E, Ed, dE, pE, dEd, pEd, H⟩ := nice χ e₀ t l r u ur ai
  obtain ⟨P, Pd', ε, le, e, e', loc, ε1, s1, s2⟩ := sides D hW u ur
  obtain ⟨H1, H2⟩ := H P Pd' ε le
  have big : ∀ᶠ s in lR, D.x₀ ≤ s.re := tendsto_comap.eventually_ge_atTop _
  have ir : ∀ w x, ((χ.pow (-1)).re w x : ℂ) = chR (e₀ w) (-(t w * I)) x := fun w x => by
    rw [← Loc.realChar_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.1, map_inv]; simp [Hecke.re, Hecke.pow]
  have ic : ∀ w x, ((χ.pow (-1)).co w x : ℂ) = chC (-l w) (-(r w * I)) x := fun w x => by
    rw [← Loc.chC_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.2, map_inv]; simp [Hecke.co, Hecke.pow]
  obtain ⟨h1, T, d1', o1, z1⟩ := zeta_integral_one_side (s1 E (big.mono fun s a => (H1 s a).1)) 0 (fun w => kf1 (D.re w).1 (hA w))
    (fun w => kf1 (D.co w).1 (hB w)) ai.1 ai.2 C N
  obtain ⟨h2, T', d2', o2, z2⟩ := zeta_integral_one_side (s2 Ed (big.mono fun s a => (H1 s a).2)) (-f)
    (fun w => kf2 (D.re w).1 (fun _ => D.uh _) (hA w)) (fun w => kf2 (D.co w).1 (fun _ => D.uh _) (hB w)) ir ic C N
  have nS : ∀ {T : Finset (AutomorphicTensorProduct.Pl k)}, Disjoint D.S T → ∀ v ∈ T, v ∉ D.S := fun d v m => Finset.disjoint_right.1 d m
  obtain ⟨L1, hL1⟩ : ∃ L : ℂ → ℂ, L = fun s => c * ((∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) *
    ∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) * (E s * ∏ v ∈ T, e v s) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L : ℂ → ℂ, L = fun s => c' * (c * ((∏ w, Zk (fun x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) (chR (e₀ w) (-(t w * I))) s) *
    ∏ w, Zk (fun x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (chC (-l w) (-(r w * I))) s) * (Ed s * (∏ v ∈ T', e' v s) *
      ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ (-f) u)) := ⟨_, rfl⟩
  have b1 : PolyBoundedInVerticalStrips D.α L1 := hL1 ▸ ((PolyBoundedInVerticalStrips.const _ _).mul h1).mul ((PolyBoundedInVerticalStrips.of dE pE).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d1' v m)).1 (loc v (nS d1' v m)).2.1))
  have b2 : PolyBoundedInVerticalStrips D.α L2 := hL2 ▸ (PolyBoundedInVerticalStrips.const _ _).mul (((PolyBoundedInVerticalStrips.const _ _).mul h2).mul (((PolyBoundedInVerticalStrips.of dEd pEd).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d2' v m)).2.2.1 (loc v (nS d2' v m)).2.2.2.1)).mul (PolyBoundedInVerticalStrips.prod _ fun u _ => polyBoundedInVerticalStrips_monomial_zpow _ _ _ _)))
  have eq : ∀ s : ℂ, D.α < s.re → s.re < 1 - D.α → L1 s = L2 (1 - s) := fun s p q => by
    have fin := eventually_cofinite.1 (ε1.and (LocalCoefficients.BaseChangeRankOne.unr_ae χ))
    let U := (T ∪ T' ∪ fin.toFinset) \ D.S
    have g : ∀ v, v ∉ T ∪ T' ∪ fin.toFinset → (∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) :=
      fun v m => by_contra fun k => m (Finset.mem_union_right _ (fin.mem_toFinset.2 k))
    have x1 : ∏ v ∈ T, e v s = ∏ v ∈ U, e v s := Finset.prod_subset (fun v m => by simp [U, m, nS d1' v m]) fun v m n => by
      rw [o1 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x2 : ∏ v ∈ T', e' v (1 - s) = ∏ v ∈ U, e' v (1 - s) := Finset.prod_subset (fun v m => by simp [U, m, nS d2' v m])
      fun v m n => by rw [o2 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x3 := Ai.fpS (S := D.S) (fun v => ((D.φ.D v).map fun a => ε v a s).prod) _ fun v m _ => (g v m).1 s
    have x4 := neg_one χ U fun v m => by
      by_cases h : v ∈ D.S
      · exact ur v h _ (by simp)
      · exact (g v fun k => m (Finset.mem_sdiff.2 ⟨k, h⟩)).2 _ (by simp)
    have x5 : ∏ u ∈ D.S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u =
        (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u) *
        ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ (-f) u := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Pi.neg_apply, _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, mul_inv, ← cpow_neg, mul_left_comm, ← cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0]
      congr 3
      · simp [Hecke.loc_apply, Hecke.pow]
      · ring
    simp only [hL1, hL2, ← hc', (D.re _).2 _ _ _ (hA _) s p q, (D.co _).2 _ _ _ (hB _) s p q, x1, x2, Finset.prod_mul_distrib]
    rw [H2 s p q, x3, x5, Finset.prod_congr rfl fun v m => (loc v (Finset.mem_sdiff.1 m).2).2.2.2.2 s]
    simp only [Finset.prod_mul_distrib]
    simp only [ai.1, ai.2, Units.val_neg, Units.val_one] at x4
    linear_combination (-(c * c₀ * (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u) *
      (∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ (-f) u) *
      (∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) * (∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) *
      (∏ w, D.γR w (e₀ w) (t w) s) * (∏ w, D.γC w (l w) (r w) s) * (∏ v ∈ U, ((D.φ.D v).map fun a => ε v a s).prod) *
      Ed (1 - s) * ∏ v ∈ U, e v s)) * x4
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 (z1.and z2)
  let b := max x 0 + 1
  have hb : ∀ s : ℂ, s.re = b → x < (s + 1 / 2).re := fun s p => by simp [p, b]; linarith [le_max_left x 0]
  have b0 : 1 ≤ b := by simp [b]
  have y1 : ∀ s : ℂ, s.re = b → Integrable (fun g => RankTwoTorusWhittakerFunction D W A B g * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, RankTwoTorusWhittakerFunction D W A B g * χ.χ (adelicDet g) * cexp (s * lg g) ∂η = L1 (s + 1 / 2) := fun s p => by
    have := (hx _ (hb s p)).1
    simp only [add_sub_cancel_right, ad_exp, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    rw [hL1]; exact this
  have y2 : ∀ s : ℂ, s.re = -b → Integrable (fun g => Pd D W A B f g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, c' * (Pd D W A B f g⁻¹ * χ.χ (adelicDet g)) * cexp (s * lg g) ∂η = L2 (1 - (s + 1 / 2)) := fun s p => by
    obtain ⟨i, j⟩ := (hx (-s + 1 / 2) (hb _ (by simp [p]))).2
    have k : ∀ g : G k 1, Pd D W A B f g⁻¹ * (χ.pow (-1)).χ (adelicDet g⁻¹) * (ad g⁻¹ : ℂ) ^ (-s + 1 / 2 - 1 / 2) =
        Pd D W A B f g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g) := fun g => by simp [ad_exp, logAbsDet_inv, adelicDet_inv, Hecke.pow]
    refine ⟨i.comp_inv.congr (.of_forall k), ?_⟩
    simp only [mul_assoc c', ← k]
    rw [integral_const_mul, integral_inv_eq_self fun g => Pd D W A B f g * (χ.pow (-1)).χ (adelicDet g) * (ad g : ℂ) ^ (-s + 1 / 2 - 1 / 2),
      show 1 - (s + 1 / 2) = -s + 1 / 2 by ring]
    rw [hL2]; exact congrArg (c' * ·) j
  exact ⟨gauss_int (y1 b rfl).1, gauss_int (b := -b) (y2 (-b : ℝ) rfl).1, glue D.a1 b0 b1 b2 eq (y1 b rfl).1
    (by simpa only [mul_assoc] using (y2 (-b : ℝ) rfl).1.const_mul c') (fun s p => (y1 s p).2) fun s p => (y2 s p).2⟩
end
end
end SolubleTowers.UnitaryConverseRankTwo
end
end
section
noncomputable section
namespace SolubleTowers.UnitaryConverseRankTwo
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
section
open BaseChangeAndInduction BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
variable {k : Fld} [NumberField k]
section emb
variable {A A' : Type} [CommRing A] [CommRing A']
end emb
variable (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (g : G2 k) (f : AutomorphicTensorProduct.Pl k → ℤ)
theorem torus_integrand_eq_rankTwoWhittakerProduct (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    RankTwoTorusWhittakerFunction D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) x =
      iS D.S 0 x * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (e2 x * g) := by
  have e : ∀ v, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v x.2) = cp v (e2 x).2 := fun v => (emb_map _ _).symm
  rw [RankTwoTorusWhittakerFunction, pW, hs_eq x (by simp only [e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), RankTwoWhittakerProduct, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [diagOne_glOneEntry, e, SymplecticTransfer.rightTranslate_apply₂, Prod.snd_mul, map_mul]
  rw [mul_left_comm]; congr 2
  exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2]; rfl
theorem dual_integrand_eq_rankTwoWhittakerProduct (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    Pd D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) f x⁻¹ =
      iS D.S (-f) x⁻¹ * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g) := by
  have e : ∀ v, SymplecticTransfer.Jn 2 _ * SymplecticTransfer.invTranspose (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v (x⁻¹).2)) = cp v (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x).2 := fun v => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_embed, Prod.snd_mul, map_mul, localComponent_rationalPoint, J_map]; congr 1
    refine Eq.trans (congrArg _ ?_) (emb_map _ _).symm
    rw [Prod.snd_inv, map_inv]; ext i j; rw [Subsingleton.elim i j]; simp [SymplecticTransfer.invTranspose]
  rw [Pd, pW, hs_eq x⁻¹ (by simp only [RankinSelbergTheory.tilde_eq, e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), RankTwoWhittakerProduct, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [RankinSelbergTheory.tilde_eq, e]
  simp only [← glOneEntry_inv, diagOne_glOneEntry, SymplecticTransfer.rightTranslate_apply₂, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, inv_inv]
  rw [mul_left_comm]; congr 2
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_ <;> congr 1 <;>
      exact congrArg (· * _ * _) (J_map _).symm
  · exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2, Prod.snd_mul (_ * _), map_mul]; rfl
theorem cen (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (a : kˣ) (h : G2 k) :
    ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ a) * h)‖ = ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) h‖ := by
  rw [← adelicScalar_principalIdele]
  simp only [RankTwoWhittakerProduct, norm_mul, norm_prod, UnitaryConverseTheorem.productOutside_def]
  rw [show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl, show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl,
    map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _), map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _)]
  congr 1
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_
    · exact (congrArg _ ((D.re w).1.cen _ (D.hWR w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
    · exact (congrArg _ ((D.co w).1.cen _ (D.hWC w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
  · refine finprod_congr fun v => ?_
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ v.2
    obtain ⟨Λ, S⟩ := RankinSelbergTheory.isIrreducibleGeneric_of_generic g (CuspFormLocalComponents₂.psi_good v.1).1 (CuspFormLocalComponents₂.psi_good v.1).2 w
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 v)
    have c := cc_spec (x := ptV k v.1) g
    rw [← multisetCentralChar_support (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp), sp] at c
    rw [e, Prod.snd_mul, map_mul, show cp v.1 (scA (principalIdele₂ k a) : G2 k).2 = GeneralLinearGroup.scalar _ _ from (scalar_map' (ev v.1) _).symm]
    have c' : ∀ z y, (rho D.φ v.1).π (GeneralLinearGroup.scalar _ z) y = (ccM ((D.φ.D v.1).bind LocalHarmonicAnalysis.LinkedSegments.supp) z : ℂ) • y := fun z y =>
      LinearMap.congr_fun (c z) y
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply, c', map_smul, smul_eq_mul, normHom_apply, (D.loc v v.2).2 _, one_mul]
def PrescribedNormElements : Set kˣ := {a | ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u (a : k)‖ = SymplecticTransfer.qv u ^ (-f u)}
def tV (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (a : PrescribedNormElements D f) (h : G2 k) : ℂ := RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 ((a : kˣ) : k)) * h)
theorem v_bd (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    (∀ h, Summable fun a => tV D f (UnitaryConverseTheorem.productOutside W) a h) ∧ Continuous fun h => ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a h := by
  rcases isEmpty_or_nonempty (PrescribedNormElements D f) with n | ⟨⟨β⟩⟩
  · exact ⟨fun _ => .of_finite, by simpa using continuous_const⟩
  let i : PrescribedNormElements D f → SU D.S := fun a => ⟨β * a.1⁻¹, fun u m => by
    simp [β.2 u m, a.2 u m, (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).ne']⟩
  have inj : Function.Injective i := fun a b e => Subtype.ext (by simpa [i] using e)
  let γ := rationalToAdelicGL₄ k _ (dk1 ((β.1⁻¹ : kˣ) : k) * SymplecticTransfer.Jn 2 k)
  have e : ∀ a h, ‖tV D f (UnitaryConverseTheorem.productOutside W) a h‖ = ‖RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 ((i a : kˣ) : k)) * (γ * h))‖ := fun a h => by
    rw [tV, ← cen D hW a.1 (_ * (γ * h)), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 4; ext1
    simp only [Units.val_mul, antidiagonal_two_val, diagOne_unit_val]
    ext p q; fin_cases p <;> fin_cases q <;> simp [mul_apply, i]
    field_simp
  refine ⟨fun h => .of_norm (by simp only [e]; exact (sum_pure D hF hW (γ * h)).comp_injective inj),
    continuous_iff_continuousAt.2 fun h₀ => ?_⟩
  obtain ⟨Ω, c, n⟩ := exists_compact_mem_nhds (γ * h₀)
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_rankTwoWhittakerProduct_diagonal_le D hF hW (c.image continuous_snd)
  obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn LocalWhittakerBounds₃.hI_cont.continuousOn
  refine (continuousOn_tsum (s := (γ * ·) ⁻¹' Ω) (u := fun a => C * M ^ B * t (i a)) (fun a =>
    ((continuous_rankTwoWhittakerProduct D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    ((ts.comp_injective inj).mul_left _) fun a h m => ?_).continuousAt ((continuous_const.mul continuous_id).continuousAt n)
  refine (e a h).trans_le ((hb _ _ ⟨_, m, rfl⟩).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 _)))
  exact pow_le_pow_left₀ (zero_le_one.trans (LocalWhittakerBounds₃.hI_one_le _)) ((le_abs_self _).trans (hM _ m)) _
theorem uv (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) : ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ),
    ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ g, U D (UnitaryConverseTheorem.productOutside W) g = c * ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a g := by
  obtain ⟨η, η1, η2, η3⟩ := exists_invInvariant_haar_glOne (k := k)
  obtain ⟨c, f, H⟩ := functionalEquation_gaussian_integral D tg η
  refine ⟨c, f, fun W hW g => ?_⟩
  replace H := H _ (hW.rt hF g.2) _ _ (fun w => (D.re w).1.rt _ (D.hWR w).1 (g.1.1 w)) fun w => (D.co w).1.rt _ (D.hWC w).1 (g.1.2 w)
  simp only [torus_integrand_eq_rankTwoWhittakerProduct D g hF hW, dual_integrand_eq_rankTwoWhittakerProduct D g f hF hW] at H
  let Ψ : G k 1 → ℂ := fun x => (iS D.S 0 x * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (e2 x * g) -
    c * (iS D.S (-f) x⁻¹ * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g))) * cexp (-(lg x : ℂ) ^ 2)
  obtain ⟨i1, i2, -⟩ := H (Hecke.one k) (fun _ => by simp [Hecke.one]) fun v _ x _ => by simp [Hecke.loc_apply, Hecke.one]
  have z := tsum_eq_zero_of_char_integrals_vanish (η := η) (Ψ := Ψ) (T := fun x => (U D (UnitaryConverseTheorem.productOutside W) (e2 x * g) - c * ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a (e2 x * g)) *
      cexp (-(lg x : ℂ) ^ 2)) ((i1.sub (i2.const_mul c)).congr (.of_forall fun x => by simp [Ψ, Hecke.one]; ring))
    (fun χ u t => ?_) ((((cont_pure D hF hW).comp (e2_cont.mul continuous_const)).sub (continuous_const.mul
      ((v_bd D f hF hW).2.comp (e2_cont.mul continuous_const)))).mul (by have := continuous_logAbsDet₃ (k := k); fun_prop)) ?_
  · simpa [e2_one, sub_eq_zero] using z
  · let χ' : Hecke k := ⟨(χ.comp scH).toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (u.1.comp continuous_adelicScalar), fun a =>
      Units.ext (t _ ⟨_, (adelicScalar_principalIdele a).symm⟩)⟩
    have e : ∀ x, (χ'.χ (adelicDet x) : ℂ) = χ x := fun x => congrArg χ (adelicScalar_adelicDet x)
    by_cases ur : ∀ v ∈ D.S, χ'.Unr v
    · obtain ⟨j1, j2, j3⟩ := H χ' (fun a => u.2 _) ur
      simp only [e, mul_assoc c] at j1 j2 j3
      rw [← sub_eq_zero, ← integral_sub j1 (j2.const_mul c)] at j3
      rw [← j3]; exact integral_congr_ae (.of_forall fun x => by simp only [Ψ]; ring)
    · simp only [Hecke.Unr, not_forall] at ur
      obtain ⟨v, m, y, n, ne⟩ := ur
      let j : G k 1 := scA (localIdeleEmbedding₂ v y)
      have j2 : ∀ u, cp u j.2 = GeneralLinearGroup.scalar _ (evI u (localIdeleEmbedding₂ v y)) := fun u => (scalar_map' (ev u) _).symm
      have j3 : ∀ u, ‖(cp u j.2).val.det‖ = 1 := fun u => by
        rw [j2]; by_cases h : u = v
        · subst h; simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg _ (ev_update_self u 1 y.val)).trans n
        · simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg Norm.norm (ev_update_ne h 1 y.val)).trans (by simp)
      have j4 : ∀ m x, iS D.S m (j * x) = iS D.S m x := fun m x => by
        simp only [iS_eq, Prod.snd_mul, map_mul, Units.val_mul, det_mul, norm_mul, j3, one_mul]
      have j5 : ∀ γ x, RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (γ * e2 (j * x) * g) = RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (γ * e2 x * g) := fun γ x => by
        have a : (e2 j).1 = 1 := by simp [e2, j, scA, localIdeleEmbedding₂]; exact ⟨rfl, rfl⟩
        simp only [RankTwoWhittakerProduct, e2_mul, Prod.fst_mul, a, one_mul]; congr 1
        refine UnitaryConverseTheorem.apply_congr hW.mem fun u hu => ?_
        have : cp u (e2 j).2 = 1 := (emb_map _ _).trans (by
          rw [show GeneralLinearGroup.map (ev u) j.2 = _ from j2 u, show evI u (localIdeleEmbedding₂ v y) = 1 from
            Units.ext (ev_update_ne (fun h : u = v => hu (by rw [h]; exact m)) 1 y.val), map_one, map_one])
        simp only [Prod.snd_mul, map_mul, this, one_mul]
      have j6 : ∀ x, Ψ (j * x) = Ψ x := fun x => by
        have l : lg j = 0 := by rw [lg, ad, adelicDet_adelicScalar_fin_one, ideleNorm_localIdeleInclusion, n, Real.log_one]
        have := j5 1 x
        simp only [one_mul] at this
        have k : iS D.S (-f) (j * x)⁻¹ = iS D.S (-f) x⁻¹ := by rw [← j4 _ (j * x)⁻¹]; congr 1; rw [comm1 j x, _root_.mul_inv_rev, mul_inv_cancel_left]
        simp only [Ψ, j4, j5, this, k, logAbsDet_mul₂, l, zero_add]
      have := integral_mul_left_eq_self (μ := η) (fun x => χ x * Ψ x) j
      simp only [map_mul, j6, mul_assoc, integral_const_mul] at this
      exact (mul_eq_zero.1 (show (χ j - 1) * _ = 0 by rw [sub_mul, this, one_mul, sub_self])).resolve_left fun h => ne (Units.ext ((congrArg _ (χ'.loc_apply v y)).trans (sub_eq_zero.1 h)))
  · have o : ∀ᶠ x : G k 1 in 𝓝 1, ∀ u ∈ D.S, ‖(cp u x.2).val.det‖ = 1 := (eventually_all_finset _).2 fun u _ =>
      ((SymplecticTransfer.integralGLSubgroup_open.preimage ((SymplecticTransfer.glMap_cont (ev_cont u)).comp continuous_snd)).eventually_mem
        (show cp u (1 : G k 1).2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 1) by simp [one_mem])).mono fun x m => SymplecticTransfer.norm_det_K m
    filter_upwards [o] with x hx
    rw [sum_sc fun γ => Ψ (γ * x)]
    have a1 : ∀ a : kˣ, iS D.S 0 (sc a * x) * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (e2 (sc a * x) * g) =
        (SU D.S).indicator (fun a : kˣ => RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 (a : k)) * (e2 x * g))) a := fun a => by
      rw [iS_eq, e2_mul, e2_sc, mul_assoc, indicator, ite_mul, one_mul, zero_mul]
      exact if_congr (forall₂_congr fun u m => by rw [norm_det_scalar_mul, hx u m, mul_one]; simp) rfl rfl
    have a2 : ∀ a : kˣ, iS D.S (-f) (sc a * x)⁻¹ * RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 (sc a * x) * g) =
        (PrescribedNormElements D f).indicator (fun a : kˣ => RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * (e2 x * g))) a := fun a => by
      rw [iS_eq, e2_mul, e2_sc, indicator, ite_mul, one_mul, zero_mul]
      exact if_congr (forall₂_congr fun u m => by rw [norm_det_inv₂, norm_det_scalar_mul, hx u m, mul_one, inv_eq_iff_eq_inv]; simp)
        (by simp only [map_mul, mul_assoc]) rfl
    have l : ∀ a, lg (sc a * x) = lg x := fun a => by rw [logAbsDet_mul₂, @Lat.lg _ cg1 _ _ _ _ lat (sc a) ⟨_, rfl⟩, zero_add]
    simp only [Ψ, a1, a2, l]
    have s1 := (summable_subtype_iff_indicator (s := SU D.S) (f := fun a : kˣ =>
      RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 (a : k)) * (e2 x * g)))).1 (sum_pure D hF hW (e2 x * g)).of_norm
    have s2 := (summable_subtype_iff_indicator (s := PrescribedNormElements D f) (f := fun a : kˣ =>
      RankTwoWhittakerProduct D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * (e2 x * g)))).1 ((v_bd D f hF hW).1 (e2 x * g))
    rw [tsum_mul_right, s1.tsum_sub (s2.mul_left c), tsum_mul_left, ← tsum_subtype, ← tsum_subtype]
    rfl
end
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open BaseChangeAndInduction.GL2ConverseAnalysis AutomorphicRepresentationsGL
theorem lowB (tg : TateG) (hF : RankTwoLocalFamily) : LowerUnipotentInvariance := fun k _ D => by
  obtain ⟨c, f, H⟩ := uv D (fun χ u => (tg k χ u).1) (hF k D)
  refine ⟨D.S.sup fun u => (f u).toNat, fun r hr ξ hξ q hq => ?_⟩
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => ∀ g, U D ξ (rationalToAdelicGL₄ k _ (lowerUnipotentGL2₂ q) * g) = U D ξ g) (fun W hW g => ?_) (fun g => by simp [U, rankTwoWhittakerProduct_zero])
    (fun x a y b p p' g => ?_) (fun s x a p g => by simp only [U, rankTwoWhittakerProduct_smul_apply, tsum_mul_left] at p ⊢; rw [p]) hξ
  · rw [H W hW, H W hW]
    refine congrArg _ (tsum_congr fun a => ?_)
    rw [tV, tV, ← rankTwoWhittakerProduct_upperUnipotent_mul D hW.mem (q / a.1) (fun u m => ?_) (_ * g), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    · congr 3; ext1
      simp only [Units.val_mul, antidiagonal_two_val, diagOne_unit_val, upperUnipotent_val₅, lowerUnipotent_val₄]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [map_div₀, norm_div, a.2 u m, div_le_one (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _)]
      refine ((vle_iff _ r).1 (hq u m)).trans (zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ u).le ?_)
      have := (Finset.le_sup (f := fun u => (f u).toNat) m).trans hr
      omega
  · have s := fun ξ h g => ((conv_of D (hF k D) (ξ := ξ) h).1 g).of_norm
    simp only [U, rankTwoWhittakerProduct_add_apply] at p p' ⊢
    rw [(s x a _).tsum_add (s y b _), (s x a _).tsum_add (s y b _), p, p']
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem rankTwoWhittakerProduct_diagonal_mul_eq_mul_char (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (x : (RP k → ℝ) × (CP k → ℂ)) {a : k} (ha : a ≠ 0) (t : ℝ) :
    RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t) = RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a)) * eR (lam x a) t := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ)) * D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.1 w) :=
    fun w => by
      show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a) * toGL !![(1 : ℝ), t * x.1 w; 0, 1]) =
        _ * D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((reE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.re w).1.wh _ (D.hWR w).1 _ _
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ)) *
        D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.2 w) := fun w => by
      show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a) * toGL !![(1 : ℂ), (t : ℂ) * x.2 w; 0, 1]) =
        _ * D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((coE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.co w).1.wh _ (D.hWC w).1 _ _
  have hf : (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).2 = (rationalToAdelicGL₄ k (Fin 2) (dk1 a)).2 := by
    simp [gt]
  rw [RankTwoWhittakerProduct, RankTwoWhittakerProduct, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  have e : (∑ w : RP k, 2 * Real.pi * I * ((dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ) : ℂ)) +
      ∑ w : CP k, 2 * Real.pi * I * ((dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ) : ℂ) =
      2 * Real.pi * I * ((lam x a * t : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [BaseChangeAndInduction.Cp.lam, add_mul, Finset.sum_mul, Finset.sum_mul]
    push_cast
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · simp only [RCLike.re_to_real]; push_cast; ring
    · rw [show coE w a * ((t : ℂ) * x.2 w) = (t : ℂ) * (coE w a * x.2 w) by ring, RCLike.re_to_complex,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      push_cast; ring
  rw [eR, ← e, Complex.exp_add]
  ring
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem nzD (hA : RankTwoSeriesConvergence) (hF : RankTwoLocalFamily) : NzD := by
  intro k _ D
  obtain ⟨ξ, hξ, h1⟩ := UnitaryConverseTheorem.exists_one (hF k D)
  refine ⟨ξ, hξ, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx⟩ := exists_x (k := k)
  haveI := countable_k (k := k)
  haveI : Countable kˣ := Function.Injective.countable Units.val_injective
  have hinj : Function.Injective fun a : SU D.S => lam x ((a : kˣ) : k) := fun a b e => by
    by_contra hab
    have : ((a : kˣ) : k) - ((b : kˣ) : k) ≠ 0 := sub_ne_zero.2 fun e' => hab (Subtype.ext (Units.ext e'))
    exact hx _ this (by rw [lam_sub]; exact sub_eq_zero.2 e)
  have hsum : Summable fun a : SU D.S => ‖RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)))‖ := by
    simpa using (hA k D ξ hξ).1 1
  have h0 : ∀ t : ℝ, ∑' a : SU D.S, RankTwoWhittakerProduct D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k))) * eR (lam x ((a : kˣ) : k)) t = 0 :=
    fun t => by
      have := hcon (gt x t) rfl
      unfold U at this
      rw [← this]
      exact tsum_congr fun a => (rankTwoWhittakerProduct_diagonal_mul_eq_mul_char D ξ x (a : kˣ).ne_zero t).symm
  have h1S : (1 : kˣ) ∈ SU D.S := fun u _ => by simp
  have := bohr _ _ hinj hsum h0 ⟨1, h1S⟩
  have hd : dk1 (1 : k) = 1 := Units.ext (by
    rw [diagOne_val (one_ne_zero : (1 : k) ≠ 0)]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [Units.val_one, hd, map_one, RankTwoWhittakerProduct] at this
  refine (mul_ne_zero (mul_ne_zero ?_ ?_) h1) this
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWR w).2
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWC w).2
end
end
end SolubleTowers.UnitaryConverseRankTwo
end
end
section
noncomputable section
namespace SolubleTowers.UnitaryConverseRankTwo
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
section
open BaseChangeAndInduction BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
section
open BaseChangeAndInduction BaseChangeAndInduction.Cp
end
theorem cogdell_piatetski_shapiro_rank_two_of_automorphy (hs : UnitaryConverseTheorem.LeviDiscreteSpectrumComponents) (ha : UnitaryConverseTheorem.ExistsCuspidalRealisation₂) (hb : UnitaryConverseTheorem.HeckeRelationsLocalMaps₂) (hC : RankTwoAutomorphicFamily) (hD : NzD) (hF : RankTwoLocalFamily)
    (hE : ClassE) : SolubleTowers.Cv.CogdellPiatetskiShapiroRankTwoUnitary := by
  intro k _ S φ ω α x₀ 𝒲R 𝒲C γR γC hS hα0 hα1 hω hloc hR hCo hN
  choose WR hWR using fun w => (hR w).1.ne
  choose WC hWC using fun w => (hCo w).1.ne
  let D : Dat k := ⟨S, φ, ω, α, x₀, 𝒲R, 𝒲C, γR, γC, hS, hα0, hα1, hω, hloc, hR, hCo, hN, WR, WC, hWR, hWC⟩
  obtain ⟨r₀, hr⟩ := hC k D
  obtain ⟨Ψ, hΨ⟩ := hr r₀ le_rfl
  obtain ⟨ξ, hξ, g, hg, hU⟩ := hD k D
  have hA : UnitaryConverseTheorem.AutFam (Cp.WhittakerSpan D.φ) Ψ := by
    refine ⟨fun ξ hξ => ⟨(hΨ ξ hξ).1, (hΨ ξ hξ).2.1, (hΨ ξ hξ).2.2.1, (hΨ ξ hξ).2.2.2.1⟩, ξ, hξ, fun h0 => hU ?_⟩
    rw [← (hΨ ξ hξ).2.2.2.2 g (by rw [hg]; exact Cp.inCongruenceSubgroup_one _ _), h0]; rfl
  obtain ⟨l, ρ, R, H, hH⟩ := ha hs k S 2 (Cp.WhittakerSpan D.φ) (by norm_num) (hF k D) Ψ hA
  obtain ⟨z, hz⟩ := hb k S 2 (Cp.WhittakerSpan D.φ) (by norm_num) (hF k D) l ρ R H hH
  obtain ⟨A, h1, h2⟩ := hE k D ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
  exact ⟨A, h1, fun v hv => (h2 v hv).1⟩
end
end
section
section
open BaseChangeAndInduction BaseChangeAndInduction
theorem converseRankTwoUnitary_of_spectral (hs : UnitaryConverseTheorem.LeviDiscreteSpectrumComponents) (ha : UnitaryConverseTheorem.ExistsCuspidalRealisation₂) (hb : UnitaryConverseTheorem.HeckeRelationsLocalMaps₂) (hA : RankTwoSeriesConvergence) (hB : LowerUnipotentInvariance) (hF : RankTwoLocalFamily)
    (hE : ClassE) : SolubleTowers.Cv.CogdellPiatetskiShapiroRankTwoUnitary :=
  cogdell_piatetski_shapiro_rank_two_of_automorphy hs ha hb (rankTwoAutomorphicFamily_of_convergence hA hB) (nzD hA hF) hF hE
theorem converseRankTwoUnitary_of_local (hA : RankTwoSeriesConvergence) (hB : LowerUnipotentInvariance) (hF : RankTwoLocalFamily) (hE : ClassE) : SolubleTowers.Cv.CogdellPiatetskiShapiroRankTwoUnitary :=
  converseRankTwoUnitary_of_spectral UnitaryConverseTheorem.tSpec UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.heckeRelationsLocalMaps hA hB hF hE
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section
open BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.LocalWhittakerBounds₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}

theorem rankTwoLocalFamily_holds : RankTwoLocalFamily := fun k _ D => by
  have WS : ∀ v : SymplecticTransfer.Pf k D.S, ∃ Λ, LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (rho D.φ v.1).π (ψv v.1) Λ := fun v =>
    LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 (rho_spec D.φ v.2).1 (rho_spec D.φ v.2).2.1
  refine ⟨fun v => whittakerSpan_rightInvariant D.φ v, fun v W hW => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, rfl⟩ := wf_of_mem Sw hW
    exact SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 Sw.s y).mono fun j e => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply, e])
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, hy⟩ := Sw.one
    exact ⟨_, Submodule.subset_span (Sw.wh.2 ⟨y, rfl⟩), by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy]⟩
  · obtain ⟨b, hb⟩ := D.φ.unr
    have hu : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.Unram v.1 (ψv v.1) ∧
        ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
      Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb)
    filter_upwards [hu] with v ⟨un, hv⟩
    obtain ⟨g, w, sp⟩ := rho_spec D.φ v.2
    have e : (D.φ.D v.1).bind supp = D.φ.D v.1 := bind_self _ fun a ha => by
      obtain ⟨z, -, rfl⟩ := hv a ha
      exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
    have s : (rho D.φ v.1).Sph := sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1) (D.φ.gen v.1 v.2).1 (D.loc v.1 v.2).1
      (fun a ha => let ⟨z, _, h⟩ := hv a ha; ⟨z, h⟩) g (by rw [sp, e])
    exact exists_spherical_whittaker_one g w s (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 un
end
end
section
open NumberField Filter Matrix
open scoped Classical
section
open BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct ClassEmbedsInProduct Dat)
section
open BaseChangeAndInduction AutomorphicTensorProduct.Xc
variable {k : Fld} [NumberField k]
end
open Xc in
theorem classe : ClassE := by
  intro k _ D hC
  obtain ⟨l, ρ, z, -, hT⟩ := hC
  have pos : ∀ i, 0 < l.m i := fun i => by
    have := Fintype.card_congr (l.e i).toEquiv
    rw [Fintype.card_fin] at this
    rw [← this]; exact Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B l.β i)
  let A : Isob k := (Finset.univ.val : Multiset (Fin l.β.r)).map fun i => cf ((ρ i).twAbs (z i)) (pos i)
  refine ⟨A, ?_, fun v hv => ?_⟩
  · have : rank A = ∑ i, l.m i := by
      simp only [AutomorphicTensorProduct.rank, A, Multiset.map_map]; rfl
    exact this.trans ((Finset.sum_congr rfl fun i _ => by
      have := Fintype.card_congr (l.e i).toEquiv
      rw [Fintype.card_fin] at this; exact this.symm).trans (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card l.β))
  obtain ⟨T, hT⟩ := hT ⟨v, hv⟩
  have sp := BaseChangeAndInduction.LocalWhittakerBounds₃.rho_spec D.φ hv
  have emb : AutomorphicRepresentationsGL.Lc.Emb (l.I ρ z v) (rho D.φ v) := emb_nz sp.1 hT
  let π' : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (l.β.B i) v) := fun i => reidx (l.e i).toEquiv ((ρ i).loc v)
  have dat : LocalHarmonicAnalysis.LinkedSegments.Dat (x := ptV k v) l.β (fun i => (π' i).tw (z i)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalCoefficients.locF_holds k _ (ρ i) v).1.1) _,
      congrArg List.ofFn (funext fun i => cl_blk (ρ i) v (z i) _)⟩
  have e0 : AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0 = l.I ρ z v := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV k v) π' z
  have emb' : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0) (rho D.φ v) := by rw [e0]; exact emb
  have el : ClassEmbedsInProduct (x := ptV k v) (cl (x := ptV k v) (rho D.φ v)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨2, rho D.φ v, l.β, _, sp.1, rfl, dat, emb'⟩
  have hs := (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq el).supp
  have hI : isobaricSupport A v = (D.φ.D v).bind supp := by
    rw [← sp.2.2, hs, List.map_ofFn, List.sum_ofFn]
    simp only [isobaricSupport, A, Multiset.bind, Multiset.map_map]; rfl
  refine ⟨hI, fun u π hπ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
  have e1 : (D.φ.D v).bind supp = D.φ.D v := by
    have : ∀ a ∈ D.φ.D v, supp a = {a} := fun a ha => by
      obtain ⟨w, rfl⟩ := u a ha
      exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont w))
    rw [Multiset.bind_congr this, Multiset.bind_singleton, Multiset.map_id']
  obtain ⟨y, y0, hy⟩ := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (D.φ.gen v hv).1 (D.loc v hv).1 u sp.1 (le_of_eq (sp.2.2.trans e1))
  obtain ⟨U, iU, mU, eU⟩ := emb
  have s := UnitaryConverseTheorem.ind_unr (mU y) (fun h => y0 (iU (h.trans (map_zero U).symm))) (fun κ hκ => (eU κ y).symm.trans (congrArg U (hy κ hκ))) i
  exact AutomorphicTensorProduct.Sl.sph_abs (z i) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s)
end
end
end SolubleTowers.UnitaryConverseRankTwo
end
end
section
namespace SolubleTowers.Cv
theorem converseTheoremRankTwoUnitary_holds : CogdellPiatetskiShapiroRankTwoUnitary := UnitaryConverseRankTwo.converseRankTwoUnitary_of_local (UnitaryConverseRankTwo.rankTwoSeriesConvergence_of_localFamily UnitaryConverseRankTwo.rankTwoLocalFamily_holds) (UnitaryConverseRankTwo.lowB BaseChangeAndInduction.tate_thesis_unitary_hecke UnitaryConverseRankTwo.rankTwoLocalFamily_holds) UnitaryConverseRankTwo.rankTwoLocalFamily_holds UnitaryConverseRankTwo.classe
end SolubleTowers.Cv
end
