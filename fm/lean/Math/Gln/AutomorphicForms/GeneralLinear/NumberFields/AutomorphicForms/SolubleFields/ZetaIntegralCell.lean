import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Zeta
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GlobalZetaIntegrand (co_facts continuous_exp_mul_logNormDet H_int H_inv tensor_card norm_le_of_mem_multisetTensor)
open GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition (UnipotentCompactSetOff uni_mul_mem_XS_iff measurableSet_XS ind_congr)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {ι : Type} [Fintype ι]

theorem hb : St_base := s_converseTheoremPreliminaries_St_base
theorem hW : InverseTransposeLongWeylRules := converseParameterLists_wl_holds

def PureTensorCellFunction (A : UniformInfinitePlaces k ℂ ι) (w : ι → GL (Fin n) ℂ → ℂ) (sh : G k n → ℂ) (g : G k n) : ℂ := (∏ i, w i (gA A i g)) * sh g

theorem dual_productWhittaker (A : UniformInfinitePlaces k ℂ ι) (w : ι → GL (Fin n) ℂ → ℂ) (sh : G k n → ℂ) : du (PureTensorCellFunction A w sh) = PureTensorCellFunction A (fun i => ArchimedeanConverse.dl (w i)) (du sh) := by
  funext g
  unfold du PureTensorCellFunction ArchimedeanConverse.dl
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  show A.gI i (glInfiniteComponent _) = _ * transposeInverse₃ (A.gI i (glInfiniteComponent g))
  rw [GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts.infComponent_longWeyl_mul_transposeInv hW]
  exact GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts.map_longWeyl_mul_transposeInv hW _ _

theorem gA_up_eq_up_gI (A : UniformInfinitePlaces k ℂ ι) (i : ι) (g : G k m) : gA A i (up m.le_succ g) = up m.le_succ (A.gI i (glInfiniteComponent g)) := by
  show (A.gI i) (glInfiniteComponent (up m.le_succ g)) = _
  rw [archComponent_upperBlock_eq hb.mat]
  exact ((hb.mat (EE k) (m + 1)).map _ ((Pi.evalRingHom (fun _ : ι => ℂ) i).comp A.E.toRingHom)).2.1 m m.le_succ _

theorem measurable_archZetaIntegrand (w : GL (Fin (m + 1)) ℂ → ℂ) (W' : GL (Fin m) ℂ → ℂ) (s : ℂ) (hw : Continuous w) (hW' : Continuous W') :
    Measurable (archZetaIntegrand m.le_succ w W' s) := by
  unfold archZetaIntegrand
  exact ((hw.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up ℂ m.le_succ)).measurable.mul hW'.measurable).mul (GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.mp_meas _)

theorem rel (A : UniformInfinitePlaces k ℂ ι) {S : Finset (Pl k)} {cK : k} {a₁ : G k m → ℂ} (ha1 : IsWhittakerTypeWeight S cK a₁) (w : ι → GL (Fin (m + 1)) ℂ → ℂ) (sh : G k (m + 1) → ℂ)
    (B : G k m → ℂ) (s : ℂ) (u : Pl k) (hu : u ∉ S) (x : GL (Fin m) (u.adicCompletion k)) (g : G k m) (c0 : ℂ)
    (r : sh (up m.le_succ (finitePlaceEmbedding u x * g)) * B (finitePlaceEmbedding u x * g) = c0 * (sh (up m.le_succ g) * B g)) :
    rs (PureTensorCellFunction A w sh) a₁ (finitePlaceEmbedding u x * g) * B (finitePlaceEmbedding u x * g) * exp (s * lnd (finitePlaceEmbedding u x * g)) =
      c0 * exp (s * lnd (finitePlaceEmbedding u x : G k m)) * (rs (PureTensorCellFunction A w sh) a₁ g * B g * exp (s * lnd g)) := by
  have e1 : ∀ i, gA A i (up m.le_succ (finitePlaceEmbedding u x * g)) = gA A i (up m.le_succ g) := fun i => by
    rw [gA_up_eq_up_gI, gA_up_eq_up_gI, map_mul, ((hb.cmp k m).jF u _).1, one_mul]
  have e2 : a₁ (finitePlaceEmbedding u x * g) = a₁ g := ha1.dep _ _ fun v hv => by
    rw [map_mul, ((hb.cmp k m).jF u x).2.2 v (fun e => hu (e ▸ hv)), one_mul]
  unfold rs PureTensorCellFunction
  simp only [e1]
  rw [e2, (hb.om k m).lnd.2.1, ofReal_add, mul_add, Complex.exp_add]
  linear_combination ((∏ i, w i (gA A i (up m.le_succ g))) * a₁ g * exp (s * lnd (finitePlaceEmbedding u x : G k m)) * exp (s * lnd g)) * r

variable [AdeleTopologyProperties k]

theorem euler [IsTotallyComplex k] (A : UniformInfinitePlaces k ℂ ι) {c : ℤ} {S : Finset (Pl k)} {a b : Sys k} {sh : G k (m + 1) → ℂ} {a₁ v : G k m → ℂ} (w : ι → GL (Fin (m + 1)) ℂ → ℂ)
    (h0 : 0 < m) (hc : c = 1 ∨ c = -1) (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hsh : IsSphericalWhittakerOff c S a sh) (ha1 : IsWhittakerTypeWeight S (c : k) a₁)
    (hb1 : ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ = 1) (hvc : Continuous v) (hC : ∃ C, ∀ g, ‖v g‖ ≤ C) (hq : IsInvariantRationalUnipotentFromRow m v) (hsat : ∀ u ∉ S, Sat u v (b u))
    (hG : IsGaugeDominated (rs (PureTensorCellFunction A w sh) a₁)) (hN : IsUnipotentEquivariant₃ (c : k) (rs (PureTensorCellFunction A w sh) a₁)) : FarRight fun s =>
    zt ((-c : ℤ) : k) (rs (PureTensorCellFunction A w sh) a₁) v (s - 1 / 2) = PartialEulerProduct₂ S (pair a b) s *
      ∫ h, (UnipotentCompactSetOff S).indicator (fun h => rs (PureTensorCellFunction A w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) h ∂qm k m 0 := by
  obtain ⟨C0, hC0⟩ := hC
  obtain ⟨σE, mE, -⟩ := s_ArchimedeanConverse_eulerProductConvergesRightHalfPlane k S (fun u => ten (a u) (b u)) ((m + 1) * m) (2 + 0) (fun u hu =>
    ⟨by rw [tensor_card, (hsh.sat u hu).1.1, (hsat u hu).1],
      norm_le_of_mem_multisetTensor _ _ _ _ (lt_trans one_pos (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q u)) (fun z hz => ((hsh.sat u hu).2 z hz).2)
        fun z hz => by rw [hb1 u hu z hz, Real.rpow_zero]⟩)
  obtain ⟨σ0, hσ0⟩ := s_GammaMultiplicativity_St_L1w k m _ 0 hG
  refine ⟨max σE (σ0 + 1 / 2), fun s hs => ?_⟩
  have s2 : σE < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have s3 : σ0 + 1 / 2 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  beta_reduce
  rw [integral_indicator (measurableSet_XS (hb.cmp k m) S)]
  unfold zt
  by_cases hne : ∃ g, co ((-c : ℤ) : k) 0 v g ≠ 0
  · have cf := co_facts hb ((-c : ℤ) : k) v hvc C0 hC0 hq
    have ec : ((-c : ℤ) : k) = -(c : k) := Int.cast_neg c
    have hint : Integrable (fun h => rs (PureTensorCellFunction A w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) (qm k m 0) := by
      rw [ec]
      refine H_int hb s_GammaMultiplicativity_whittakerProductIntegrable (c : k) _ v (s - 1 / 2) hG.1 hN hvc C0 hC0 hq ?_
      have := hσ0 (s.re - 1 / 2) (by linarith)
      simpa using this
    refine s_ArchimedeanConverse_rankinSelbergEulerFactorisation k m S _ (fun u => eulerFactorPolynomial (ten (a u) (b u)) (qs u s)) _
      ((hG.1.mul cf.1).mul (continuous_exp_mul_logNormDet hb _)).measurable (H_inv hb (c : k) _ _ _ hN (ec ▸ cf.2)) hint (fun u hu => ?_) (mE s s2).hasProd
    obtain ⟨ϖ, c0, hϖ, r1, r2⟩ := s_ArchimedeanConverse_rankinSelbergUnramifiedComputation k m c S a sh v h0 hc hU hsh hvc hq hne u hu (b u) (hsat u hu)
      fun h => by simpa using hb1 u hu 0 h
    exact ⟨ϖ, fun l => c0 l * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) : G k m)), hϖ,
      fun g l hg => rel A ha1 w sh _ _ u hu _ g (c0 l) (r1 g l hg), fun L hL => r2 s L hL⟩
  · push Not at hne
    simp only [hne, mul_zero, zero_mul, integral_zero]

def Cell (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (ν : Measure (GL (Fin m) ℂ)) (X : Subgroup (G k m)) (x : G k m) (e : ℝ) : Prop :=
  ∀ (F : G k m → ℂ) (B : ℂ) (Ψ : ι → GL (Fin m) ℂ → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
    (∀ h, F h ≠ 0 → ∃ y g, ∃ κ ∈ X, Uni y ∧ h = y * jE g * x * κ) → (∀ g, ∀ κ ∈ X, F (jE g * x * κ) = B * ∏ w, Ψ w (A.gI w g)) →
    (∀ w, Measurable (Ψ w) ∧ INi μ ν (Ψ w)) → ∫ h, F h ∂qm k m 0 = e * B * ∏ w, UnipotentQuotientIntegral₄ μ ν (Ψ w)

theorem rest {A : UniformInfinitePlaces k ℂ ι} {μ ν} {X : Subgroup (G k m)} {x e} (hcell : Cell A μ ν X x e) {c : ℤ} {S : Finset (Pl k)} {a : Sys k} {sh : G k (m + 1) → ℂ} {a₁ V : G k m → ℂ}
    {w : ι → GL (Fin (m + 1)) ℂ → ℂ} {W' : ι → GL (Fin m) ℂ → ℂ} {B s : ℂ} (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hsh : IsSphericalWhittakerOff c S a sh)
    (hX : ∀ κ ∈ X, glInfiniteComponent (x * κ) = 1 ∧ lnd κ = 0 ∧ ∀ u ∉ S, gv u (x * κ) ∈ KO u m)
    (hsup : ∀ h, a₁ h ≠ 0 → h ∈ UnipotentCompactSetOff S → ∃ y g, ∃ κ ∈ X, Uni y ∧ h = y * jE g * x * κ)
    (hval : ∀ g, ∀ κ ∈ X, a₁ (jE g * x * κ) * V (jE g * x * κ) = B * ∏ i, W' i (A.gI i g))
    (hV : Continuous V ∧ IsUnipotentEquivariant₃ (-(c : k)) V) (hG : Continuous (rs (PureTensorCellFunction A w sh) a₁)) (hN : IsUnipotentEquivariant₃ (c : k) (rs (PureTensorCellFunction A w sh) a₁))
    (hw : ∀ i, Continuous (w i)) (hW' : ∀ i, Continuous (W' i)) (hI : ∀ i, INi μ ν (archZetaIntegrand m.le_succ (w i) (W' i) s)) :
    ∫ h, (UnipotentCompactSetOff S).indicator (fun h => rs (PureTensorCellFunction A w sh) a₁ h * V h * exp ((s - 1 / 2) * lnd h)) h ∂qm k m 0 =
      e * (B * exp ((s - 1 / 2) * lnd x)) * ∏ i, ze μ ν m.le_succ (w i) (W' i) s := by
  have C := hb.cmp k m
  refine hcell _ _ (fun i => archZetaIntegrand m.le_succ (w i) (W' i) s) ((((hG.mul hV.1).mul (continuous_exp_mul_logNormDet hb _)).measurable).indicator (measurableSet_XS C S))
    (fun y g hy => ind_congr _ _ _ _ (uni_mul_mem_XS_iff hb.mat S y g hy.1) (H_inv hb (c : k) _ _ _ hN hV.2 y g hy)) (fun h hh => ?_) (fun g κ hκ => ?_)
    fun i => ⟨measurable_archZetaIntegrand _ _ _ (hw i) (hW' i), hI i⟩
  · have hX' : h ∈ UnipotentCompactSetOff S := Set.mem_of_indicator_ne_zero hh
    rw [Set.indicator_of_mem hX'] at hh
    exact hsup h (fun h0 => hh (by simp [rs, h0])) hX'
  · obtain ⟨h1, h2, h3⟩ := hX κ hκ
    have ko : ∀ u ∉ S, gv u (jE g * x * κ) ∈ KO u m := fun u hu => by rw [mul_assoc, map_mul, (C.jE g).2, one_mul]; exact h3 u hu
    have e0 : jE g * x * κ ∈ UnipotentCompactSetOff S := fun u hu => ⟨1, fun a b _ => by simp [Matrix.one_apply], by rw [one_mul]; exact ko u hu⟩
    have e1 : ∀ i, gA A i (up m.le_succ (jE g * x * κ)) = up m.le_succ (A.gI i g) := fun i => by
      rw [gA_up_eq_up_gI, mul_assoc, map_mul, h1, mul_one, (C.jE g).1]
    have e2 : sh (up m.le_succ (jE g * x * κ)) = 1 := by
      have := (s_ArchimedeanConverse_St_shK k (m + 1) c S a sh hU hsh).1 (up m.le_succ (jE g * x * κ)) 1 fun u hu => by
        rw [localComponent_upperBlock hb.mat]; exact GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u _ (ko u hu)
      rwa [one_mul, hsh.one] at this
    have e3 : ∀ i, archZetaIntegrand m.le_succ (w i) (W' i) s (A.gI i g) =
        w i (up m.le_succ (A.gI i g)) * W' i (A.gI i g) * mp (A.gI i g).val.det (s - 1 / 2) := fun i => by
      unfold archZetaIntegrand
      congr 2
      push_cast; ring
    rw [Set.indicator_of_mem e0]
    unfold rs PureTensorCellFunction
    simp only [e1, e2, e3]
    rw [(hb.om k m).lnd.2.1, (hb.om k m).lnd.2.1, h2, add_zero, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.exp_mul_log_norm_det_arch_embedding C A g (s - 1 / 2), ofReal_add, mul_add, Complex.exp_add]
    linear_combination ((∏ i, w i (up m.le_succ (A.gI i g))) * exp ((s - 1 / 2) * lnd (jE g : G k m)) * exp ((s - 1 / 2) * lnd x)) * hval g κ hκ

end GeneralLinearForms.OneLevel.Zeta
