import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShearStep
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section SingleKindFamily
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

lemma cfg_ind (d : Dg m r n) (a : Fin m) (κ : Fin m → Kind B) (t : Fin m → ℝ) :
    (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y b : ℝ) : ℂ))) =
      shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (c.y : ℂ) := by
  funext b
  by_cases hb : b ∈ d.piece a <;> simp [shiftPointsOn, ArtinGalois.MeanValueIntermediateSteps.ind, hb, pt]

lemma cfg_zero (d : Dg m r n) (a : Fin m) (κ : Fin m → Kind B) (t : Fin m → ℝ) :
    (fun b => (κ b, (pt W i M (κ b) (t b)).2 + (((0 : Fin m → ℝ) b : ℝ) : ℂ))) =
      shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) ((0 : ℝ) : ℂ) := by
  funext b
  by_cases hb : b ∈ d.piece a <;> simp [shiftPointsOn, hb, pt]

lemma rng_pi (κ : Fin m → Kind B) :
    Set.univ.pi (fun b => rng W c i (κ b)) = Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))) := by
  congr 1; funext b; exact rng_eq' W c i (κ b)

lemma width_le (κ : Kind B) (hκ : IsAdmissibleKind W c i M κ) (hH : 0 ≤ W.H c i) :
    |hiK W c i κ - loK W c i κ| ≤ 26 * W.H c i := by
  rcases κ with π | ⟨π, π', z⟩
  · simp only [hiK, loK]; rw [abs_le]; constructor <;> linarith
  · have hz : |z.im| ≤ 7 * W.H c i := hκ.1.2.2.2.2.2
    rw [abs_le] at hz ⊢
    simp only [hiK, loK]
    constructor
    · have := min_le_left (3 * W.H c i) (z.im + 3 * W.H c i)
      have := le_min (show -(4 * W.H c i) - 3 * W.H c i ≤ 3 * W.H c i by linarith)
        (show -(4 * W.H c i) - 3 * W.H c i ≤ z.im + 3 * W.H c i by linarith)
      have := max_le (show -3 * W.H c i ≤ 10 * W.H c i by linarith) (show z.im - 3 * W.H c i ≤ 10 * W.H c i by linarith)
      linarith
    · have := le_max_left (-3 * W.H c i) (z.im - 3 * W.H c i)
      have := min_le_left (3 * W.H c i) (z.im + 3 * W.H c i)
      linarith

lemma prod_width_le (κ : Fin m → Kind B) (hκ : ∀ b, IsAdmissibleKind W c i M (κ b)) (hH : 0 ≤ W.H c i) :
    ∏ b, (1 + 2 * |hiK W c i (κ b) - loK W c i (κ b)|) ^ 2 ≤ (1 + 52 * W.H c i) ^ (2 * m) := by
  calc ∏ b, (1 + 2 * |hiK W c i (κ b) - loK W c i (κ b)|) ^ 2 ≤ ∏ _b : Fin m, (1 + 52 * W.H c i) ^ 2 :=
        Finset.prod_le_prod₀ (fun b _ => by positivity) (fun b _ => by
          have := width_le W c i M (κ b) (hκ b) hH
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
end SingleKindFamily
section kb
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

lemma onC_pt_of_mem_box (κ : Fin m → Kind B) (hκ : ∀ b, IsAdmissibleKind W c i M (κ b)) (t : Fin m → ℝ)
    (ht : t ∈ Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b)))) (b : Fin m) :
    OnC W c i M (pt W i M (κ b) (t b)) :=
  ⟨hκ b, t b, by rw [rng_eq']; exact ht b (mem_univ b), rfl⟩

set_option maxHeartbeats 800000 in
lemma kappa_bound (hSh : ArtinGalois.FactorConvergenceClaims.Shear) (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hReg : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hax : W.Ax c)
    (e₁ : ℝ) (nB : ℕ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (κ : Fin m → Kind B) (hκ : ∀ b, IsAdmissibleKind W c i M (κ b))
    (α : Fin m → ℂ) (hα : ∀ b, (d.g b = none → α b = 0) ∧ ∀ l, d.g b = some l → (α b).re = 3 * c.y)
    (K63 Ka Ksm Kg Kb M₀ Kw E : ℝ) (auxConst_nonneg : 0 ≤ K63) (hKa : 0 ≤ Ka) (smallConst_nonneg : 0 ≤ Ksm) (hKg : 0 ≤ Kg)
    (hKb : 0 ≤ Kb) (hKw : 0 ≤ Kw) (hE : 0 ≤ E) (hH : 0 ≤ W.H c i)
    (hY : 0 < W.T i ^ e₁) (hι : 0 < W.ι i) (hιy : 4 * W.ι i ≤ c.y) (hy1 : 6 * c.y ≤ 1) (hX : 1 ≤ W.X i)
    (hYX : W.T i ^ e₁ ≤ W.X i ^ c.A) (hXA : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A)
    (hlegs : Legs W c i nB e₁ a₀ (List.ofFn med) lg)
    (ha₀ : (Function.support a₀).Finite) (hlg : ∀ l, (Function.support (lg l)).Finite)
    (hmed : ∀ k, (Function.support (med k)).Finite)
    (hIn : ∀ ξ, OnC W c i M ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ξ)
    (hImB : ∀ ξ, OnC W c i M ξ → ∀ a ∈ kindPointMembers ξ, |a.2.im| ≤ 3 * W.H c i)
    (hKFiniteCoefficientDecay : ∀ κ κ₁ : Kind B, DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
      {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re})
    (hAbsB : ∀ (γ : ℂ) ξ ξ₁ x x₁, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
      ‖pfG W γ ξ ξ₁‖ ≤ Ka)
    (hSameD : ∀ ξ, OnC W c i M ξ → DifferentiableOn ℂ (fun w => wt W c i (ξ.1, ξ.2 + w)) (OpenShiftStrip W c i) ∧
      ∀ ξ₁, OnC W c i M ξ₁ → DifferentiableOn ℂ (fun w => pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)) (OpenShiftStrip W c i))
    (hSameB : ∀ ξ, OnC W c i M ξ → ∀ ξ₁, OnC W c i M ξ₁ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
      |w.im| ≤ 13 * W.H c i → ‖pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)‖ ≤ Ksm)
    (hSameW : ∀ ξ, OnC W c i M ξ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
      (∀ a ∈ kindPointMembers (ξ.1, ξ.2 + w), |a.2.im| ≤ 3 * W.H c i) →
      ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * W.X i ^ (-(kindRank ξ.1 : ℝ) * w.re) ∧
      ((∃ a ∈ kindPointMembers (ξ.1, ξ.2 + w), 5 / 2 * W.H c i ≤ |a.2.im|) → ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * E))
    (h63 : ∀ (γ : ℂ) ξ, |γ.re| ≤ 1 → Bdd W c i ξ →
      (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) γ ξ ξ₁‖ ≤ K63) ∧
      ∀ a, Source W c i nB e₁ a → ‖srcReg W (W.T i ^ e₁) a γ ξ‖ ≤ K63)
    (hLegB : ∀ a', Tame W c i nB a' → (∀ p, W.X i ^ c.A < nm p → a' p = 0) → ∀ (β : ℂ) ξ x,
      ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → (x ≤ β.re + 2 * W.ι i → ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg ∧ ‖src W a' β ξ‖ ≤ Kg) ∧
      ∀ y ≥ (0 : ℝ), x ≤ β.re + 2 * W.ι i + y → (∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → a' p = 0) →
        ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg * W.X i ^ (y / 2))
    (hBall : ∀ ξ' : Fin m → KindPoint B, (∀ k, ∃ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (ξ' k) ∧ x ≤ (α k).re + c.ϑ / 2) →
      ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ' k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hBallB : ∀ a' : B.P → ℂ, (∀ p, ‖a' p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a'‖ ≤ Kb)
    (hΓ : ∀ α cf o, W.Γs i α cf o = 1)
    (hΓ1 : ∀ ξ' : Fin m → KindPoint B, ‖∫ o, ∏ b, W.Γs i (α b) (kindPointMembers (ξ' b)) o ∂W.μΩ i‖ ≤ 1)
    (hMeas : ∀ x : ℝ, 0 ≤ x → x ≤ c.y → AEStronglyMeasurable (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d
        (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) α)
        (volume.restrict (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b)))))) :
    ‖(∫ t in Set.univ.pi (fun b => rng W c i (κ b)),
        diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + (((0 : Fin m → ℝ) b : ℝ) : ℂ))) α) -
      ∫ t in Set.univ.pi (fun b => rng W c i (κ b)),
        diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y b : ℝ) : ℂ))) α‖ ≤
      2 * c.y * ((((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n) *
        (Kw ^ m * E) * Kb) * (1 + 52 * W.H c i) ^ (2 * m) := by
  set A := Finset.univ.filter (· ∈ d.piece a) with hAdef
  set bx := Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))) with hbx
  set P0 := ((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n with hP0
  have hP0n : 0 ≤ P0 := by positivity
  have hy : 0 < c.y := by linarith
  have hwt : ∀ t ∈ bx, ∀ x : ℝ, 0 ≤ x → x ≤ c.y → ∀ b,
      ‖wt W c i (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (x : ℂ) b)‖ ≤ Kw ∧
      ((∃ q ∈ kindPointMembers (pt W i M (κ b) (t b)), 5 / 2 * W.H c i ≤ |q.2.im|) →
        ‖wt W c i (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (x : ℂ) b)‖ ≤ Kw * E) :=
    fun t ht x h0 h1 b => norm_weight_shv_le W c i M A _ x h0 h1 Kw E hX hKw (onC_pt_of_mem_box W c i M κ hκ t ht) hImB hSameW b
  have htb : ∀ t ∈ bx, ∀ x : ℝ, 0 ≤ x → x ≤ c.y →
      ‖diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (x : ℂ)) α‖ ≤
        P0 * (∏ b, ‖wt W c i (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (x : ℂ) b)‖) * Kb :=
    fun t ht x h0 h1 => norm_tint_shifted_le W c i M e₁ nB a₀ med lg d hv a hinactive _ α x h0 h1 K63 Ka Ksm Kg Kb M₀
      auxConst_nonneg hKa smallConst_nonneg hKg hH hι hιy hy1 hYX hXA hlegs (onC_pt_of_mem_box W c i M κ hκ t ht) hIn hα h63 hAbsB hSameB hLegB
      hBall hBallB hΓ1
  have key := kappa_step W c i M hSh e₁ a₀ med lg d a κ α hy hι (P0 * Kw ^ m * Kb) (P0 * (Kw ^ m * E) * Kb)
    (by positivity)
    (fun t ht => differentiableOn_tint_shift W c i M e₁ a₀ med lg d hv a _ α M₀ hax hT hReg hY hι hιy ha₀ hlg hmed
      (onC_pt_of_mem_box W c i M κ hκ t ht) hIn hα hKFiniteCoefficientDecay hSameD hBall hΓ)
    hMeas
    (fun t ht x h0 h1 => by
      have h1' := (wt_prod_le W c i A _ x Kw E hKw hE (hwt t ht x h0 h1)).1
      calc _ ≤ _ := htb t ht x h0 h1
        _ ≤ P0 * Kw ^ m * Kb := by gcongr)
    (fun t ht he x h0 h1 => by
      obtain ⟨b, hbA, hbe⟩ := he
      have h1' := (wt_prod_le W c i A _ x Kw E hKw hE (hwt t ht x h0 h1)).2
        ⟨b, edge_mem W c i M (κ b) (t b) hH hbe⟩
      calc _ ≤ _ := htb t ht x h0 h1
        _ ≤ P0 * (Kw ^ m * E) * Kb := by gcongr)
  have e0 : (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d
      (fun b => (κ b, (pt W i M (κ b) (t b)).2 + (((0 : Fin m → ℝ) b : ℝ) : ℂ))) α) =
      fun t => diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) ((0 : ℝ) : ℂ)) α :=
    funext fun t => by rw [cfg_zero]
  have e1 : (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d
      (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y b : ℝ) : ℂ))) α) =
      fun t => diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (c.y : ℂ)) α :=
    funext fun t => by rw [cfg_ind]
  rw [rng_pi, e0, e1]
  refine key.trans ?_
  have hw := prod_width_le W c i M κ hκ hH
  have : 0 ≤ 2 * c.y * (P0 * (Kw ^ m * E) * Kb) := by positivity
  calc _ = 2 * c.y * (P0 * (Kw ^ m * E) * Kb) * ∏ b, (1 + 2 * |hiK W c i (κ b) - loK W c i (κ b)|) ^ 2 := by ring
    _ ≤ _ := by gcongr
end kb
end ArtinGaloisProofs.IdlePieceShift
