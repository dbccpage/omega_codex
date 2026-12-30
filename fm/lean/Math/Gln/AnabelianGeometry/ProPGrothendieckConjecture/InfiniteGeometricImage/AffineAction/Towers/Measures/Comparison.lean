import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.HermitianFunction

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O]

theorem g1_tw {V : ℕ → Subgroup O} [∀ i, (V i).FiniteIndex] (hV : Antitone V)
    (hF' : ∀ μ : ℕ → O → ℤ_[p], IsChainMeasure₂ V μ → (∀ y i x, μ i (y * x) = μ i x) → μ = 0) (s : MulAut O) {G G' : ℕ → O → ℤ_[p]}
    (hG : IsChainMeasure₂ V G) (hG' : IsChainMeasure₂ V G') {α β : ℤ_[p]} (hβ : β ≠ 0)
    (hi : ∀ y i x, α * G i (y⁻¹ * x) - β * G' i (s (y⁻¹ * x)) = α * G i x - β * G' i (s x)) (i : ℕ) (x : O) :
    α * G i x = β * G' i (s x) := by
  have hc : ∀ i x, (fun i x => α * G i x - β * G' i (s x)) i x = (fun i x => α * G i x - β * G' i (s x)) i 1 := by
    intro i x
    have := hi x i x
    rw [inv_mul_cancel] at this
    exact this.symm
  have hR : ∀ i, g1R (V i) (G i) := fun i x v hv => (hG i x).1 v hv
  have hR' : ∀ i, g1R (V i) (G' i) := fun i x v hv => (hG' i x).1 v hv
  have hs : ∀ i, g1R (V i) fun x => G' i (s x) := by
    intro i x v hv
    show G' i (s (x * v)) = G' i (s x)
    have e1 : α * G i (x * v) - β * G' i (s (x * v)) = α * G i 1 - β * G' i (s 1) := hc i (x * v)
    have e2 : α * G i x - β * G' i (s x) = α * G i 1 - β * G' i (s 1) := hc i x
    rw [hR i x v hv] at e1
    refine mul_left_cancel₀ hβ ?_
    linear_combination e2 - e1
  have hm : ∀ i, g1E (V i) ((fun i x => α * G i x - β * G' i (s x)) i) = α * g1E (V 0) (G 0) - β * g1E (V 0) (G' 0) := by
    intro i
    show g1E (V i) (fun x => α * G i x - β * G' i (s x)) = _
    rw [cosetSum_linear (V i) _ _ (G i) (fun x => G' i (s x)), cosetSum_comp_mulAut (V i) s (hR' i) (hs i), cosetSum_eq_of_isChainMeasure hV hG (Nat.zero_le i),
      cosetSum_eq_of_isChainMeasure hV hG' (Nat.zero_le i)]
  have h0 : α * G i x - β * G' i (s x) = 0 := g1Z hV hF' hc hm i x
  exact sub_eq_zero.1 h0

variable [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)
theorem g1_SA (m : Γ.M) : Γ.S ((Γ.D ^ k) m) = (Γ.q : ℤ_[p]) ^ k • (Γ.D ^ k) (Γ.S m) := by
  have := LinearMap.congr_fun Γ.sm.2.1 m
  rwa [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, Units.smul_def, Units.val_pow_eq_pow_val] at this
theorem g1_Sr (y : O) (m : Γ.M) : Γ.S (Γ.ρ y m) = Γ.ρ (s y) (Γ.S m) := LinearMap.congr_fun (Γ.sm.2.2.2 y).1 m
theorem g1_key (y : O) : (Γ.D ^ k) (Γ.S (Γ.c y)) + (Γ.D ^ k) Γ.η - Γ.ρ (s y) ((Γ.D ^ k) Γ.η) - (Γ.q : ℤ_[p]) • (Γ.D ^ k) (Γ.c (s y)) = 0 := by
  have := (Γ.sm.2.2.2 y).2
  simpa only [map_sub, map_add, map_smul, Units.smul_def, D_pow_rho_comm] using this

variable (hF : ∀ (μ : ℕ → O → ℤ_[p]) y, IsChainMeasure₂ V μ → y ∉ ⨅ i, V i → (∀ i x, μ i (y * x) = μ i x) ∨ (∀ i x, μ i (x * y) = μ i x) → μ = 0)
  {y₀ : O} (hy : y₀ ∉ ⨅ i, V i) {h : Γ.M} (hL : Γ.IsPowerCoboundary h)
include hF hy hL
theorem g1_Sh : Γ.S h = (Γ.q : ℤ_[p]) ^ (k + 1) • h + (Γ.q : ℤ_[p]) ^ k • (Γ.D ^ k) Γ.η := by
  have key := g1_key Γ (s⁻¹ y₀)
  rw [MulAut.apply_inv_self] at key
  rw [← sub_eq_zero]
  refine g1_fix Γ hF hy ?_
  have e1 : Γ.ρ y₀ (Γ.S h) = Γ.S h + (Γ.q : ℤ_[p]) ^ k • (Γ.D ^ k) (Γ.S (Γ.c (s⁻¹ y₀))) := by
    have := g1_Sr Γ (s⁻¹ y₀) h
    rw [MulAut.apply_inv_self] at this
    rw [← this, rho_eq_add_D_pow_cocycle Γ hL, map_add, g1_SA]
  have e2 := rho_eq_add_D_pow_cocycle Γ hL y₀
  simp only [map_sub, map_add, map_smul]
  rw [e1, e2]
  linear_combination (norm := module) ((Γ.q : ℤ_[p]) ^ k) • key
theorem g1_Sha {a a' : Γ.M} (ha : Γ.PowerKillsAffineDifference a a') : Γ.S (h + (Γ.D ^ k) a) = Γ.q ^ (k + 1) • (h + (Γ.D ^ k) a') := by
  simp only [FloorPairingModule.PowerKillsAffineDifference, map_sub, map_add, map_smul, Units.smul_def] at ha
  rw [map_add, g1_Sh Γ hF hy hL, g1_SA, Units.smul_def, Units.val_pow_eq_pow_val]
  linear_combination (norm := module) ((Γ.q : ℤ_[p]) ^ k) • ha
omit hF hy hL in
theorem g1_ker {b b' : Γ.M} (hb : Γ.PowerKillsAffineDifference b b') (y : O) :
    (Γ.D ^ k) (Γ.S (Γ.st y b - b) - (Γ.q : ℤ_[p]) • (Γ.st (s y) b' - b')) = 0 := by
  simp only [FloorPairingModule.PowerKillsAffineDifference, map_sub, map_add, map_smul, Units.smul_def] at hb
  have hb' := congrArg (Γ.ρ (s y)) hb
  have key := g1_key Γ y
  simp only [map_sub, map_add, map_smul, map_zero] at hb'
  simp only [FloorPairingModule.st, map_sub, map_add, map_smul, g1_Sr, D_pow_rho_comm]
  linear_combination (norm := module) hb' - hb + key
variable {lam : ℕ → O → ℤ_[p]} (hl : ∀ y i x, Γ.I i (Γ.ρ x h) (Γ.c y) = lam i (y⁻¹ * x) - lam i x)
include hl
theorem hermitianFunction_comparison_invariant {a a' b b' : Γ.M} (ha : Γ.PowerKillsAffineDifference a a') (hb : Γ.PowerKillsAffineDifference b b') (y : O) (i : ℕ) (x : O) :
    (Γ.μ : ℤ_[p]) * g1g Γ h lam a b i (y⁻¹ * x) - (Γ.q : ℤ_[p]) ^ (k + 2) * g1g Γ h lam a' b' i (s (y⁻¹ * x))
      = (Γ.μ : ℤ_[p]) * g1g Γ h lam a b i x - (Γ.q : ℤ_[p]) ^ (k + 2) * g1g Γ h lam a' b' i (s x) := by
  have d1 := hermitianFunction_sub Γ (h := h) (lam := lam) a (Γ.st y b) b i x
  have d2 := hermitianFunction_sub Γ (h := h) (lam := lam) a' (Γ.st (s y) b') b' i (s x)
  rw [hermitianFunction_affine_action Γ hL hl] at d1 d2
  have e0 : s (y⁻¹ * x) = (s y)⁻¹ * s x := by rw [map_mul, map_inv]
  have e1 : (Γ.μ : ℤ_[p]) * Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.st y b - b)
      = (Γ.q : ℤ_[p]) ^ (k + 1) * Γ.I i (Γ.ρ (s x) (h + (Γ.D ^ k) a')) (Γ.S (Γ.st y b - b)) := by
    rw [← (Γ.iv.1 i 1 _ _).2.2.2, g1_Sr, g1_Sha Γ hF hy hL ha, Units.smul_def, Units.val_pow_eq_pow_val, map_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  have e2 := twisted_vector_orthogonal_ker Γ hF hy hL i (s x) a' (g1_ker Γ hb y)
  rw [map_sub, map_smul, smul_eq_mul] at e2
  rw [e0]
  linear_combination (Γ.μ : ℤ_[p]) * d1 - (Γ.q : ℤ_[p]) ^ (k + 2) * d2 + e1 + (Γ.q : ℤ_[p]) ^ (k + 1) * e2
end

theorem g1_of (hFM : FixedMeasuresVanish) : G1 := by
  intro p _ O _ _ _ V s hCh k r Γ h t hL h1
  have hF := hFM p O V s hCh
  obtain ⟨-, -, hSA, hNO, -⟩ := hCh
  have : ∀ i, (V i).Normal := fun i => (hNO i).1
  have : ∀ i, (V i).FiniteIndex := fun i => by
    have := Subgroup.quotient_finite_of_isOpen (V i) (hNO i).2
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨y₀, hy⟩ : ∃ y₀, y₀ ∉ ⨅ i, V i := by
    obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (hSA Nat.zero_lt_one)
    exact ⟨y, fun h => hy ((iInf_le V 1) h)⟩
  have hV : Antitone V := hSA.antitone
  have hF' : ∀ μ : ℕ → O → ℤ_[p], IsChainMeasure₂ V μ → (∀ y i x, μ i (y * x) = μ i x) → μ = 0 :=
    fun μ hμ hi => hF μ y₀ hμ hy (Or.inl (hi y₀))
  obtain ⟨lam, hM, hl⟩ := g1_lam Γ hF hy hL h1
  refine ⟨g1g Γ h lam, D_apply_eq_zero₂ Γ hF hy hL, fun i w hw => form_eq_zero_of_D_pow_eq_zero Γ hF hy hL i hw, fun a b => ⟨isChainMeasure_hermitianFunction Γ hM a b, fun i x =>
    ⟨hermitianFunction_symm Γ (g1_sym Γ hL hl hV hF' hM) a b i x, fun y => hermitianFunction_affine_action Γ hL hl a b y i x, fun b' => hermitianFunction_sub Γ a b b' i x⟩,
    fun a' ha => ⟨g1_Sha Γ hF hy hL ha, fun b' hb i x => ?_⟩⟩⟩
  rw [Units.smul_def, Units.smul_def, Units.val_pow_eq_pow_val, smul_eq_mul, smul_eq_mul]
  exact g1_tw hV hF' s (isChainMeasure_hermitianFunction Γ hM a b) (isChainMeasure_hermitianFunction Γ hM a' b') (pow_ne_zero _ Γ.q.ne_zero)
    (fun y i x => hermitianFunction_comparison_invariant Γ hF hy hL hl ha hb y i x) i x
end ProPGrothendieck.SO.A.B
