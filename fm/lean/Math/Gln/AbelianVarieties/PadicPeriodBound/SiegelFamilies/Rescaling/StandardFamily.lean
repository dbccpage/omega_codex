import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
open Raw
variable {K₀ K₁ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {X : Sc K₁ n} {t : ℂ} {Z : Lin n g} {c : Fin g → ℕ}

theorem psi_rescale (ht : t ≠ 0) (i : Φ.ι) (x τ z) : (rescaleFamily Φ X t).Ψ i x τ z = Φ.Ψ i x τ (t • z) := by
  show exp (-(((t • Φ.η τ) *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • (t⁻¹ • Φ.P τ) *ᵥ x + z))) * Φ.θ i τ (t • ((t⁻¹ • Φ.P τ) *ᵥ x + z)) = _
  rw [smul_mulVec, smul_mulVec, smul_dotProduct, ← dotProduct_smul, smul_add, smul_add, smul_comm t, smul_inv_smul₀ ht]
  rfl

def dg (g : ℕ) (t : ℂ) : Fin (g + g) → ℂ := Fin.addCases (fun _ => t⁻¹) fun _ => t

theorem period_rescale (τ i j) : (rescaleFamily Φ X t).per τ i j = dg g t i * Φ.per τ i j := by
  have h1 : ∀ (A B : Matrix (Fin g) (Fin (g + g)) ℂ) i,
    Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) A B (Fin.castAdd g i) = A i := fun _ _ _ => Fin.addCases_left _
  have h2 : ∀ (A B : Matrix (Fin g) (Fin (g + g)) ℂ) i,
    Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) A B (Fin.natAdd g i) = B i := fun _ _ _ => Fin.addCases_right _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [Raw.per, rescaleFamily, h1, h2, dg, Matrix.smul_apply, of_apply, Fin.addCases_left, Fin.addCases_right, smul_eq_mul] <;> ring

theorem diagonal_scale_symplectic (ht : t ≠ 0) : diagonal (dg g t) * StandardAlternatingMatrix₂ ℂ g * diagonal (dg g t) = StandardAlternatingMatrix₂ ℂ g := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [StandardAlternatingMatrix₂, dg, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Fin.addCases_left, Fin.addCases_right, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply] <;> field_simp <;> simp

theorem hom_eq_eval_rescale (h : Adm Φ X) (hb : Φ.b ≠ 0) (hS : Std Φ Z c) (φ : RegK (rescaleFamily Φ X t) K₁ →+* ℂ)
    (hφ : ∀ (f : RegK (rescaleFamily Φ X t) K₁) (a : ℂ), a ∈ K₁ → f.1 = (fun _ => a) → φ f = a) : ∃ τ : Φ.T, ∀ f, φ f = f.1 τ := by
  haveI := h.fin
  let S : Subring (BaseFunction Φ) := RegK (rescaleFamily Φ X t) K₁
  obtain ⟨ψ, hψ⟩ := sat_ext S φ
  have h1 : S ≤ Sat S := fun f k => ⟨1, one_ne_zero, by simpa using k⟩
  have hc : ∀ a ∈ K₁, ∃ k : cst Φ a ∈ Sat S, ψ ⟨_, k⟩ = a := by
    intro a ha
    obtain ⟨m, h0, k⟩ := nat_clear ha
    have k' : cst Φ (m * a) ∈ S := pol_le (cst_pol (Φ := rescaleFamily Φ X t) k)
    have e : cst Φ (m * a) = m * cst Φ a := by rw [map_mul, map_natCast]
    refine ⟨⟨m, h0, e ▸ k'⟩, mul_left_cancel₀ (a := (m : ℂ)) (by exact_mod_cast h0) ?_⟩
    rw [← hψ _ m ⟨_, k'⟩ e]
    exact hφ _ _ (mem_localizedIntegers_one_iff.1 k).1 rfl
  have hle : RegK Φ K₀ ≤ Sat S := regular_le_of_regular_rescale_le (t := t) h _ (fun a ha => (hc a ha).1) h1
  obtain ⟨τ, hτ⟩ := hS.full (ψ.comp (Subring.inclusion hle)) fun f a ha e => by
    obtain ⟨k, e'⟩ := hc a (h.le ha)
    exact (congrArg ψ (Subtype.ext e)).trans e'
  let A := (ψ.eqLocus ((Pi.evalRingHom _ τ).comp (Sat S).subtype)).map (Sat S).subtype
  have : S ≤ A := regular_rescale_le h hb A (fun a ha => ⟨⟨_, (hc a ha).1⟩, (hc a ha).2, rfl⟩) fun f k => ⟨⟨_, hle k⟩, hτ ⟨f, k⟩, rfl⟩
  refine ⟨τ, fun f => ?_⟩
  obtain ⟨x, hx, e⟩ := this f.2
  have e1 := hψ x 1 f (by rw [← e]; simp)
  rw [Nat.cast_one, one_mul] at e1
  exact e1.trans (Eq.trans hx (congrFun e τ))

open MvPolynomial in
def Loc {T σ : Type} (K : IntermediateField ℚ ℂ) (N : T → σ → ℂ) (τ₀ : T) : Subring (T → ℂ) where
  carrier := {f | ∃ (e : ℕ) (F H : MvPolynomial σ K), F.IsHomogeneous e ∧ H.IsHomogeneous e ∧
    aeval (N τ₀) H ≠ 0 ∧ ∀ τ, f τ * aeval (N τ) H = aeval (N τ) F}
  mul_mem' := by
    rintro a b ⟨e, F, H, h1, h2, h3, h4⟩ ⟨e', F', H', k1, k2, k3, k4⟩
    refine ⟨e + e', F * F', H * H', h1.mul k1, h2.mul k2, by rw [map_mul]; exact mul_ne_zero h3 k3, fun τ => ?_⟩
    rw [map_mul, map_mul, ← h4, ← k4, Pi.mul_apply]; ring
  one_mem' := ⟨0, 1, 1, isHomogeneous_one _ _, isHomogeneous_one _ _, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨e, F, H, h1, h2, h3, h4⟩ ⟨e', F', H', k1, k2, k3, k4⟩
    refine ⟨e + e', F * H' + H * F', H * H', (h1.mul k2).add (h2.mul k1), h2.mul k2,
      by rw [map_mul]; exact mul_ne_zero h3 k3, fun τ => ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h4, ← k4, Pi.add_apply]; ring
  zero_mem' := ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨e, F, H, h1, h2, h3, h4⟩
    exact ⟨e, -F, H, h1.neg, h2, h3, fun τ => by rw [map_neg, ← h4, Pi.neg_apply, neg_mul]⟩

theorem aeval_incl {σ : Type} (h : K₀ ≤ K₁) (x : σ → ℂ) (F : MvPolynomial σ K₀) :
    MvPolynomial.aeval x (MvPolynomial.map (IntermediateField.inclusion h).toRingHom F) = MvPolynomial.aeval x F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl

theorem loc_cst {T σ : Type} {N : T → σ → ℂ} {τ₀ : T} {a : ℂ} (ha : a ∈ K₁) : (fun _ => a) ∈ Loc K₁ N τ₀ :=
  ⟨0, MvPolynomial.C ⟨a, ha⟩, 1, MvPolynomial.isHomogeneous_C _ _, MvPolynomial.isHomogeneous_one _ _, by simp,
    fun τ => by rw [map_one, mul_one, MvPolynomial.aeval_C]; rfl⟩

theorem loc_le (h : K₀ ≤ K₁) {T σ : Type} {N : T → σ → ℂ} {τ₀ : T} : Loc K₀ N τ₀ ≤ Loc K₁ N τ₀ := by
  rintro f ⟨e, F, H, h1, h2, h3, h4⟩
  exact ⟨e, _, _, h1.map (IntermediateField.inclusion h).toRingHom, h2.map (IntermediateField.inclusion h).toRingHom,
    by rwa [aeval_incl], fun τ => by rw [aeval_incl, aeval_incl]; exact h4 τ⟩

theorem regular_rescale_le_localisation (h : Adm Φ X) (hb : Φ.b ≠ 0) (hS : Std Φ Z c) (τ₀ : Φ.T) :
    RegK (rescaleFamily Φ X t) K₁ ≤ Loc K₁ (fun τ : Φ.T => nul (Z τ)) τ₀ := by
  refine regular_rescale_le h hb _ (fun _ ha => loc_cst ha) fun f k => loc_le h.le ?_
  obtain ⟨e, F, H, k⟩ := hS.gen ⟨f, k⟩ τ₀
  exact ⟨e, F, H, k⟩

theorem theta_rescale (ht : t ≠ 0) (hS : Std Φ Z c) : ∃ β : Φ.ι ≃ CharacteristicVector₂ (g + g), ∀ τ ∈ Φ.T, ∃ ν ≠ (0 : ℂ), ∀ (i : Φ.ι) x,
    (rescaleFamily Φ X t).Ψ i (rc x) τ 0 = ν * X0 (Z τ) (β i) x := by
  simpa only [psi_rescale ht, smul_zero] using hS.th

theorem standard_rescale (h : Adm Φ X) (ht : t ≠ 0) (hb : Φ.b ≠ 0) (hS : Std Φ Z c) : Std (rescaleFamily Φ X t) Z c := by
  refine ⟨h.fin, hS.E_eq, hS.rng, fun τ k => ?_, ?_, hom_eq_eval_rescale h hb hS, hS.sat, fun f τ₀ => ?_⟩
  · obtain ⟨h1, A, e⟩ := hS.sieg τ k
    exact ⟨h1, t⁻¹ • A, by rw [Matrix.smul_mul, ← e]; rfl⟩
  · obtain ⟨β, k⟩ := theta_rescale (X := X) ht hS
    refine ⟨β, fun τ hτ => ?_⟩
    obtain ⟨ν, h0, e⟩ := k τ hτ
    refine ⟨ν, h0, fun i x => (e i x).trans ?_⟩
    generalize X0 (Z τ) = W
    rfl
  · obtain ⟨e, F, H, k1, k2, k3, k4⟩ := regular_rescale_le_localisation (t := t) h hb hS τ₀ f.2
    beta_reduce at k3 k4
    exact ⟨e, F, H, k1, k2, k3, k4⟩

theorem base_rescale (h : Adm Φ X) (ht : t ≠ 0) (hl : 2 * l ∣ X.b) (hB : Bas Φ l) : Bas (rescaleFamily Φ X t) l where
  b_dvd := ⟨hB.b_dvd.1, h.b_ne, hl, h.le hB.b_dvd.2.2.2⟩
  dom := by
    refine ⟨hB.dom.1, hB.dom.2.1, fun τ hτ => ?_⟩
    obtain ⟨k1, k2⟩ := hB.dom.2.2 τ hτ
    obtain ⟨c, -, k0, e⟩ := h.d_eq
    refine ⟨(e τ).trans_ne (mul_ne_zero k0 k1), ?_⟩
    have : (2 * Real.pi * I : ℂ) • (rescaleFamily Φ X t).per τ = diagonal (dg g t) * (2 * Real.pi * I : ℂ) • Φ.per τ := by
      rw [Matrix.mul_smul]; congr 1; ext i j; rw [period_rescale, diagonal_mul]
    unfold AH.Leg at k2 ⊢
    rw [this, transpose_mul, diagonal_transpose, ← k2]
    conv_rhs => rw [← diagonal_scale_symplectic (g := g) ht]
    simp only [Matrix.mul_assoc]
  chart := by
    refine ⟨fun z hz => ((hB.chart.1 z hz).fun_sub analyticAt_const).fun_const_smul, fun z hz => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hB.chart.2 z hz
    have a1 : AnalyticAt ℂ (fun ξ : Fin n → ℂ => X.s • ξ) 0 := analyticAt_id.fun_const_smul
    refine ⟨k1.comp_of_eq a1 (smul_zero _), (congrArg (Φ.sec z) (smul_zero _)).trans k2, ?_⟩
    have a2 : Filter.Tendsto (fun ξ : Fin n → ℂ => X.s • ξ) (nhds 0) (nhds 0) := by simpa using a1.continuousAt.tendsto
    filter_upwards [a2.eventually k3] with ξ e
    show X.s⁻¹ • (Φ.y (Φ.sec z (X.s • ξ)) - X.y₀) = X.s⁻¹ • (Φ.y z - X.y₀) + ξ
    rw [e, add_sub_right_comm, smul_add, inv_smul_smul₀ h.ne.1]
  an := by
    refine ⟨analyticOnNhd_const.mul hB.an.1, fun i j => ?_, fun i w hw => ?_⟩
    · simp only [period_rescale]
      exact analyticOnNhd_const.mul (hB.an.2.1 i j)
    · exact (hB.an.2.2 i (w.1, t • w.2) ⟨hw.1, trivial⟩).comp_of_eq
        (f := fun w : (Fin n → ℂ) × (Fin g → ℂ) => (w.1, t • w.2)) (analyticAt_fst.prod analyticAt_snd.fun_const_smul) rfl
  etale := h.etale

end MumfordTateTateForms.LG.LevelRing.L
