import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.UltraproductIsomorphisms
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.PadicOrbits.MaximalOrbit
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.TransvectionProducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {g : ℕ}

def rhoH (Δ : PolarisedTorusThetaData K g) (N : ℕ) : (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin (g + g)) (Fin (g + g)) (ZMod N) where
  toFun := Δ.rho N
  map_one' := by simp [PolarisedTorusThetaData.rho]
  map_mul' a b := by
    simp only [PolarisedTorusThetaData.rho, _root_.mul_inv_rev, map_mul, smul_mul_smul_comm, mul_comm (Δ.X.χ N b⁻¹)]

theorem _root_.HeightLimitLattices.orbits_and_places : OrbitProperty := by
  classical
  intro K g Δ l hl J _ j v ρ γ h
  obtain ⟨t, t1, t2⟩ := exists_tensorPower_matrix (n := g + g) j
  obtain ⟨ρ', γ', c, h1, h2⟩ := orbit_max hl (fun a => (t _).comp (rhoH Δ (l ^ a))) (fun a b d δ => by
    have hb := pow_ne_zero b hl.ne_zero
    change (t _ (Δ.rho _ δ)).map _ = t _ (Δ.rho _ δ)
    rw [t2]
    congr 1
    ext x y
    simp only [PolarisedTorusThetaData.rho, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ← Δ.X.rep_castHom_compatible d hb,
      Dat.castHom_chi Δ.X d hb]) v (fun a δ => Δ.conj j _ v δ) (fun a δ => (t1 _ _ _).symm) γ h
  refine ⟨ρ', γ', c, h1, fun a => ⟨(h2 a).1, fun b => ?_⟩⟩
  obtain ⟨H, a1, a2, a3, a4⟩ := (h2 a).2 b
  refine ⟨H, a1, a2, fun δ e => a3 δ ?_, a4⟩
  change t _ (Δ.rho _ δ) = 1
  rw [e, map_one]

theorem card_B (L : Type) [Field L] [NumberField L] : card (B L) = Module.finrank ℚ L :=
  (Module.finrank_eq_card_basis (integralBasis L)).symm

theorem places [NumberField K] (hI : Complex.I ∈ K) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (κ : K →+* L)
    (h : ∀ x, ι (κ x) = x) (ext : ∀ σ : L →+* ℂ, (∀ x, σ (κ x) = x) → ∃ γ : ℂ ≃ₐ[K] ℂ, ∀ x, γ (ι x) = σ x)
    (H : Subgroup (ℂ ≃ₐ[K] ℂ)) (hH : H.index ≠ 0) (γ₀ : ℂ ≃ₐ[K] ℂ) :
    ∃ (P : Type) (_ : Fintype P) (σ : P → L →+* ℂ) (γ : P → (ℂ ≃ₐ[K] ℂ)), Places σ ∧ (∀ p x, σ p x = γ p (ι x)) ∧
      (∀ p, γ p * γ₀ ∈ H) ∧ card P ≤ card (B L) ∧ card (B L) ≤ Module.finrank ℚ K * H.index * card P := by
  classical
  let P := {σ : L →+* ℂ // ∃ δ : ℂ ≃ₐ[K] ℂ, δ * γ₀ ∈ H ∧ ∀ x, σ x = δ (ι x)}
  choose γ g1 g2 using fun p : P => p.2
  have hi : ∀ p : P, p.1 (κ ⟨_, hI⟩) = Complex.I := fun p => by
    rw [g2, h]; exact (γ p).commutes ⟨_, hI⟩
  have hc : ∀ p q : P, ComplexEmbedding.conjugate p.1 ≠ q.1 := fun p q e => by
    have := RingHom.congr_fun e (κ ⟨_, hI⟩)
    rw [ComplexEmbedding.conjugate_coe_eq, hi, hi] at this
    have := congrArg Complex.im this
    norm_num at this
  refine ⟨P, inferInstance, Subtype.val, γ, ⟨fun p e => hc p p (ComplexEmbedding.isReal_iff.1 e), fun p q e => ?_⟩,
    g2, g1, ?_, ?_⟩
  · rcases InfinitePlace.mk_eq_iff.1 e with e | e
    · exact Subtype.ext e
    · exact absurd e (hc p q)
  · rw [card_B, ← Embeddings.card L ℂ]
    exact card_subtype_le _
  · letI := κ.toAlgebra
    haveI : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
    haveI : Module.Finite K L := .of_restrictScalars_finite ℚ K L
    haveI : Finite ((ℂ ≃ₐ[K] ℂ) ⧸ H) := Nat.finite_of_card_ne_zero hH
    rw [card_B, ← Module.finrank_mul_finrank ℚ K L, mul_assoc, ← AlgHom.card K L ℂ]
    refine Nat.mul_le_mul_left _ ?_
    choose c hc using fun σ : L →ₐ[K] ℂ => ext σ.toRingHom fun x => σ.commutes x
    let t : (L →ₐ[K] ℂ) → (ℂ ≃ₐ[K] ℂ) ⧸ H := fun σ => QuotientGroup.mk (c σ * γ₀)
    let f : (L →ₐ[K] ℂ) → ((ℂ ≃ₐ[K] ℂ) ⧸ H) × P := fun σ => (t σ,
      ⟨((t σ).out⁻¹ * c σ).toAlgHom.toRingHom.comp ι, (t σ).out⁻¹ * c σ, by
        rw [mul_assoc]; exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _), fun _ => rfl⟩)
    have inj : Function.Injective f := fun σ σ' e => AlgHom.ext fun x => by
      have e1 : t σ = t σ' := congrArg Prod.fst e
      have e2 : (t σ).out⁻¹ (c σ (ι x)) = (t σ').out⁻¹ (c σ' (ι x)) := congrArg (fun z => z.2.1 x) e
      rw [e1, hc, hc] at e2
      exact AlgEquiv.injective _ e2
    have := Nat.card_le_card_of_injective f inj
    rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := P)] at this

theorem sight (R : Reg) (P : ℕ → Type) [∀ j, Fintype (P j)] (σ : ∀ j, P j → R.L j →+* ℂ) (pl : ∀ j, Places (σ j))
    (κ et r : ℕ → ℝ) (h1 : ∀ j, card (P j) ≤ card (B (R.L j))) (h2 : ∀ j, (card (B (R.L j)) : ℝ) ≤ κ j * card (P j))
    (h3 : ∀ j, R.H₀ j ≤ et j) (h4 : ∀ j, 1 ≤ r j) (h5 : Tendsto (fun j => κ j * et j / r j) R.U (𝓝 0)) :
    ∃ V : R.tower.Sight, V.s.r = r ∧ V.s.et = et ∧ (∀ j p, ∃ q, V.σ j p = σ j q) ∧
      V.s.NormalizedTendsto (fun j => et j * card ((R.G j × R.σ j) × B (R.L j))) 0 := by
  obtain ⟨C, hC⟩ := R.small
  have b0 : ∀ j, (1 : ℝ) ≤ card (B (R.L j)) := fun j => by
    rw [card_B]; exact_mod_cast Module.finrank_pos
  have g0 : ∀ j, (1 : ℝ) ≤ card (R.G j × R.σ j) := fun j => by exact_mod_cast card_pos
  have p0 : ∀ j, (1 : ℝ) ≤ card (P j) := fun j => by
    rcases Nat.eq_zero_or_pos (card (P j)) with e | e
    · have := h2 j; rw [e] at this; have := b0 j; simp only [Nat.cast_zero, mul_zero] at *; linarith
    · exact_mod_cast e
  have h1' : ∀ j, (card (P j) : ℝ) ≤ card (B (R.L j)) := fun j => by exact_mod_cast h1 j
  have k1 : ∀ j, 1 ≤ κ j := fun j => by nlinarith [h1' j, h2 j, p0 j]
  have e1 : ∀ j, 1 ≤ et j := fun j => (R.H₀_ge j).trans (h3 j)
  have cw : ∀ j, (card ((R.G j × R.σ j) × (P j × Bool)) : ℝ) = card (R.G j × R.σ j) * (card (P j) * 2) := fun j => by
    rw [card_prod _ (_ × Bool), card_prod (P j), card_bool]; push_cast; rfl
  have cn : ∀ j, (card ((R.G j × R.σ j) × B (R.L j)) : ℝ) = card (R.G j × R.σ j) * card (B (R.L j)) := fun j => by
    rw [card_prod _ (B _)]; push_cast; rfl
  have hC' : ∀ᶠ j in (R.U : Filter ℕ), Real.log (2 * card ((R.G j × R.σ j) × B (R.L j)) + 2) ≤ |C| * et j :=
    hC.mono fun j a => a.2.trans (mul_le_mul (le_abs_self C) (h3 j) (zero_le_one.trans (R.H₀_ge j)) (abs_nonneg C))
  have key : ∀ (f : ℕ → ℝ) (c : ℝ), 0 ≤ c → (∀ j, 0 ≤ f j) → (∀ᶠ j in (R.U : Filter ℕ), f j ≤ c * et j) →
      Tendsto (fun j => f j * card ((R.G j × R.σ j) × B (R.L j)) / (r j * card ((R.G j × R.σ j) × (P j × Bool))))
        R.U (𝓝 0) := fun f c c0 f0 hf => by
    refine squeeze_zero' (.of_forall fun j => by have := f0 j; have := h4 j; positivity) (hf.mono fun j a => ?_)
      (by simpa using h5.const_mul c)
    have := g0 j; have := p0 j; have := h4 j; have := e1 j; have := k1 j
    rw [cw, cn, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ c * et j * (card (R.G j × R.σ j) * (κ j * card (P j))) * r j := by have := h2 j; gcongr
      _ = c * (κ j * et j) * (r j * (card (R.G j × R.σ j) * (card (P j) * 1))) := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨{ s := ⟨R.U, R.le, r, et, fun j => card ((R.G j × R.σ j) × (P j × Bool)), h4, e1, fun j => ?_, ?_⟩
            U_eq := rfl, P := P, σ := σ, places := pl, w_eq := fun _ => rfl, adm := ?_ }, rfl, rfl,
    fun j p => ⟨p, rfl⟩, key et 1 zero_le_one (fun j => zero_le_one.trans (e1 j)) (.of_forall fun j => by rw [one_mul])⟩
  · rw [cw]; nlinarith [g0 j, p0 j]
  · refine squeeze_zero' (.of_forall fun j => ?_) (hC'.mono fun j a => ?_) (by simpa using h5.const_mul (2 + |C|))
    · have := log_nonneg' (card ((R.G j × R.σ j) × (P j × Bool))); have := e1 j; have := h4 j; positivity
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans (h4 j))
      have l : Real.log (2 * card ((R.G j × R.σ j) × (P j × Bool)) + 2) ≤
          Real.log 2 + Real.log (2 * card ((R.G j × R.σ j) × B (R.L j)) + 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        rw [cw, cn]; nlinarith [g0 j, h1' j]
      have := Real.log_two_lt_d9
      have m : et j ≤ κ j * et j := le_mul_of_one_le_left (zero_le_one.trans (e1 j)) (k1 j)
      have := mul_le_mul_of_nonneg_left m (show 0 ≤ 2 + |C| by positivity)
      nlinarith [e1 j]
  · refine (key (fun j => et j + Real.log (2 * card ((R.G j × R.σ j) × B (R.L j)) + 2)) (1 + |C|) (by positivity)
      (fun j => add_nonneg (zero_le_one.trans (e1 j)) (log_nonneg' _)) (hC'.mono fun j a => by linarith)).congr fun j => ?_
    simp only [er, mu]
    ring

end HeightLimitLattices.Sc
