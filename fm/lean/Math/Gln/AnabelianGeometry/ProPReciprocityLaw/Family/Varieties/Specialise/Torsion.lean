import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise.Formulas
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.TowerPoint

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
open Matrix Filter Topology MumfordTateTateForms MumfordTateTateForms.LG LevelRing.Q

variable {K₀ : IntermediateField ℚ ℂ} {n g l e : ℕ} {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g}
  {c : Fin g → ℕ} {w s : Fin n → ℂ} {o : Φ.ι} {a a' : Mat ℂ g} {D D' : Mx g ℂ} {φ φ' : Mx g ℤ}
  {N N' : Fin (g + g) → MvPolynomial Φ.ι ℂ}

theorem AreFormulas.torsion {H} (h : AreFormulas Φ w o e a D H N) (hφ : Φ.P w * cm φ = a * Φ.P w)
    (k m j) : MvPolynomial.eval (Φ.Y k m · w) (H o) * Φ.Y k (φ *ᵥ m) j w =
      MvPolynomial.eval (Φ.Y k m · w) (H j) * Φ.Y k (φ *ᵥ m) o w := by
  change MvPolynomial.eval (LevelRing.P.kk Φ w _) _ * LevelRing.P.kk Φ w _ j =
    MvPolynomial.eval (LevelRing.P.kk Φ w _) _ * LevelRing.P.kk Φ w _ o
  rw [← LevelRing.P.complexify_mulVec_rationalPoint]
  generalize rq k (8 • m) = x
  rw [LevelRing.P.eval_twistedTheta_of_isHomogeneous (h.homogeneous o), LevelRing.P.eval_twistedTheta_of_isHomogeneous (h.homogeneous j), LevelRing.P.normalisedTheta_eq_factor_mul_theta, LevelRing.P.normalisedTheta_eq_factor_mul_theta,
    mulVec_mulVec, hφ, ← mulVec_mulVec]
  linear_combination LevelRing.P.ex Φ w x ^ e * LevelRing.P.ex Φ w (cm φ *ᵥ x) * h.point j (Φ.P w *ᵥ x)

variable [hl : Fact l.Prime]

theorem AreFormulas.eventually_ne {H} (h : AreFormulas Φ s o e a D H N) (hF : Φ.Fam l) (hs : s ∈ Φ.T)
    (m) : ∀ᶠ b in atTop, MvPolynomial.eval (Φ.Y (l ^ b) m · s) (H o) ≠ 0 := by
  have lim : Tendsto (fun b : ℕ => rq (l ^ b) (8 • m)) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i =>
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_pow_atTop_atTop_of_one_lt hl.out.one_lt)
  refine ((((H o).continuous_eval.comp (LevelRing.P.continuous_twistedTheta hF hs)).tendsto 0).comp lim).eventually_ne ?_
  rw [Function.comp_apply, funext LevelRing.P.twistedTheta_zero]
  exact h.form_ne

variable {R : Subring ℂ} {ψ : R →+* ℂ} {t : Fn n → ℂ} {γ : Mx g ℤ_[l]}
  (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hs : s ∈ Φ.T) (hψ : ∀ G ∈ Φ.Reg, ∃ h : G w ∈ R, ψ ⟨_, h⟩ = G s)
  (ht : ∀ b m i, ∃ h : Φ.Y (l ^ b) m i w ∈ R, ψ ⟨_, h⟩ = t (Φ.Y (l ^ b) m i)) (hγ : Φ.Sends t (· s) γ)
include hF hw hs hψ ht hγ

theorem dvd_of_sends_zero {m} (hm : LevelRing.C.IsMulVecModPow 1 γ m 0) : ∀ i, (l : ℤ) ∣ m i := by
  by_contra h
  obtain ⟨r, hr, one⟩ := hF.apart m h
  obtain ⟨κ, hκ⟩ := hγ 1 m 0 hm
  have ht := ht 1
  simp only [torsionThetaValue_zero] at hκ
  rw [pow_one] at ht hκ
  choose mem val using ht
  have hθ : ∀ i, ∃ h : Φ.θ i w 0 ∈ R, ψ ⟨_, h⟩ = Φ.θ i s 0 := fun i => by
    obtain ⟨G, _, hG⟩ := hF.zero
    rw [(hG w hw).1, (hG s hs).1]
    exact hψ _ (G i).2
  choose mem' val' using hθ
  have hR : ∀ f ∈ Algebra.adjoin Φ.Reg {f | ∃ m i, f = Φ.Y l m i}, f w ∈ R := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨m, i, rfl⟩ := hf; exact mem m i
    | algebraMap G => exact (hψ _ G.2).1
    | add _ _ _ _ p q => exact add_mem p q
    | mul _ _ _ _ p q => exact mul_mem p q
  have : ∑ k, (⟨_, hR _ (hr k)⟩ : R) *
      (⟨_, mem m k.1⟩ * ⟨_, mem' k.2⟩ - ⟨_, mem m k.2⟩ * ⟨_, mem' k.1⟩) = 1 :=
    Subtype.ext (by simpa using one w hw)
  refine one_ne_zero (α := ℂ) ?_
  rw [← map_one ψ, ← this, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [map_mul, map_sub, val, val', hκ]
  ring

theorem isUnit_det_of_sends : IsUnit γ.det := by
  by_contra h
  have h₀ : (PadicInt.toZMod.mapMatrix γ).det = 0 := by
    rwa [← RingHom.map_det, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  obtain ⟨v, hv, h₁⟩ := exists_mulVec_eq_zero_iff.2 h₀
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective.comp_left v
  refine hv (funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (dvd_of_sends_zero hF hw hs hψ ht hγ (m := m) (funext fun i => ?_) i))
  have : (γ *ᵥ fun j => (m j : ℤ_[l])) i ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simpa [mulVec, dotProduct] using congrFun h₁ i
  simpa [mulVec, dotProduct] using (RingHom.mem_ker.1 this).symm

theorem AreFormulas.tate (hS : LevelRing.Std Φ Z c) (h₀ : ∀ b m, ∃ i, t (Φ.Y (l ^ b) m i) ≠ 0)
    {H : Φ.ι → MvPolynomial Φ.ι R} (h : AreFormulas Φ w o e a D (fun j => (H j).map R.subtype) N)
    (h' : AreFormulas Φ s o e a' D' (fun j => (H j).map ψ) N') (hφ : Φ.P w * cm φ = a * Φ.P w)
    (hφ' : Φ.P s * cm φ' = a' * Φ.P s) :
    φ'.map (Int.cast : ℤ → ℤ_[l]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[l]) := by
  have unit := isUnit_det_of_sends hF hw hs hψ ht hγ
  have lift : ∀ b m m', LevelRing.C.IsMulVecModPow b γ m m' → ∃ (y : Φ.ι → R) (κ : ℂ), κ ≠ 0 ∧
      R.subtype ∘ y = (Φ.Y (l ^ b) m · w) ∧ ψ ∘ y = κ • (Φ.Y (l ^ b) m' · s) := fun b m m' hm => by
    obtain ⟨κ, hκ⟩ := hγ b m m' hm
    obtain ⟨i, hi⟩ := h₀ b m
    exact ⟨fun i => ⟨_, (ht b m i).1⟩, κ, left_ne_zero_of_mul (hκ i ▸ hi), rfl,
      funext fun i => (ht b m i).2.trans (hκ i)⟩
  have near : ∀ b m m' m'', LevelRing.C.IsMulVecModPow b γ m m' → LevelRing.C.IsMulVecModPow b γ (φ *ᵥ m) m'' →
      MvPolynomial.eval (Φ.Y (l ^ b) m' · s) ((H o).map ψ) ≠ 0 →
      ∀ i, (m'' i : ZMod (l ^ b)) = (φ' *ᵥ m') i := fun b m m' m'' hm hm' ne => by
    obtain ⟨y, κ, hκ, y₁, y₂⟩ := lift b _ _ hm
    obtain ⟨x, μ, hμ, x₁, x₂⟩ := lift b _ _ hm'
    have sep := (LevelRing.C.pt_ev (RingHom.id ℂ) hs).sep (⟨hF, le_rfl, hS.fin⟩ : LG.Std Φ K₀ l) b
    have rel := h'.torsion hφ' (l ^ b) m'
    obtain ⟨i, hi⟩ := (sep (φ' *ᵥ m')).1
    have ho : Φ.Y (l ^ b) (φ' *ᵥ m') o s ≠ 0 := right_ne_zero_of_mul (rel i ▸ mul_ne_zero ne hi)
    refine (sep m'').2 _ (Φ.Y (l ^ b) m'' o s / Φ.Y (l ^ b) (φ' *ᵥ m') o s) fun j => ?_
    have : MvPolynomial.eval y (H o) * x j = MvPolynomial.eval y (H j) * x o := by
      refine R.subtype_injective ?_
      rw [map_mul, map_mul, MvPolynomial.map_eval, MvPolynomial.map_eval, y₁,
        show R.subtype (x j) = _ from congrFun x₁ j, show R.subtype (x o) = _ from congrFun x₁ o]
      exact h.torsion hφ _ m j
    replace this := congrArg ψ this
    rw [map_mul, map_mul, MvPolynomial.map_eval, MvPolynomial.map_eval, y₂,
      show ψ (x j) = μ * _ from congrFun x₂ j, show ψ (x o) = μ * _ from congrFun x₂ o,
      LevelRing.D.eval_smul (h'.homogeneous o), LevelRing.D.eval_smul (h'.homogeneous j)] at this
    rw [RingHom.id_apply, RingHom.id_apply, div_mul_eq_mul_div, eq_div_iff ho]
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero e hκ) hμ) ne) ?_
    linear_combination Φ.Y (l ^ b) (φ' *ᵥ m') o s * this - κ ^ e * μ * Φ.Y (l ^ b) m'' o s * rel j
  suffices γ * φ.map (Int.cast : ℤ → ℤ_[l]) * γ⁻¹ = φ'.map (Int.cast : ℤ → ℤ_[l]) by
    rw [← this, nonsing_inv_mul_cancel_right _ _ unit]
  refine Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨b, ne, hb⟩ := ((h'.eventually_ne hF hs (Pi.single j 1)).and (eventually_ge_atTop k)).exists
  rw [← PadicInt.cast_toZModPow k b hb, ← PadicInt.cast_toZModPow k b hb]
  congr 1
  obtain ⟨m, hm⟩ := LevelRing.C.exists_isMulVecModPow b γ⁻¹ (Pi.single j 1)
  obtain ⟨m'', hm'⟩ := LevelRing.C.exists_isMulVecModPow b γ (φ *ᵥ m)
  have key := near b m _ m'' (by
    rw [LevelRing.C.IsMulVecModPow, hm, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv _ unit]; simp) hm' ne i
  have cast : (fun i => ((φ *ᵥ m) i : ZMod (l ^ b))) =
      (φ.map (Int.cast : ℤ → ℤ_[l])).map (PadicInt.toZModPow b) *ᵥ fun i => (m i : ZMod (l ^ b)) :=
    funext fun i => by simp [mulVec, dotProduct]
  rw [LevelRing.C.IsMulVecModPow, cast, hm, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hm'
  generalize γ * φ.map (Int.cast : ℤ → ℤ_[l]) * γ⁻¹ = ρ at hm'
  simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun hm' i).symm.trans key

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
