import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IntegralMatrix
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {τ τ' : Fin n → ℂ} {φ : Mx g ℤ} {V : Type}

lemma dd1 {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ (deriv f) := differentiableOn_univ.1 (h.differentiableOn.deriv isOpen_univ)
lemma d_mul {f h : ℂ → ℂ} (a : Differentiable ℂ f) (b : Differentiable ℂ h) : deriv (f * h) = deriv f * h + f * deriv h :=
  funext fun t => deriv_mul (a t) (b t)
lemma d_add {f h : ℂ → ℂ} (a : Differentiable ℂ f) (b : Differentiable ℂ h) : deriv (f + h) = deriv f + deriv h :=
  funext fun t => deriv_add (a t) (b t)
lemma d2_mul {f h : ℂ → ℂ} (a : Differentiable ℂ f) (b : Differentiable ℂ h) :
    deriv (deriv (f * h)) = deriv (deriv f) * h + deriv f * deriv h + (deriv f * deriv h + f * deriv (deriv h)) := by
  rw [d_mul a b, d_add ((dd1 a).mul b) (a.mul (dd1 b)), d_mul (dd1 a) b, d_mul a (dd1 b)]
def SecondOrderJetCondition (Γ : Subring (V → ℂ)) (F : V → ℂ → ℂ) : Prop := (∀ v, Differentiable ℂ (F v)) ∧ (fun v => F v 0) ∈ Γ ∧ (fun v => deriv (F v) 0) ∈ Γ ∧
  (fun v => deriv (deriv (F v)) 0) ∈ Γ
variable {Γ : Subring (V → ℂ)} {F G : V → ℂ → ℂ}
lemma SecondOrderJetCondition.const {y : V → ℂ} (h : y ∈ Γ) : SecondOrderJetCondition Γ fun v _ => y v :=
  ⟨fun _ => differentiable_const _, h, by simp only [deriv_const']; exact zero_mem Γ, by simp only [deriv_const']; exact zero_mem Γ⟩
lemma SecondOrderJetCondition.add (a : SecondOrderJetCondition Γ F) (b : SecondOrderJetCondition Γ G) : SecondOrderJetCondition Γ (F + G) := ⟨fun v => (a.1 v).add (b.1 v), add_mem a.2.1 b.2.1, by
  simp only [Pi.add_apply F, d_add (a.1 _) (b.1 _)]; exact add_mem a.2.2.1 b.2.2.1, by
  simp only [Pi.add_apply F, d_add (a.1 _) (b.1 _), d_add (dd1 (a.1 _)) (dd1 (b.1 _))]; exact add_mem a.2.2.2 b.2.2.2⟩
lemma SecondOrderJetCondition.mul (a : SecondOrderJetCondition Γ F) (b : SecondOrderJetCondition Γ G) : SecondOrderJetCondition Γ (F * G) := ⟨fun v => (a.1 v).mul (b.1 v), mul_mem a.2.1 b.2.1, by
  simp only [Pi.mul_apply F, d_mul (a.1 _) (b.1 _)]; exact add_mem (mul_mem a.2.2.1 b.2.1) (mul_mem a.2.1 b.2.2.1), by
  rw [show (fun v => deriv (deriv ((F * G) v)) 0) = _ from funext fun v => congrFun (d2_mul (a.1 v) (b.1 v)) 0]
  exact add_mem (add_mem (mul_mem a.2.2.2 b.2.1) (mul_mem a.2.2.1 b.2.2.1)) (add_mem (mul_mem a.2.2.1 b.2.2.1) (mul_mem a.2.1 b.2.2.2))⟩
lemma SecondOrderJetCondition.pow (a : SecondOrderJetCondition Γ F) (k : ℕ) : SecondOrderJetCondition Γ (F ^ k) := by
  induction k with
  | zero => exact SecondOrderJetCondition.const (one_mem Γ)
  | succ k ih => rw [pow_succ]; exact ih.mul a
def subringEvalHom (Γ : Subring (V → ℂ)) (v : V) : Γ →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) v).comp Γ.subtype
lemma SecondOrderJetCondition.form {ι : Type} {Y : ι → V → ℂ → ℂ} (h : ∀ i, SecondOrderJetCondition Γ (Y i)) (H : MP ι Γ) : SecondOrderJetCondition Γ fun v t => eval (fun i => Y i v t) (map (subringEvalHom Γ v) H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp only [map_C, eval_C]; exact SecondOrderJetCondition.const a.2
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, map_X, eval_X]; exact a.mul (h i)

lemma hasDerivAt_restrict_line {f : (Fin g → ℂ) → ℂ} (h : AnalyticEverywhere f) (z : Fin g → ℂ) (t : ℂ) : HasDerivAt (fun t : ℂ => f (t • z)) (∑ k, z k * pd k f (t • z)) t := by
  have := (h.has (t • z)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
  have e : ∀ L : (Fin g → ℂ) →L[ℂ] ℂ, L z = ∑ k, z k * L (Pi.single k 1) := fun L => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [one_smul, e] at this
  exact this
def ka (f : (Fin g → ℂ) → ℂ) (ξ : Fin (g + g) → ℂ) : ℂ → ℂ := (fun t => exp (-(sn ξ ⬝ᵥ fs ξ) / 2 * t ^ 2)) * fun t => f (t • fs ξ)
lemma second_order_jet_along_line {f : (Fin g → ℂ) → ℂ} (h : AnalyticEverywhere f) (ξ : Fin (g + g) → ℂ) : Differentiable ℂ (ka f ξ) ∧ ka f ξ 0 = f 0 ∧
    deriv (ka f ξ) 0 = ∑ k, fs ξ k * pd k f 0 ∧ deriv (deriv (ka f ξ)) 0 = -(sn ξ ⬝ᵥ fs ξ) * f 0 + ∑ k, fs ξ k * ∑ j, fs ξ j * pd j (pd k f) 0 := by
  have a1 : ∀ q t : ℂ, HasDerivAt (fun t => exp (q / 2 * t ^ 2)) (exp (q / 2 * t ^ 2) * (q * t)) t := fun q t => by
    convert ((hasDerivAt_pow 2 t).const_mul (q / 2)).cexp using 1
    simp; ring
  have a : ∀ q : ℂ, Differentiable ℂ fun t => exp (q / 2 * t ^ 2) := fun q t => (a1 q t).differentiableAt
  have a2 : ∀ q : ℂ, deriv (fun t => exp (q / 2 * t ^ 2)) = fun t => exp (q / 2 * t ^ 2) * (q * t) := fun q => funext fun t => (a1 q t).deriv
  have a3 : ∀ q : ℂ, deriv (fun t => exp (q / 2 * t ^ 2) * (q * t)) 0 = q := fun q => by
    refine ((a1 q 0).mul ((hasDerivAt_id (0 : ℂ)).const_mul q)).deriv.trans ?_
    simp
  have b : Differentiable ℂ fun t : ℂ => f (t • fs ξ) := fun t => (hasDerivAt_restrict_line h _ t).differentiableAt
  have b2 : deriv (fun t : ℂ => f (t • fs ξ)) = fun t => ∑ k, fs ξ k * pd k f (t • fs ξ) := funext fun t => (hasDerivAt_restrict_line h _ t).deriv
  have b3 := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_restrict_line (h.pd k) (fs ξ) 0).const_mul (fs ξ k)).deriv
  refine ⟨(a _).mul b, by simp [ka], ?_, ?_⟩
  · rw [ka, d_mul (a _) b, a2, b2]; simp
  · rw [ka, d2_mul (a _) b, a2, b2]
    simp only [Pi.add_apply, Pi.mul_apply, a3, b3]
    simp
lemma SecondOrderJetCondition.ka {f : V → (Fin g → ℂ) → ℂ} (h : ∀ v, AnalyticEverywhere (f v)) (h0 : (fun v => f v 0) ∈ Γ) (h1 : ∀ k, (fun v => pd k (f v) 0) ∈ Γ)
    (h2 : ∀ j k, (fun v => pd j (pd k (f v)) 0) ∈ Γ) {ξ : V → Fin (g + g) → ℂ} (hξ : ∀ i, (fun v => ξ v i) ∈ Γ) : SecondOrderJetCondition Γ fun v => P.ka (f v) (ξ v) := by
  have sm : ∀ y : Fin g → V → ℂ, (∀ k, y k ∈ Γ) → (fun v => ∑ k, y k v) ∈ Γ := fun y hy => by
    rw [← Finset.sum_fn]; exact sum_mem fun k _ => hy k
  refine ⟨fun v => (second_order_jet_along_line (h v) _).1, ?_, ?_, ?_⟩
  · simp only [(second_order_jet_along_line (h _) _).2.1]; exact h0
  · simp only [(second_order_jet_along_line (h _) _).2.2.1]; exact sm _ fun k => mul_mem (hξ _) (h1 k)
  · simp only [(second_order_jet_along_line (h _) _).2.2.2]
    exact add_mem (mul_mem (neg_mem (sm _ fun k => mul_mem (hξ _) (hξ _))) h0) (sm _ fun k => mul_mem (hξ _) (sm _ fun j => mul_mem (hξ _) (h2 j k)))

lemma twistedTheta_smul_eq_along_line (x : Fin (g + g) → ℂ) (t : ℂ) (i) : kk Φ τ (t • x) i = ka (Φ.θ i τ) (((2 * Real.pi * I : ℂ) • Φ.per τ) *ᵥ x) t := by
  rw [ka, show fs (((2 * Real.pi * I : ℂ) • Φ.per τ) *ᵥ x) = Φ.P τ *ᵥ x from congrArg (· *ᵥ x) (LevelRing.Z.top_per Φ τ),
    show sn (((2 * Real.pi * I : ℂ) • Φ.per τ) *ᵥ x) = Φ.η τ *ᵥ x from congrArg (· *ᵥ x) (LevelRing.Z.bot_per Φ τ), normalisedTheta_eq_factor_mul_theta, ex]
  simp only [Pi.mul_apply, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2; ring
lemma sim_unit {M : Mx g ℂ} {μ : ℂ} (h0 : μ ≠ 0) (h : Mᵀ * StandardAlternatingMatrix₂ ℂ g * M = μ • StandardAlternatingMatrix₂ ℂ g) : IsUnit M.det :=
  isUnit_det_of_left_inverse (B := -μ⁻¹ • (StandardAlternatingMatrix₂ ℂ g * (Mᵀ * StandardAlternatingMatrix₂ ℂ g))) (by
    rw [Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, symplecticForm_mul_self_eq_neg_one, smul_smul, neg_mul, inv_mul_cancel₀ h0]; simp)
lemma per_sim (h : Pre Φ) (k : τ ∈ Φ.T) : (Φ.per τ)ᵀ * StandardAlternatingMatrix₂ ℂ g * Φ.per τ = (2 * Real.pi * I : ℂ)⁻¹ • StandardAlternatingMatrix₂ ℂ g := by
  have := (h.dom.2.2 τ k).2
  rw [AH.Leg, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul] at this
  rw [← smul_right_injective _ two_pi_I_ne_zero this, inv_smul_smul₀ two_pi_I_ne_zero, smul_right_injective _ two_pi_I_ne_zero this]
lemma per_unit (h : Pre Φ) (k : τ ∈ Φ.T) : IsUnit (Φ.per τ).det := sim_unit (inv_ne_zero two_pi_I_ne_zero) (per_sim h k)
lemma isogenyMatrix_symplectic_similitude (h : Pre Φ) (k : τ ∈ Φ.T) (k' : τ' ∈ Φ.T) {μ : ℕ} (hμ : φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g) :
    (IsogenyPeriodMatrix Φ τ τ' φ)ᵀ * StandardAlternatingMatrix₂ ℂ g * IsogenyPeriodMatrix Φ τ τ' φ = μ • StandardAlternatingMatrix₂ ℂ g := by
  have e : (cm φ)ᵀ * StandardAlternatingMatrix₂ ℂ g * cm φ = μ • StandardAlternatingMatrix₂ ℂ g := by
    have := congrArg cm hμ
    rw [map_mul, map_mul, map_nsmul, show cm (StandardAlternatingMatrix₂ ℤ g) = StandardAlternatingMatrix₂ ℂ g from symplecticForm_map_intCast] at this
    exact this
  have u := mul_nonsing_inv _ (per_unit h k)
  calc _ = (Φ.per τ)⁻¹ᵀ * ((cm φ)ᵀ * ((Φ.per τ')ᵀ * StandardAlternatingMatrix₂ ℂ g * Φ.per τ') * cm φ) * (Φ.per τ)⁻¹ := by
        simp only [IsogenyPeriodMatrix, transpose_mul, Matrix.mul_assoc]; rfl
    _ = μ • ((Φ.per τ * (Φ.per τ)⁻¹)ᵀ * StandardAlternatingMatrix₂ ℂ g * (Φ.per τ * (Φ.per τ)⁻¹)) := by
        rw [per_sim h k', Matrix.mul_smul, Matrix.smul_mul, e, smul_comm, ← per_sim h k]
        simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [u, transpose_one, one_mul, mul_one]
lemma line (h : Pre Φ) (k : τ ∈ Φ.T) (ξ : Fin (g + g) → ℂ) : ∃ x : Fin (g + g) → ℂ, ∀ (t : ℂ) i, kk Φ τ (t • x) i = ka (Φ.θ i τ) ξ t ∧
    kk Φ τ' (cm φ *ᵥ t • x) i = ka (Φ.θ i τ') (IsogenyPeriodMatrix Φ τ τ' φ *ᵥ ξ) t := by
  refine ⟨(2 * Real.pi * I : ℂ)⁻¹ • (Φ.per τ)⁻¹ *ᵥ ξ, fun t i => ⟨?_, ?_⟩⟩
  · rw [twistedTheta_smul_eq_along_line, smul_mulVec, mulVec_smul, smul_inv_smul₀ two_pi_I_ne_zero, mulVec_mulVec, mul_nonsing_inv _ (per_unit h k), one_mulVec]
  · rw [mulVec_smul, twistedTheta_smul_eq_along_line, smul_mulVec, mulVec_smul, mulVec_smul, smul_inv_smul₀ two_pi_I_ne_zero, mulVec_mulVec, mulVec_mulVec]; rfl

lemma mat_eq {M N : Mx g ℂ} {μ : ℕ} (h0 : μ ≠ 0) (hM : Mᵀ * StandardAlternatingMatrix₂ ℂ g * M = μ • StandardAlternatingMatrix₂ ℂ g) (hN : Nᵀ * StandardAlternatingMatrix₂ ℂ g * N = μ • StandardAlternatingMatrix₂ ℂ g)
    (h : ∀ m, fs (M *ᵥ zc m) = fs (N *ᵥ zc m) ∧ sn (M *ᵥ zc m) ⬝ᵥ fs (M *ᵥ zc m) = sn (N *ᵥ zc m) ⬝ᵥ fs (N *ᵥ zc m)) : M = N := by
  have f : ∀ (A B : Mx g ℂ) x y, x ⬝ᵥ (Aᵀ * StandardAlternatingMatrix₂ ℂ g * B) *ᵥ y = fs (A *ᵥ x) ⬝ᵥ sn (B *ᵥ y) - sn (A *ᵥ x) ⬝ᵥ fs (B *ᵥ y) := fun A B x y => by
    rw [← dotProduct_standardSymplectic_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e : ∀ m m', zc m ⬝ᵥ (Mᵀ * StandardAlternatingMatrix₂ ℂ g * N) *ᵥ zc m' = zc m ⬝ᵥ (Nᵀ * StandardAlternatingMatrix₂ ℂ g * N) *ᵥ zc m' := fun m m' => by
    have h1 := f M M (zc m) (zc m')
    rw [hM, ← hN, f] at h1
    have h2 := (h (m + m')).2
    have h3 := (h m).2
    have h4 := (h m').2
    have ad : ∀ x y : Fin (g + g) → ℂ, fs (x + y) = fs x + fs y ∧ sn (x + y) = sn x + sn y := fun _ _ => ⟨rfl, rfl⟩
    rw [show zc (m + m') = zc m + zc m' from funext fun i => by simp [zc]] at h2
    simp only [mulVec_add, ad, add_dotProduct, dotProduct_add] at h2
    rw [f, f]
    simp only [(h _).1, dotProduct_comm (fs _) (sn _)] at h1 h2 h3 h4 ⊢
    linear_combination (-h1 - h2 + h3 + h4) / 2
  have e2 : Mᵀ * StandardAlternatingMatrix₂ ℂ g * N = Nᵀ * StandardAlternatingMatrix₂ ℂ g * N := Matrix.ext fun i j => by
    have z : ∀ i, zc (Pi.single i 1 : Fin (g + g) → ℤ) = Pi.single i 1 := fun i => funext fun k => by simp [zc, Pi.single_apply]
    simpa [z] using e (Pi.single i 1) (Pi.single j 1)
  have u := (isUnit_iff_isUnit_det _).2 (sim_unit (μ := μ) (by exact_mod_cast h0) (by rw [hN, Nat.cast_smul_eq_nsmul]))
  have := congrArg (· * StandardAlternatingMatrix₂ ℂ g) (u.mul_right_cancel e2)
  simpa [Matrix.mul_assoc, symplecticForm_mul_self_eq_neg_one] using this

theorem jets_reg [Fact l.Prime] (hS : Std Φ Z c) (hF : Φ.Fam l) (i) : (fun t : Φ.T => Φ.θ i t 0) ∈ RegK Φ K₀ ∧ (∀ k, (fun t : Φ.T => pd k (Φ.θ i t) 0) ∈ RegK Φ K₀) ∧
    ∀ j k, (fun t : Φ.T => pd j (pd k (Φ.θ i t)) 0) ∈ RegK Φ K₀ := by
  obtain ⟨X, hX⟩ := tow_gen (⟨hF, le_rfl, hS.fin⟩ : LG.Std Φ K₀ l) 0
  have h0 : ∀ i, (fun t : Φ.T => Φ.θ i t 0) ∈ RegK Φ K₀ := fun i => by
    obtain ⟨a, r, e⟩ := hF.zero
    exact (brgRow K₀ n g Φ hF.b_dvd.2.1 _).2 ⟨_, (a i).2, fun t => (e t t.2).1 i⟩
  have h1 : LG.LevelRing Φ K₀ (l ^ 0) ≤ RegK Φ K₀ := Subring.closure_le.2 (by
    rintro _ (h | rfl | ⟨m, i, rfl⟩)
    · exact h
    · rw [show ze Φ (l ^ 0) = 1 from funext fun t => by simpa [ze] using expTwoPiI_intCast₂ 1]
      exact one_mem (RegK Φ K₀)
    · have := thetaJet_level_smul hF (pow_ne_zero 0 (Fact.out : l.Prime).ne_zero) m
      rw [show ((l ^ 0 : ℕ) : ℤ) • m = m by simp] at this
      rw [this, thetaJet_zero]
      simp only [torsionThetaValue_zero]
      exact h0 i)
  have h2 : ∀ α : Fin g →₀ ℕ, (fun t : Φ.T => α.toMultiset.toList.foldr pd (Φ.θ i t) 0) ∈ RegK Φ K₀ := fun α => by
    convert h1 (hX ▸ X.fibreDerivative_mem 0 i α) using 1
    funext t
    rw [thetaJet_apply, show Φ.Ψ i (rq (l ^ 0) (8 • 0)) t = Φ.θ i t from funext fun z => by
      rw [show rq (l ^ 0) (8 • (0 : Fin (g + g) → ℤ)) = 0 from funext fun s => by simp [rq]]; simp [Raw.Ψ]]
    rfl
  refine ⟨h0 i, fun k => by simpa using h2 (Finsupp.single k 1), fun j k => ?_⟩
  have := h2 (Finsupp.single j 1 + Finsupp.single k 1)
  have p : (Finsupp.toMultiset (Finsupp.single j 1 + Finsupp.single k 1)).toList.Perm [j, k] := Multiset.coe_eq_coe.1 (by simp; rfl)
  rcases List.perm_pair.1 p with e | e <;> rw [e] at this
  · exact this
  · convert this using 1
    exact funext fun t => partialDeriv_comm₂ (function_is_analytic hF t.2 i) _ _ _

end MumfordTateTateForms.LG.LevelRing.P
