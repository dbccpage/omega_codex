import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.MirabolicDescent
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {d : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
structure IsAdditiveLocallyConstantAction (X : (Fin d → Fv F v) → Module.End ℂ V) : Prop where
  lc : ∀ y, IsLocallyConstant fun u => X u y
  a : ∀ u w, X (u + w) = X u * X w
  x0 : X 0 = 1
variable {X : (Fin d → Fv F v) → Module.End ℂ V} (H : IsAdditiveLocallyConstantAction X)
include H
theorem IsAdditiveLocallyConstantAction.int (f : SchwartzBruhatSpace d v) (y : V) (ℓ : V →ₗ[ℂ] ℂ) : Integrable (fun u => f.1 u * ℓ (X u y)) (integralVectorHaar d v) :=
  (f.2.1.mul ((H.lc y).comp ℓ)).continuous.integrable_of_hasCompactSupport f.2.2.mul_right
theorem IsAdditiveLocallyConstantAction.ex (y : V) (f : SchwartzBruhatSpace d v) : ∃ z, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ u, f.1 u * ℓ (X u y) ∂integralVectorHaar d v := by
  simpa using ex_int' (φ := fun u => f.1 u • X u y) ((f.2.1.prodMk (H.lc y)).comp fun p => p.1 • p.2)
    (f.2.2.mono fun u hu c => hu (by simp [c])) (integralVectorHaar d v)
def IsAdditiveLocallyConstantAction.p0 (y : V) (f : SchwartzBruhatSpace d v) : V := (H.ex y f).choose
theorem IsAdditiveLocallyConstantAction.p0_app (y f) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.p0 y f) = ∫ u, f.1 u * ℓ (X u y) ∂integralVectorHaar d v :=
  (H.ex y f).choose_spec ℓ
def IsAdditiveLocallyConstantAction.pf : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := LinearMap.mk₂ ℂ H.p0
  (fun y y' f => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, mul_add]; exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, mul_left_comm])
  (fun y f f' => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, Submodule.coe_smul,
      Pi.smul_apply, mul_assoc])
variable (h : Cond ψ c)
def IsAdditiveLocallyConstantAction.act : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := H.pf.compl₂ (InverseFourierOperator h)
theorem IsAdditiveLocallyConstantAction.act_app (y φ) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.act h y φ) = ∫ u, (InverseFourierOperator h φ).1 u * ℓ (X u y) ∂integralVectorHaar d v :=
  H.p0_app _ _ ℓ
theorem IsAdditiveLocallyConstantAction.act_ext (L L' : V →ₗ[ℂ] E) {y y'} (e : ∀ u, L (X u y) = L' (X u y')) (φ) :
    L (H.act h y φ) = L' (H.act h y' φ) := dual_ext fun ℓ => by
  rw [show ℓ (L _) = _ from H.act_app h y φ (ℓ ∘ₗ L), show ℓ (L' _) = _ from H.act_app h y' φ (ℓ ∘ₗ L')]
  simp [e]
theorem IsAdditiveLocallyConstantAction.act_comm' (g : Module.End ℂ V) (e : ∀ u, g * X u = X u * g) (y : V) (φ : SchwartzBruhatSpace d v) :
    g (H.act h y φ) = H.act h (g y) φ := dual_ext fun ℓ => by
  rw [show ℓ (g _) = _ from H.act_app h y φ (ℓ ∘ₗ g), H.act_app]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, e]
theorem IsAdditiveLocallyConstantAction.act_conj (g : Module.End ℂ V) {a : GG d v} (e : ∀ u, g * X u = X (a.val *ᵥ u) * g) (y : V) (φ : SchwartzBruhatSpace d v) :
    g (H.act h y φ) = H.act h (g y) (opM a φ) := dual_ext fun ℓ => by
  have n : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a.det_ne_zero).ne'
  have dt : ‖(invTranspose a).val.det‖⁻¹ = ‖a.val.det‖ := by
    show ‖((a⁻¹).valᵀ).det‖⁻¹ = _
    rw [det_transpose]; simp
  have : InverseFourierOperator h (opM a φ) = ((‖a.val.det‖ : ℝ) : ℂ)⁻¹ • opM (invTranspose a) (InverseFourierOperator h φ) := inverseFourierOperator_eq_of_fourier_eq h (by
    rw [map_smul, ← Module.End.mul_apply, h.weylOperator_mul_leviOperator, dt, LinearMap.smul_apply, inv_smul_smul₀ n, Module.End.mul_apply,
      fourier_inverseFourierOperator]; rfl)
  have i := vec_integral_vecMul (integralVectorHaar d v) (invTranspose a) fun w => (InverseFourierOperator h φ).1 w * ℓ (X (a.val *ᵥ w) (g y))
  have e2 : ∀ u, a.val *ᵥ (u ᵥ* (invTranspose a).val) = u := fun u => by
    show a.val *ᵥ (u ᵥ* (a⁻¹).valᵀ) = u
    rw [vecMul_transpose, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  simp only [e2, dt] at i
  rw [show ℓ (g _) = _ from H.act_app h y φ (ℓ ∘ₗ g), H.act_app, this]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, leviOperator_apply]
  rw [i, inv_mul_cancel_left₀ n]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, e]
theorem IsAdditiveLocallyConstantAction.act_tr (u0 : Fin d → Fv F v) (y : V) (φ : SchwartzBruhatSpace d v) : H.act h (X u0 y) φ = H.act h y (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) :=
  dual_ext fun ℓ => by
  have : InverseFourierOperator h (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) = cmp (Homeomorph.subRight u0) (InverseFourierOperator h φ) := inverseFourierOperator_eq_of_fourier_eq h
    (Subtype.ext (funext fun ξ => by
      conv_rhs => rw [← fourier_inverseFourierOperator h φ]
      rw [h.W_apply, ← integral_add_right_eq_self _ u0]
      show ∫ u, (InverseFourierOperator h φ).1 (u + u0 - u0) * _ ∂_ = (ψ (ξ ⬝ᵥ u0) : ℂ) * (h.W _).1 ξ
      rw [h.W_apply, ← integral_const_mul]
      simp only [add_sub_cancel_right, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, dotProduct_comm u0]
      congr 1; funext u; ring))
  rw [H.act_app, H.act_app, this]
  conv_rhs => rw [← integral_add_right_eq_self _ u0]
  congr 1; funext u
  show _ = (InverseFourierOperator h φ).1 (u + u0 - u0) * _
  rw [add_sub_cancel_right, H.a, Module.End.mul_apply]
theorem IsAdditiveLocallyConstantAction.act_ind (y : V) : ∀ᶠ N : ℕ in atTop, H.act h y (ind d v N) = y := by
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 ((H.lc y).eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  filter_upwards [eventually_ge_atTop (c - k).toNat] with N hN
  refine dual_ext fun ℓ => ?_
  have W1 : (ind d v N).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  conv_rhs => rw [← one_mul (ℓ y), ← W1, ← fourier_inverseFourierOperator h (ind d v N), h.W_apply, ← integral_mul_const]
  rw [H.act_app]; congr 1; funext u
  by_cases hu : (InverseFourierOperator h (ind d v N)).1 u = 0
  · simp [hu]
  rw [inverseFourierOperator_eq_of_fourier_eq h (f := ((qv v ^ (d * (c - N)) : ℝ) : ℂ)⁻¹ • ind d v (c - N)) (by
    rw [map_smul, h.W_ind, inv_smul_smul₀ (qC _), sub_sub_cancel])] at hu ⊢
  have : ‖u‖ ≤ qv v ^ (c - N) := by by_contra c; exact hu (by simp [ind, c])
  rw [e (by rw [dist_zero_right]; exact (this.trans ((residueCard_zpow_mono (by omega)).trans hk)).trans_lt (half_lt_self hε)),
    H.x0]
  simp
theorem IsAdditiveLocallyConstantAction.kill (L : V →ₗ[ℂ] E) (e : ∀ (y : V) (φ : SchwartzBruhatSpace d v), φ.1 0 = 0 → L (H.act h y φ) = 0) (u : Fin d → Fv F v) (y : V) : L (X u y) = L y := by
  obtain ⟨N, a, b⟩ := ((H.act_ind h y).and (H.act_ind h (X u y))).exists
  rw [← b, H.act_tr, ← sub_eq_zero]
  conv_lhs => rw [← a]
  rw [a, ← map_sub]
  nth_rewrite 2 [← a]
  rw [← map_sub]
  exact e _ _ (by simp [Cond.mul])
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.FourierJacobiUniqueness SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k : ℕ} {ψ χ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (ρ : Representation ℂ (GG n v) V) (ρ' : Representation ℂ (GG n v) V') (X : (Fin n → Fv F v) → Module.End ℂ V')
abbrev Rel (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] :=
  Set (Module.End ℂ V × Module.End ℂ V' × ℂ)
def Ext (𝓔 : Rel V V') (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop := ∀ e ∈ 𝓔, ∀ y y', B (e.1 y) (e.2.1 y') = e.2.2 • B y y'
def XX (χ : AddChar (Fv F v) Circle) (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop :=
  ∀ u y y', B y (X u y') = (χ (u ⬝ᵥ eA n _) : ℂ) • B y y'
def CommutesWithActions₂ (𝓔 : Rel V V') : Prop := ∀ e ∈ 𝓔, (∀ g, e.1 * ρ g = ρ g * e.1) ∧ ∀ u, e.2.1 * X u = X u * e.2.1
def Fin1 (ψ χ : AddChar (Fv F v) Circle) (𝓔 : Rel V V') (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop :=
  (∀ u, UniT u → ∀ y y', B (ρ u y) y' = (ψ (supA u.val) : ℂ) • B y y') ∧
  (∀ u, UniT u → ∀ y y', B y (ρ' u y') = (ψ⁻¹ (supA u.val) : ℂ) • B y y') ∧ XX X χ B ∧ Ext 𝓔 B
def Base (ψ χ : AddChar (Fv F v) Circle) (𝓔 : Rel V V') : Prop :=
  ∀ B, Fin1 ρ ρ' X ψ χ 𝓔 B → ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y', l (B y y') = 0
def LFh (j : ℕ) : Prop := ∃ S : Set ℂ, S.Countable ∧ ∀ a ∉ S, ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ,
  (∀ w ∈ unipotentRadicalGL (om n j) (Fv F v), ∀ y y', B (ρ w y) y' = B y y') →
  (∀ w ∈ unipotentRadicalGL (om n j) (Fv F v), ∀ y y', B y (ρ' w y') = B y y') →
  (∀ u : Fin n → Fv F v, (∀ i : Fin n, j ≤ (i : ℕ) → u i = 0) → ∀ y y', B y (X u y') = B y y') →
  (∀ y y', B (ρ (tμ n v (om n j)) y) (ρ' (tμ n v (om n j)) y') = a * B y y') → ∀ y y', B y y' = 0
def ReductionOffCountableSet (ψ χ : AddChar (Fv F v) Circle) (hn : k < n) : Prop := ∃ S : Set ℂ, S.Countable ∧ ∀ θ : (Fv F v)ˣ →* ℂ,
  θ (unif v) ∉ S → ∀ 𝓔, CommutesWithActions₂ ρ X 𝓔 → Base ρ ρ' X ψ χ 𝓔 → ∀ B, MirabolicDescentStep ψ ρ ρ' hn hn.le (sca θ) B → XX X χ B → Ext 𝓔 B →
    ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y', l (B y y') = 0
variable {ρ ρ' X}
theorem reductionOffCountableSet_zero (hn : 0 < n) : ReductionOffCountableSet ρ ρ' X ψ χ hn :=
  ⟨∅, Set.countable_empty, fun θ _ 𝓔 _ hb B S x e => hb B
    ⟨fun u hu => S.w u (Yk_one_of_uniT hu), fun u hu => S.w' u (Yk_one_of_uniT hu), x, e⟩⟩
theorem desc_rel (h : Cond ψ c) (hs : Smooth ρ) {hn : k + 1 < n} {B : V →ₗ[ℂ] V' →ₗ[ℂ] E2} {τ D fl}
    (hD : ∀ y y' φ, D y y' φ = B ((XD_xk_of_smooth hn hs).act h y φ) y')
    (I : IsLocallyDiagonalForm (ρ.comp (emb hn.le)) (ρ'.comp (emb (Nat.le_of_lt hn))) D fl)
    (H : TrilinearFormData (ρ.comp (emb hn.le)) (ρ'.comp (emb (Nat.le_of_lt hn))) τ D)
    {a : Module.End ℂ V} {b : Module.End ℂ V'} {z : ℂ} (ha : ∀ u, a * ρ (xk hn u) = ρ (xk hn u) * a)
    (e : ∀ y y', B (a y) (b y') = z • B y y') (y y') : fl (a y) (b y') = z • fl y y' := by
  obtain ⟨j, p, q⟩ := ((I.ev H (a y) (b y')).and (I.ev H y y')).exists
  have k : ∀ φ, (XD_xk_of_smooth hn hs).act h (a y) φ = a ((XD_xk_of_smooth hn hs).act h y φ) := fun φ =>
    ((XD_xk_of_smooth hn hs).act_ext h (LinearMap.id) a (fun u => by
      show ρ (xk hn u) (a y) = a (ρ (xk hn u) y); rw [← Module.End.mul_apply, ← ha]; rfl) φ).trans rfl
  rw [p, q, hD, hD, k, e, smul_comm]
theorem dotProduct_lastBasisVector_eq_zero {j : ℕ} (hj : j < n) (u : Fin n → Fv F v) (hu : ∀ i : Fin n, j ≤ (i : ℕ) → u i = 0) :
    u ⬝ᵥ eA n (Fv F v) = 0 := Finset.sum_eq_zero fun i _ => by
  unfold eA; split_ifs with hi
  · rw [hu i (by omega), zero_mul]
  · rw [mul_zero]
theorem reductionOffCountableSet_succ (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') (hn : k + 1 < n) (hL : LFh ρ ρ' X (k + 1))
    (R : ReductionOffCountableSet ρ ρ' X ψ χ (Nat.lt_of_succ_lt hn)) : ReductionOffCountableSet ρ ρ' X ψ χ hn := by
  obtain ⟨S, a, b⟩ := R
  obtain ⟨S', a', b'⟩ := hL
  obtain ⟨T, t, ht⟩ := exists_countable_character_values_notMem (v := v) a a' k
  refine ⟨T, t, fun θ hθ 𝓔 hC hB B St x e => ?_⟩
  obtain ⟨D, fl, hD, I, H, St'⟩ := St.desc h hs hs'
  obtain ⟨l, l0, hl⟩ := b _ (ht θ hθ).1 𝓔 hC hB fl (sc_scalarAction θ ▸ St')
    (fun u y y' => by
      have := desc_rel h hs hD I H (a := 1) (b := X u) (fun _ => by rw [one_mul, mul_one]) (fun y y' => x u y y') y y'
      simpa using this)
    (fun q hq y y' => desc_rel h hs hD I H (fun _ => (hC q hq).1 _) (fun y y' => e q hq y y') y y')
  let B1 := B.compr₂ l
  have k1 : ∀ u y y', B1 (ρ (xk hn u) y) y' = B1 y y' := fun u y y' => (XD_xk_of_smooth hn hs).kill h (B1.flip y')
    (fun y φ e => (congrArg l (hD y y' φ)).symm.trans (zero2 H I hl y y' φ e)) u y
  refine ⟨l, l0, b' _ (ht θ hθ).2 B1 (fun w hw y y' => ?_) (fun w hw y y' => ?_) (fun u hu y y' => ?_)
    fun y y' => ?_⟩
  · obtain ⟨u, w', x', z, rfl⟩ := rad_dec hn hw
    rw [pi_mul, k1]; simp [B1, St.w w' x', z]
  · obtain ⟨u, w', x', z, rfl⟩ := rad_dec hn hw
    have e1 := St.x hn u (ρ (xk hn (-u)) y) (ρ' w' y')
    rw [← pi_mul, ← columnUnipotent_add, add_neg_cancel, xk_map_zero, map_one, Module.End.one_apply] at e1
    have e2 := k1 (-u) y (ρ' w' y')
    simp only [B1, LinearMap.compr₂_apply] at e2 ⊢
    rw [pi_mul, e1, e2, St.w' w' x', z]; simp
  · simp [B1, x u y y', dotProduct_lastBasisVector_eq_zero (by omega) u hu]
  · have := St.g (tμ (k + 1) v fun _ => 1) y y'
    rw [embed_torus_one_eq_fundamentalCoweight, FourierJacobiUniqueness.det_one] at this
    exact (congrArg l this).trans (by rw [sca_apply, map_smul]; rfl)
theorem reductionOffCountableSet_of_locallyFinite (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') (hL : ∀ j, 1 ≤ j → j < n → LFh ρ ρ' X j) (k : ℕ) :
    ∀ hn : k < n, ReductionOffCountableSet ρ ρ' X ψ χ hn := by
  induction k with
  | zero => exact fun hn => reductionOffCountableSet_zero hn
  | succ k ih => exact fun hn => reductionOffCountableSet_succ h hs hs' hn (hL _ (by omega) hn) (ih _)
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.FourierJacobiUniqueness SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {k : ℕ} {ψ χ : AddChar (Fv F v) Circle} {c c' : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (ρ : Representation ℂ (GG (k + 1) v) V) (ρ' : Representation ℂ (GG (k + 1) v) V')
  (X : (Fin (k + 1) → Fv F v) → Module.End ℂ V')
def TopStageOffCountableSet (ψ χ : AddChar (Fv F v) Circle) : Prop := ∃ S : Set ℂ, S.Countable ∧ ∀ θ : (Fv F v)ˣ →* ℂ,
  θ (unif v) ∉ S → (∀ t : (Fv F v)ˣ, ‖t.val‖ = 1 → θ t = 1) → ∀ 𝓔, CommutesWithActions₂ ρ X 𝓔 → Base ρ ρ' X ψ χ 𝓔 →
    ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] E2, (∀ g y y', B (ρ g y) (ρ' g y') = θ (GeneralLinearGroup.det g) • B y y') →
      Ext 𝓔 B → ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y', l (B y y') = 0
variable {ρ ρ' X}
theorem topStageOffCountableSet_of_locallyFinite (h : Cond ψ c) (h' : Cond χ c') (hs : Smooth ρ) (hs' : Smooth ρ') (hX : IsAdditiveLocallyConstantAction X)
    (cj : ∀ g u, ρ' g * X u = X (g.val *ᵥ u) * ρ' g)
    (hL : ∀ j, 1 ≤ j → j ≤ k + 1 → LFh ρ ρ' X j) : TopStageOffCountableSet ρ ρ' X ψ χ := by
  obtain ⟨S, a, b⟩ := reductionOffCountableSet_of_locallyFinite (χ := χ) h hs hs' (fun j h1 h2 => hL j h1 h2.le) k (Nat.lt_succ_self k)
  obtain ⟨S', a', b'⟩ := hL (k + 1) (by omega) le_rfl
  obtain ⟨T, t, ht⟩ := exists_countable_character_values_notMem (v := v) a a' k
  refine ⟨T, t, fun θ hθ θ1 𝓔 hC hB B G e => ?_⟩
  let D : V →ₗ[ℂ] V' →ₗ[ℂ] SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E2 := LinearMap.mk₂ ℂ (fun y y' => (B y).comp (hX.act h' y'))
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
  have hD : ∀ y y' φ, D y y' φ = B y (hX.act h' y' φ) := fun _ _ _ => rfl
  have H : TrilinearFormData ρ ρ' (sca θ) D := ⟨hs, hs', fun t e => by simp [sca, e, θ1 t e], fun g y y' φ => by
    rw [hD, hD, ← hX.act_conj h' (ρ' g) (cj g), G, sca_apply]⟩
  obtain ⟨fl, I⟩ := H.ex
  have e0 : ρ.comp (emb le_rfl) = ρ := MonoidHom.ext fun g => by simp [emb_self]
  have e0' : ρ'.comp (emb le_rfl) = ρ' := MonoidHom.ext fun g => by simp [emb_self]
  have St := mirabolicDescentStep_of_equivariant (ψ := ψ) (ρ := ρ) (ρ' := ρ') le_rfl le_rfl (τ := sca θ) (D := D) (fl := fl) (by rwa [e0, e0'])
    (by rwa [e0, e0']) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl]) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl])
  have rel : ∀ (a : Module.End ℂ V) (b : Module.End ℂ V') (z : ℂ), (∀ u, b * X u = X u * b) →
      (∀ y y', B (a y) (b y') = z • B y y') → ∀ y y', fl (a y) (b y') = z • fl y y' := fun a b z hb hr y y' => by
    obtain ⟨j, p, q⟩ := ((I.ev H (a y) (b y')).and (I.ev H y y')).exists
    rw [p, q, hD, hD, ← hX.act_comm' h' b hb, hr, smul_comm]
  obtain ⟨l, l0, hl⟩ := b _ (ht θ hθ).1 𝓔 hC hB fl (sc_scalarAction θ ▸ St) (fun u y y' => by
      obtain ⟨j, p, q, r⟩ := ((I.ev H y (X u y')).and ((I.ev H y y').and (eventually_mul_ballIndicator_eq_smul h' (eA _ _) u))).exists
      rw [p, q, hD, hD, hX.act_tr, r, map_smul, map_smul, smul_comm, dotProduct_comm])
    fun q hq y y' => rel q.1 q.2.1 q.2.2 (hC q hq).2 (e q hq) y y'
  have k1 : ∀ u y y', l (B y (X u y')) = l (B y y') := fun u y y' =>
    hX.kill h' (l ∘ₗ B y) (fun y' φ e => (congrArg l (hD y y' φ)).symm.trans (zero2 H I hl y y' φ e)) u y'
  refine ⟨l, l0, b' _ (ht θ hθ).2 (B.compr₂ l) (fun w hw y y' => by simp [rad_top hw])
    (fun w hw y y' => by simp [rad_top hw]) (fun u _ y y' => k1 u y y') fun y y' => ?_⟩
  rw [← embed_torus_one_eq_fundamentalCoweight le_rfl, emb_self]
  simp only [LinearMap.compr₂_apply, G, FourierJacobiUniqueness.det_one, map_smul, smul_eq_mul]
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness SymplecticTransfer.LB Jac
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]
structure IwahoriFactorisationBasis (U : Subgroup G) (t : G) (J : ℕ → Subgroup G) : Prop where
  op : ∀ m, IsOpen (J m : Set G)
  cp : ∀ m, IsCompact (J m : Set G)
  bas : ∀ N ∈ 𝓝 (1 : G), ∃ m, ∀ j ∈ J m, j ∈ N
  iw : ∀ m, ∀ j ∈ J m, ∃ u ∈ U, u ∈ J m ∧ t⁻¹ * (u⁻¹ * j) * t ∈ J m
  nor : ∀ u ∈ U, t * u * t⁻¹ ∈ U
theorem locallyFinite_of_iwahoriFactorisationBasis {U : Subgroup G} {t : G} {J : ℕ → Subgroup G} (D : IwahoriFactorisationBasis U t J) {π : Representation ℂ G V}
    (ha : Admis π) : FourierJacobiUniqueness.LF (π t) (cv π U) := by
  have st : ∀ x ∈ cv π U, π t x ∈ cv π U := fun x hx => action_mem_coinvariantsKer_of_conj D.nor hx
  have T : ∀ m, ∀ x ∈ fx π (J m), ej ha.1 (D.cp m) (π t x) - π t x ∈ cv π U := fun m x hx =>
    cv_mono inf_le_left (ej_sub_mem_cv_of_orbit_subset ha.1 (D.cp m) (B := U ⊓ J m) inf_le_right (π t x) fun j hj => by
      obtain ⟨u, hu, hu', e⟩ := D.iw m j hj
      refine ⟨u, ⟨hu, hu'⟩, ?_⟩
      have e2 : j * t = u * t * (t⁻¹ * (u⁻¹ * j) * t) := by group
      rw [← pi_mul, e2, pi_mul (u * t), hx _ e, pi_mul])
  let T' : ∀ m, Module.End ℂ (fx π (J m)) := fun m =>
    (ej ha.1 (D.cp m) ∘ₗ π t ∘ₗ (fx π (J m)).subtype).codRestrict _ fun _ => ej_mem_fx ha.1 (D.cp m) _
  have hT : ∀ m (x : fx π (J m)), (T' m x).1 - π t x.1 ∈ cv π U := fun m x => T m x.1 x.2
  have pw : ∀ m (k : ℕ) (x : fx π (J m)), ((T' m ^ k) x).1 - (π t ^ k) x.1 ∈ cv π U := fun m k => by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      have := (cv π U).add_mem (hT m ((T' m ^ k) x)) (st _ (ih x))
      rwa [map_sub, sub_add_sub_cancel] at this
  have pa : ∀ m (p : ℂ[X]) (x : fx π (J m)), (aeval (T' m) p x).1 - aeval (π t) p x.1 ∈ cv π U := fun m p x => by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      convert (cv π U).add_mem a b using 1; abel
    | monomial k z =>
      simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Submodule.coe_smul, ← smul_sub]
      exact (cv π U).smul_mem z (pw m k x)
  choose Q a b using fun m => have := fd_adm ha (D.op m); Algebra.IsIntegral.isIntegral (R := ℂ) (T' m)
  refine ⟨st, Q, a, fun y => ?_⟩
  obtain ⟨m, hm⟩ := D.bas _ (smooth_iff.1 ha.1 y)
  refine ⟨m, ?_⟩
  have := pa m (Q m) ⟨y, fun j hj => hm j hj⟩
  rw [aeval_def, b, LinearMap.zero_apply, Submodule.coe_zero, zero_sub] at this
  exact neg_mem_iff.1 this
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
