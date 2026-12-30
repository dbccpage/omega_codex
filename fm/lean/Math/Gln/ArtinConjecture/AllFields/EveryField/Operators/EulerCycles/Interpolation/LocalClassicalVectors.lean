import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Defs
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {L : PField p} [FiniteDimensional ℚ_[p] L] {F : Model 𝔈 L} {s : Bool}
  {𝒱 : Weight N} {w : Emb p L → ℤ} {χ θ : Lˣ →ₜ* ℂ_[p]ˣ} {f : GL (Fin N) L → ℂ_[p]} {Φ : GL (Fin N) L → 𝒱.End L ℂ_[p]}
  {t : (GL (Fin N) L → ℂ_[p]) →ₗ[ℂ_[p]] ArtinSoluble.C.Rec.M p (F.Idx N)}

variable (w χ) in
def LocalWeightCondition : Prop := IsAlg χ ∧ integerWeights χ = w

theorem LocalWeightCondition.smoothPart_val_eq_div (h : LocalWeightCondition w χ) (u) : (sm χ u).val = χ u / algHom w u := by
  rw [← Units.val_div_eq_div_val, ← h.2, div_eq_mul_inv]; rfl

theorem det_smooth (h : IsLocallyConstant θ) : IsLocallyConstant fun g : GL (Fin N) L => (θ g.det).val :=
  (h.comp Units.val).comp_continuous Matrix.GeneralLinearGroup.continuous_det

theorem cc_mul (h : IsCc Φ) (k : IsLocallyConstant f) : IsCc fun g => f g • Φ g := ⟨k.comp₂ h.1 (· • ·), h.2.mono fun _ n z => n (by simp [z])⟩
theorem coef_mul (g) : coef 𝒱 (fun g => f g • Φ g) g = f g * coef 𝒱 Φ g := by simp only [coef, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem trace_loc (g) : (Φ g * 𝒱.loc χ g⁻¹).trace = coef 𝒱 Φ g / χ g.det := by
  have : 𝒱.loc χ g⁻¹ = (χ g⁻¹.det).val • 𝒱.loc (1 : Lˣ →ₜ* ℂ_[p]ˣ) g⁻¹ := by
    simp only [Weight.loc, ArtinSoluble.L.Loc.Highest.twist_eq, Units.smul_def, smul_smul]
    congr 1; simp
  rw [this, Matrix.mul_smul, Matrix.trace_smul, map_inv, map_inv χ, Units.val_inv_eq_inv_val, div_eq_inv_mul]; rfl

variable (𝒱 w) in
def LA : Submodule ℂ_[p] (GL (Fin N) L → ℂ_[p]) where
  carrier := {f | ∃ Φ, IsCc Φ ∧ ∀ g, f g = coef 𝒱 Φ g / algHom w g.det}
  zero_mem' := ⟨0, ⟨.const _, .zero⟩, by simp [coef]⟩
  add_mem' := fun ⟨Φ, a, b⟩ ⟨Ψ, c, d⟩ => ⟨Φ + Ψ, ⟨a.1.add c.1, a.2.add c.2⟩, by simp [b, d, coef, add_mul, add_div]⟩
  smul_mem' c _ := fun ⟨Φ, a, b⟩ => ⟨_, cc_mul a (.const c), fun g => by rw [coef_mul, mul_div_assoc, ← b]; rfl⟩

namespace LA
variable (m : f ∈ LA 𝒱 w)
include m

theorem mul {φ : GL (Fin N) L → ℂ_[p]} (h : IsLocallyConstant φ) : (fun g => φ g * f g) ∈ LA 𝒱 w :=
  m.elim fun _ ⟨a, b⟩ => ⟨_, cc_mul a h, fun g => by rw [coef_mul, mul_div_assoc, ← b]⟩

theorem move (g h) : (fun k => f (g * k * h)) ∈ LA 𝒱 w := m.elim fun _ ⟨a, b⟩ =>
  ⟨_, cc_mul (TwoAux.cc_move a g h) (.const (algHom w (g * h).det).val⁻¹), fun k => by
    rw [coef_mul, TwoAux.coef_move]; simp only [b, map_mul, Units.val_mul, const]; ring⟩

theorem compact : HasCompactSupport f := m.elim fun _ ⟨a, b⟩ => a.2.mono fun _ n z => n (by simp [b, coef, z])

theorem continuous : Continuous f := m.elim fun _ ⟨a, b⟩ => funext b ▸ (RationalInterpolation.continuous_coef 𝒱 a.1.continuous).div₀
  (Units.continuous_val.comp ((algHom w).continuous.comp Matrix.GeneralLinearGroup.continuous_det)) fun _ => Units.ne_zero _

theorem exists_coef (h : LocalWeightCondition w χ) : ∃ Φ, IsCc Φ ∧ ∀ g, coef 𝒱 Φ g = χ g.det * f g :=
  m.elim fun _ ⟨a, b⟩ => ⟨_, cc_mul a (det_smooth h.1.smooth), fun g => by rw [coef_mul, b, h.smoothPart_val_eq_div]; ring⟩
end LA

variable (L) in
def localPrimeUnit : Lˣ := .mk0 (p : L) (NeZero.ne _)

theorem val_scalar {A : Type} [CommRing A] (u : Aˣ) : (Matrix.GeneralLinearGroup.scalar (Fin N) u).val = u.val • 1 := (Matrix.smul_one_eq_diagonal _).symm

variable (θ) in
def tw (n : ℕ) : Module.End ℂ_[p] (GL (Fin N) L → ℂ_[p]) where
  toFun f g := f (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n) * g) / θ (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n) * g : GL (Fin N) L).det
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _

theorem tw_mem (m : f ∈ LA 𝒱 w) (h : IsLocallyConstant θ) (n) : tw θ n f ∈ LA 𝒱 w :=
  Set.mem_of_eq_of_mem (funext fun _ => by rw [mul_one]; exact div_eq_inv_mul _ _) (LA.move (LA.mul m (det_smooth h).inv) (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n)) 1)

variable (s 𝒱 w t) in
structure IsTestFunctionVector : Prop where
  pos : ∀ i, 1 ≤ 𝒱.low + w (F.emb (s, i))
  eq : ∀ Φ, IsCc Φ → t (fun g => coef 𝒱 Φ g / algHom w g.det) = tf F 𝒱 s (algHom w) Φ

theorem exists_isTestFunctionVector (pos : ∀ i, 1 ≤ 𝒱.low + w (F.emb (s, i))) : ∃ t, IsTestFunctionVector (F := F) s 𝒱 w t := by
  obtain ⟨T, h⟩ := exists_linearMap_boundaryVector (F := F) (s := s) (𝒱 := 𝒱) ⟨(isAlg_algHom w).1, by rwa [(isAlg_algHom w).2]⟩
  exact ⟨T ∘ₗ LinearMap.mulRight ℂ_[p] fun g : GL (Fin N) L => (algHom w g.det).val, pos, fun Φ cc =>
    (congrArg T (funext fun _ => div_mul_cancel₀ _ (Units.ne_zero _))).trans (h Φ cc)⟩

namespace IsTestFunctionVector
variable (ht : IsTestFunctionVector s 𝒱 w t)
include ht

theorem posOn (h : LocalWeightCondition w χ) : F.PosOn s 𝒱 χ := ⟨h.1, h.2 ▸ ht.pos⟩

theorem pull (m : f ∈ LA 𝒱 w) (g h) : F.pull g h (t f) = t fun k => f (g * k * h) := by
  obtain ⟨Φ, a, b⟩ := m
  have c := TwoAux.cc_move a g h
  refine ((algHom w (g * h).det).isUnit.smul_left_cancel).1 ?_
  rw [funext b, ht.eq Φ a, ← boundaryVector_eq_smul_pull (ht.posOn (isAlg_algHom w)) a c g h (TwoAux.coef_move g h), ← ht.eq _ c, ← map_smul]
  refine congrArg t (funext fun k => ?_)
  simp only [TwoAux.coef_move, map_mul, Units.val_mul, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem move (m : f ∈ LA 𝒱 w) (sm : IsLocallyConstant θ) (n) (h : GL (Fin N) L) (β) :
    θ h.det * ∑' α, ((𝔈.mat (F.mulMat (1 : GL (Fin N) L).1 h.1) α β : PadicAlgCl p) : ℂ_[p]) * t (tw θ n f) α = t (tw θ n fun g => f (g * h)) β := by
  have : t (tw θ n fun g => f (g * h)) = (θ h.det).val • F.pull 1 h (t (tw θ n f)) := by
    rw [ht.pull (tw_mem m sm n), ← map_smul]
    refine congrArg t (funext fun k => ?_)
    simp only [tw, LinearMap.coe_mk, AddHom.coe_mk, one_mul, map_mul, Units.val_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    field_simp
  rw [this]
  exact congrArg ((θ h.det).val * ·) (LocalModelAction.hasSum_pull 𝔈 (F.isUnit_mulMat 1 h) (t (tw θ n f)) β).tsum_eq

set_option maxHeartbeats 1600000 in
theorem dilate (h : LocalWeightCondition w χ) (cc : IsCc Φ) (n : ℕ) (α) : Loc.dilate n (tf F 𝒱 s χ Φ) α =
    t (fun g => coef 𝒱 Φ (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n) * g) / χ (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n) * g : GL (Fin N) L).det) α := by
  have c := cc_mul (f := fun g => (sm χ g.det).val⁻¹) cc (by
    first
      | exact IsLocallyConstant.comp (f := fun g : GL (Fin N) L => (sm χ g.det).val) (det_smooth h.1.smooth) fun x => x⁻¹
      | exact (det_smooth h.1.smooth).inv)
  have e (g) : coef 𝒱 Φ g / χ g.det = coef 𝒱 (fun g => (sm χ g.det).val⁻¹ • Φ g) g / algHom w g.det := by rw [coef_mul, h.smoothPart_val_eq_div]; field_simp
  have : tf F 𝒱 s χ Φ = t fun g => coef 𝒱 Φ g / χ g.det := by
    rw [funext e, ht.eq _ c]
    simp [tf, Model.tM, LocalWeightCondition.smoothPart_val_eq_div (isAlg_algHom w), h.2, (isAlg_algHom w).2, div_eq_inv_mul]
  have k := ht.pull ⟨_, c, e⟩ (Matrix.GeneralLinearGroup.scalar (Fin N) (localPrimeUnit L ^ n)) 1
  simp only [mul_one] at k
  rw [this, ← k, Model.pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat _ _), ← 𝔈.op_zpow, ← F.mulMat_zpow, val_scalar, zpow_natCast]; rfl
end IsTestFunctionVector

variable (F) in
theorem exists_nebentypus (ω : (Z2 p)ˣ → ℂ_[p]) (cc : IsCc Φ) (h : ∀ z k, coef 𝒱 Φ (cen N F z * k) = ω z * coef 𝒱 Φ k) {g} (ne : coef 𝒱 Φ g ≠ 0) :
    ∃ ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ, IsOfFinOrder ϰ ∧ ∀ Φ, IsCc Φ → (∀ z k, coef 𝒱 Φ (cen N F z * k) = ω z * coef 𝒱 Φ k) →
      ∀ z k, (ϰ z : ℂ_[p]) • Φ (cen N F z * k) = Φ k := by
  have sc (u : Lˣ) : ∃ c : ℂ_[p], 𝒱.loc (1 : Lˣ →ₜ* ℂ_[p]ˣ) (Matrix.GeneralLinearGroup.scalar (Fin N) u) = c • 1 := by
    have a (σ : Emb p L) : (Matrix.GeneralLinearGroup.scalar (Fin N) u).val.map (embIn ℂ_[p] σ) = embIn ℂ_[p] σ u • 1 := by
      rw [val_scalar, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
    have b (c : Emb p L → ℂ_[p]) : (𝒱.tens fun σ => c σ • 1 : 𝒱.End L ℂ_[p]) = (∏ σ, c σ) • 𝒱.tens 1 := by
      ext; simp [Weight.tens, Finset.prod_mul_distrib, -map_one]
    rw [Weight.loc, ArtinSoluble.L.Loc.Highest.twist_eq]
    simp only [a, Weight.ρ_smul, map_one, b, Units.smul_def, smul_smul]
    exact ⟨_, rfl⟩
  have (z : (Z2 p)ˣ) : ∃ c : ℂ_[p], ∀ Φ, IsCc Φ → (∀ z k, coef 𝒱 Φ (cen N F z * k) = ω z * coef 𝒱 Φ k) → ∀ k, c • Φ (cen N F z * k) = Φ k := by
    obtain ⟨c, e⟩ : ∃ c : ℂ_[p], 𝒱.loc (1 : Lˣ →ₜ* ℂ_[p]ˣ) (cen N F z)⁻¹ = c • 1 := sc (z⁻¹.map (ofUnramifiedQuadraticIntegers F).toMonoidHom)
    have n : ω z ≠ 0 := fun n => ne (by simpa [n] using h z ((cen N F z)⁻¹ * g))
    refine ⟨c / ω z, fun Φ cc h => congrFun (coef_injective 𝒱 (Φ := fun k => (c / ω z) • Φ (cen N F z * k))
      ((cc.1.comp_continuous (continuous_const_mul _)).comp ((c / ω z) • ·)) cc.1 (funext fun k => mul_left_cancel₀ n ?_))⟩
    rw [← h]
    simp only [coef, mul_inv_rev, map_mul, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, mul_one, smul_eq_mul]
    field_simp
  choose c hc using this
  have k (z) := hc z Φ cc h
  have n : Φ g ≠ 0 := fun z => ne (by simp [coef, z])
  have un {z} {a : ℂ_[p]} (e : a • Φ (cen N F z * g) = Φ g) : c z = a :=
    smul_left_injective ℂ_[p] (right_ne_zero_of_smul (e.trans_ne n)) ((k z g).trans e.symm)
  refine ⟨MonoidHom.toHomUnits ⟨⟨c, un (by simp)⟩, fun a b => un (a := c a * c b) (by rw [map_mul, mul_assoc, mul_comm (c a), mul_smul, k, k])⟩,
    Vec.isOfFinOrder_iff.2 ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_), fun Φ a b z => hc z Φ a b⟩
  filter_upwards [(cc.1.comp_continuous ((CoefficientExtension₂.continuous_cen F).mul_const g)).eventually_eq z] with y (e : Φ (_ * g) = Φ (_ * g))
  exact Units.ext (un (a := c z) (by rw [e, k]))

variable (F) in
theorem exists_cyc (k : ℤ) : ∃ c : (Z2 p)ˣ →* (Z2 p)ˣ, ∀ z, (c z).val = An.cycPow k (ofUnramifiedQuadraticIntegers F z) := by
  have n (x : Lˣ) := (x.isUnit.map (Algebra.norm ℚ_[p])).ne_zero
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have e (x : Lˣ) : (cyc x.val : ℚ_[p]) = Algebra.norm ℚ_[p] x.val / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x.val).valuation :=
    invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨_, by rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (n x)]; exact div_self_le_one _⟩, rfl⟩
  let c : Lˣ →* ℤ_[p] := ⟨⟨fun x => cyc x.val, PadicInt.ext ((e 1).trans (by simp))⟩, fun a b => PadicInt.ext ((e _).trans (by
    dsimp only
    rw [PadicInt.coe_mul, e, e, Units.val_mul, map_mul, Padic.valuation_mul (n a) (n b), zpow_add₀ p0, mul_div_mul_comm]))⟩
  exact ⟨(toUnramifiedQuadraticIntegers.toMonoidHom.comp (c.comp (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom ^ k))).toHomUnits, fun z => by simp [c, An.cycPow]⟩

theorem cen_mul_mem {z g} : cen N F z * g ∈ cpt L N ↔ g ∈ cpt L N := by
  have : (cen N F z * g).val = ofUnramifiedQuadraticIntegers F z • g.val := (Algebra.smul_def (ofUnramifiedQuadraticIntegers F z) g.val).symm
  simp only [cpt, Set.mem_setOf, Matrix.GeneralLinearGroup.val_det_apply, this, Matrix.det_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow,
    FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_pow, one_mul]

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
