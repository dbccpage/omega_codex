import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.HodgeTate
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Ordinary

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g : ℕ}

variable (Y) in
def preserving : Submonoid X.Galois where
  carrier := {σ | ∀ f ∈ Y, σ f ∈ Y}
  one_mem' _ h := h
  mul_mem' hσ hτ f h := hσ _ (hτ f h)

theorem apply_eq_of_fixing {σ : X.Galois} (hσ : σ ∈ Y.fixingSubgroup) {f : X.Ω} (hf : f ∈ Y) :
    σ f = f :=
  hσ ⟨f, hf⟩

theorem mem_preserving {σ : X.Galois} (hσ : σ ∈ Y.fixingSubgroup) : σ ∈ preserving Y :=
  fun _ hf => (apply_eq_of_fixing hσ hf).symm ▸ hf

theorem cyclotomic_of_mem_geometric {σ : X.Galois} (hσ : σ ∈ X.geometric.fixingSubgroup) :
    cyclotomic X σ = 1 :=
  cyclotomic_eq_one fun _ _ hn h => mem_fixingSubgroup_geometric.1 hσ _ (isAlgebraic_of_pow_eq_one hn h)

variable (Y) in
def twistedAction : Representation ℚ_[p] (preserving Y) (X.cohomology p (Y ⊔ X.geometric)) where
  toFun σ := (cyclotomic X σ.1 • conjugation X σ.1).restrict fun _ h =>
    Submodule.smul_mem _ _ (conjugation_mem (apply_mem_sup_geometric σ.2) h)
  map_one' := LinearMap.ext fun c => Subtype.ext <| by
    change cyclotomic X 1 • conjugation X 1 c.1 = c.1
    simp
  map_mul' σ τ := LinearMap.ext fun c => Subtype.ext <| by
    change cyclotomic X (σ.1 * τ.1) • conjugation X (σ.1 * τ.1) c.1 =
      cyclotomic X σ.1 • conjugation X σ.1 (cyclotomic X τ.1 • conjugation X τ.1 c.1)
    simp [mul_smul]

theorem coe_twistedAction (σ : preserving Y) (c : X.cohomology p (Y ⊔ X.geometric)) :
    (twistedAction Y σ c).1 = cyclotomic X σ.1 • conjugation X σ.1 c.1 := rfl

theorem twistedAction_eq_one {σ : preserving Y} (hY : σ.1 ∈ Y.fixingSubgroup)
    (h : σ.1 ∈ X.geometric.fixingSubgroup) : twistedAction Y σ = 1 :=
  LinearMap.ext fun c => Subtype.ext <| by
    rw [coe_twistedAction, cyclotomic_of_mem_geometric h, one_smul,
      conjugation_eq_self (mem_fixingSubgroup_sup.2 ⟨hY, h⟩) c.2]
    rfl

theorem commute_twistedAction {σ γ : preserving Y} (hγ : γ.1 ∈ X.geometric.fixingSubgroup)
    (h : ∀ f ∈ Y, σ.1 (γ.1 f) = γ.1 (σ.1 f)) : Commute (twistedAction Y σ) (twistedAction Y γ) := by
  have hY : (γ.1 * σ.1)⁻¹ * (σ.1 * γ.1) ∈ Y.fixingSubgroup := fun f =>
    (γ.1 * σ.1).symm_apply_eq.2 (h f f.2)
  have hγ' := mem_fixingSubgroup_geometric.1 hγ
  have hk : (γ.1 * σ.1)⁻¹ * (σ.1 * γ.1) ∈ X.geometric.fixingSubgroup :=
    mem_fixingSubgroup_geometric.2 fun a ha => (γ.1 * σ.1).symm_apply_eq.2 <| by
      change σ.1 (γ.1 a) = γ.1 (σ.1 a)
      rw [hγ' a ha, hγ' _ ((isAlgebraic_apply_iff _).2 ha)]
  have e : σ * γ = γ * σ * ⟨_, mem_preserving hY⟩ := Subtype.ext (mul_inv_cancel_left _ _).symm
  rw [commute_iff_eq, ← map_mul, e, map_mul, twistedAction_eq_one (σ := ⟨_, mem_preserving hY⟩) hY hk,
    mul_one, map_mul]

theorem apply_comm_of_pow_eq_one (σ τ : X.Galois) {n : ℕ} {ζ : X.Ω} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    σ (τ ζ) = τ (σ ζ) := by
  have : NeZero n := ⟨hn⟩
  have key (σ : X.Galois) : ∃ m : ℕ, σ ζ = ζ ^ m :=
    map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq ζ h)
  obtain ⟨a, ha⟩ := key σ
  obtain ⟨b, hb⟩ := key τ
  rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]

theorem exists_smul_integral (c : X.cohomology p (Y ⊔ X.geometric)) :
    ∃ a : ℚ_[p], a ≠ 0 ∧ ∀ σ, ‖(a • c).1 σ‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_integral c.2
  exact ⟨_, pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), hn⟩

theorem twistedAction_integral (τ : preserving Y) {c : X.cohomology p (Y ⊔ X.geometric)}
    (h : ∀ σ, ‖c.1 σ‖ ≤ 1) (σ : X.Galois) : ‖(twistedAction Y τ c).1 σ‖ ≤ 1 := by
  rw [coe_twistedAction, Pi.smul_apply, norm_smul, norm_cyclotomic, one_mul]
  exact h _

theorem twistedAction_sub_integral (τ : preserving Y) {c : X.cohomology p (Y ⊔ X.geometric)}
    (h : ∀ σ, ‖c.1 σ‖ ≤ 1) (σ : X.Galois) : ‖((twistedAction Y τ - 1) c).1 σ‖ ≤ 1 :=
  (PadicInt.subring p).sub_mem (twistedAction_integral τ h σ) (h σ)

namespace IsHodgeTateMap
variable {D : ResidueDisc Y v z} {t : X.Ω}
  {ω : X.cohomology p (Y ⊔ X.geometric) →ₗ[ℚ_[p]] PowerSeries ℂ_[p]} (hω : IsHodgeTateMap D g t ω)
include hω

theorem twistedAction_eq_zero (hY : IsGoodAt X Y v g) (σ : preserving Y)
    {c : X.cohomology p (Y ⊔ X.geometric)} (hc : ω c = 0) : ω (twistedAction Y σ c) = 0 := by
  obtain ⟨a, ha, h⟩ := exists_smul_integral c
  rw [← smul_eq_zero_iff_right ha, ← ω.map_smul, ← LinearMap.map_smul,
    hω.eq_zero_iff _ (twistedAction_integral σ h)]
  intro j
  obtain ⟨s, hs, hv⟩ := (hω.eq_zero_iff _ h).1 (by rw [ω.map_smul, hc, smul_zero]) j
  refine ⟨_, hs.conjugate σ.2, ?_⟩
  have hσ := apply_mem_sup_geometric σ.2
  have key (f) (hf : f ∈ Y ⊔ X.geometric) (h : f ∈ v) : σ.1 f ∈ v :=
    (hY.unique σ.1 _ (hσ f hf)).1 (apply_mem_smul.2 h)
  have hζ := D.mem_cover D.coord_mem
  have e : logDerivative D.coord (σ.1 s) =
      σ.1 (logDerivative D.coord s) * derivation D.coord (σ.1 D.coord) := by
    rw [logDerivative, logDerivative, map_div₀, apply_derivation, div_mul_eq_mul_div,
      ← derivation_chain fun h => D.isParameter.transcendental ((isAlgebraic_apply_iff _).1 h)]
  rw [e]
  refine mul_mem (key _ (logDerivative_mem hζ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hs.pow_mem) hv) ?_
  exact (v.valuation_le_one_iff _).1 <| (D.valuation_derivation_le (hσ _ hζ)).trans <|
    (v.valuation_le_one_iff _).2 (key _ hζ (D.mem_valuationSubring D.coord_mem))

variable {Γ : Subgroup X.Galois} {γ c : Γ} (hC : CartierStep) (hY : IsHeisenbergCover X Y v g Γ γ c)
  (hD : HasResidueDiscs Y v)
include hC hY hD

theorem new_sub_eq_zero {τ : preserving Y} (hτ : τ.1 ∈ Y.fixingSubgroup)
    (hμ : ∀ (n : ℕ) (ζ : X.Ω), n ≠ 0 → ζ ^ n = 1 → τ.1 ζ = ζ) (x : X.cohomology p (Y ⊔ X.geometric)) :
    ω ((twistedAction Y ⟨γ, hY.apply_mem _ γ.2⟩ - 1) ((twistedAction Y τ - 1) x)) = 0 := by
  obtain ⟨a, ha, h⟩ := exists_smul_integral x
  rw [← smul_eq_zero_iff_right ha, ← ω.map_smul, ← LinearMap.map_smul, ← LinearMap.map_smul,
    hω.eq_zero_iff _ (twistedAction_sub_integral _ (twistedAction_sub_integral τ h))]
  intro j
  have hn := pow_ne_zero j (Fact.out : p.Prime).ne_zero
  obtain ⟨s, hs, hring, h₁⟩ : ∃ s, IsKummer Y (a • x).1 j s ∧ s ^ p ^ j ∈ D.ring ∧ s - 1 ∈ z.nonunits := by
    obtain ⟨s, hs⟩ := exists_isKummer D.isEtale (a • x).2 h j
    obtain ⟨f, hf, hring, h₁⟩ := D.normalize s hs.mem hs.ne_zero _ hn hs.pow_mem
    refine ⟨_, hs.mul_of_mem D.isEtale hf ?_, hring, h₁⟩
    rintro rfl
    simp [ValuationSubring.mem_nonunits_iff] at h₁
  have hs' := (hs.conjugate τ.2).div hs
  refine ⟨_, (hs'.conjugate (hY.apply_mem _ γ.2)).div hs', logDerivative_mem_of_isNewOrdinary hC hY.good
    hD D (hY.le γ.2) (hY.apply_mem _ γ.2) hY.order_coprime hY.ordinary hs'.mem hn hs'.pow_mem ?_⟩
  have ideal {w : ValuationSubring X.Ω} {a b : X.Ω} (ha : a ∈ w.nonunits) (hb : b ∈ w) :
      a * b ∈ w.nonunits := by
    rw [w.mem_nonunits_iff, map_mul]
    exact (mul_le_of_le_one_right' ((w.valuation_le_one_iff b).2 hb)).trans_lt ha
  have hsz : s ∈ z := by simpa using add_mem (z.nonunits_subset h₁ : s - 1 ∈ z) (one_mem z)
  rw [div_pow, ← map_pow, div_sub_one (pow_ne_zero _ hs.ne_zero), div_eq_mul_inv]
  refine ideal (hY.inertia _ hτ (fun _ => sub_mem_nonunits_of_fixes_rootsOfUnity D.isPadic hμ) _
    hs.pow_mem (D.mem_valuationSubring hring)) (D.mem_valuationSubring (D.inv_mem hring ?_))
  rw [← mul_geom_sum]
  exact ideal h₁ (sum_mem fun i _ => pow_mem hsz i)

theorem new_comm {σ τ : preserving Y} (hσ : σ.1 ∈ Y.fixingSubgroup) (hτ : τ.1 ∈ Y.fixingSubgroup)
    (x : X.cohomology p (Y ⊔ X.geometric)) :
    ω ((twistedAction Y ⟨γ, hY.apply_mem _ γ.2⟩ - 1)
      (twistedAction Y (σ * τ) x - twistedAction Y (τ * σ) x)) = 0 := by
  have hκ := mul_mem (mul_mem hσ hτ) (inv_mem (mul_mem hτ hσ))
  have e : σ * τ = ⟨_, mem_preserving hκ⟩ * (τ * σ) := Subtype.ext (inv_mul_cancel_right _ _).symm
  rw [e, map_mul]
  refine hω.new_sub_eq_zero hC hY hD (τ := ⟨_, mem_preserving hκ⟩) hκ (fun n ζ hn h => ?_)
    (twistedAction Y (τ * σ) x)
  exact (apply_comm_of_pow_eq_one σ.1 τ.1 (ζ := (τ.1 * σ.1).symm ζ) hn
    (by rw [← map_pow, h, map_one])).trans ((τ.1 * σ.1).apply_symm_apply ζ)

end IsHodgeTateMap

end MainClauses.AnabelianReciprocity.PadicSection.Forms
