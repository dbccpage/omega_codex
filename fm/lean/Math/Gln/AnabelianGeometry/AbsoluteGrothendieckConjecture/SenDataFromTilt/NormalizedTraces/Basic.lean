import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.PadicNormLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂ Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def tateSenTraceConstant (p l : ℕ) : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1)))

def pRpowInvSubOne (p : ℕ) : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))

theorem one_lt_cast_prime_real : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem tateSenTraceConstant_ge1 (l : ℕ) : 1 ≤ tateSenTraceConstant p l := by
  have h1 := one_lt_cast_prime_real (p := p)
  exact Real.one_le_rpow h1.le (div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by linarith) _)
    (by linarith)))

theorem pRpowInvSubOne_ge1 : 1 ≤ pRpowInvSubOne p := by
  have h1 := one_lt_cast_prime_real (p := p)
  exact Real.one_le_rpow h1.le (div_nonneg zero_le_one (by linarith))

theorem padicComplex_galois_smul_one (σ : baseGaloisGroup p) : σ • (1 : ℂ_[p]) = 1 := smul_one (σ : padicAbsGaloisGroup p)

theorem padicComplex_galois_smul_neg (σ : baseGaloisGroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) := smul_neg (σ : padicAbsGaloisGroup p) x

theorem baseGaloisGroup_smul_sum (σ : baseGaloisGroup p) {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • (∑ i ∈ s, f i) = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) f s

theorem baseGaloisGroup_inv_smul_smul (σ : baseGaloisGroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := by
  rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, inv_mul_cancel, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_one_smul]

def elementFixedField (σ : baseGaloisGroup p) : IntermediateField (completedMaxUnramified p) ℂ_[p] where
  carrier := {x | σ • x = x}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_mul₂, hx, hy]
  one_mem' := padicComplex_galois_smul_one σ
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_add_padicComplex, hx, hy]
  zero_mem' := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄ σ
  algebraMap_mem' c := completedMaxUnramified_fix σ _ c.2
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at *; rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_inv, hx]

theorem smul_eq_of_mem_cyclotomicLayer (σ : baseGaloisGroup p) {z : ℂ_[p]} (hz : σ • z = z) {x : ℂ_[p]}
    (hx : x ∈ cyclotomicLayer p z) : σ • x = x :=
  (IntermediateField.adjoin_simple_le_iff.2 hz : cyclotomicLayer p z ≤ elementFixedField σ) hx

theorem smul_eq_of_pow_prime_pow_eq_one_of_level {l : ℕ} (σ : baseGaloisGroup p)
    (hσ : ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) {w : ℂ_[p]} (hw : w ^ p ^ l = 1) :
    σ • w = w := by
  rw [inertiaCyclotomicChar_cyc l w hw σ]
  have h1 := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.toZMod_one hσ
  rw [h1]
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0
    rw [pow_zero, pow_one] at hw
    rw [hw, one_pow]
  · haveI : Fact (1 < p ^ l) := ⟨Nat.one_lt_pow h0.ne' hp.out.one_lt⟩
    rw [ZMod.val_one, pow_one]

theorem HH0_chi {σ : baseGaloisGroup p} (hσ : σ ∈ cyclotomicCharKer p) (l : ℕ) :
    ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) := by
  have h : inertiaCyclotomicChar p σ = 1 := MonoidHom.mem_ker.1 hσ
  rw [cyclotomicCharValue, h, Units.val_one, sub_self, norm_zero]
  positivity

theorem rootOfUnity_mem_cyclotomicTowerClosure {n : ℕ} {w : ℂ_[p]} (hw : w ^ p ^ n = 1) : w ∈ cyclotomicTowerClosure p :=
  fun _ hσ => smul_eq_of_pow_prime_pow_eq_one_of_level _ (HH0_chi hσ n) hw

theorem mem_cyclotomicTowerClosure_of_mem_cyclotomicLayer {n : ℕ} {z x : ℂ_[p]} (hz : z ^ p ^ n = 1) (hx : x ∈ cyclotomicLayer p z) :
    x ∈ cyclotomicTowerClosure p :=
  fun σ hσ => smul_eq_of_mem_cyclotomicLayer σ (rootOfUnity_mem_cyclotomicTowerClosure hz σ hσ) hx

def cyclotomicClosureSubfield : Subfield ℂ_[p] where
  carrier := cyclotomicTowerClosure p
  zero_mem' := fun σ _ => AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄ σ
  one_mem' := fun σ _ => padicComplex_galois_smul_one σ
  add_mem' := fun {x y} hx hy σ hσ =>
    (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_add_padicComplex σ x y).trans (congrArg₂ (· + ·) (hx σ hσ) (hy σ hσ))
  mul_mem' := fun {x y} hx hy σ hσ =>
    (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_mul₂ σ x y).trans (congrArg₂ (· * ·) (hx σ hσ) (hy σ hσ))
  neg_mem' := fun {x} hx σ hσ => (padicComplex_galois_smul_neg σ x).trans (congrArg (fun z => -z) (hx σ hσ))
  inv_mem' := fun x hx σ hσ => (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_inv σ x).trans (congrArg (fun z => z⁻¹) (hx σ hσ))

theorem mem_KIf {x : ℂ_[p]} : x ∈ cyclotomicClosureSubfield (p := p) ↔ x ∈ cyclotomicTowerClosure p := Iff.rfl

theorem continuous_baseGaloisGroup_smul_padicComplex (σ : baseGaloisGroup p) : Continuous fun x : ℂ_[p] => σ • x :=
  AddMonoidHomClass.continuous_of_bound (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) 1
    (fun x => by rw [one_mul]; exact le_of_eq (norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x))

theorem norm_baseGaloisGroup_smul_padicComplex (σ : baseGaloisGroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ := norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem isClosed_cyclotomicTowerClosure : IsClosed (cyclotomicTowerClosure p) := by
  have : cyclotomicTowerClosure p = ⋂ σ ∈ cyclotomicCharKer p, {x : ℂ_[p] | σ • x = x} := by
    ext x; simp only [cyclotomicTowerClosure, isFixedBySubgroup, Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_biInter fun σ _ => isClosed_eq (continuous_baseGaloisGroup_smul_padicComplex σ) continuous_id

theorem cyclotomicTowerClosure_smul_mem (γ : baseGaloisGroup p) {x : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) :
    γ • x ∈ cyclotomicTowerClosure p := by
  intro τ hτ
  have hN : (cyclotomicCharKer p).Normal := by unfold cyclotomicCharKer; infer_instance
  have h : γ⁻¹ * τ * γ ∈ cyclotomicCharKer p := by
    have := hN.conj_mem τ hτ γ⁻¹
    rwa [inv_inv] at this
  calc τ • γ • x = γ • (γ⁻¹ * τ * γ) • x := by
        rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, ← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel, one_mul]
    _ = γ • x := congrArg (fun z => γ • z) (hx _ h)

theorem isClosed_cyclotomicLevelClosure (l : ℕ) : IsClosed (cyclotomicLevelClosure p l) := by
  have : cyclotomicLevelClosure p l = ⋂ σ ∈ {σ : baseGaloisGroup p | ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))},
      {x : ℂ_[p] | σ • x = x} := by
    ext x; simp only [cyclotomicLevelClosure, Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_biInter fun σ _ => isClosed_eq (continuous_baseGaloisGroup_smul_padicComplex σ) continuous_id

section Zeta

variable {ζ : ℕ → ℂ_[p]} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)

include hc in
theorem compatible_root_pow_prime_pow_sub {l n : ℕ} (h : l ≤ n) : ζ n ^ p ^ (n - l) = ζ l := by
  have := compatible_roots_add_pow_eq ζ hc l (n - l)
  rwa [Nat.add_sub_cancel' h] at this

include hc in
theorem cyclotomicLevel_mono {l n : ℕ} (h : l ≤ n) : cyclotomicLayer p (ζ l) ≤ cyclotomicLayer p (ζ n) := by
  apply IntermediateField.adjoin_simple_le_iff.2
  rw [← compatible_root_pow_prime_pow_sub hc h]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

include hζ in
theorem mem_cyclotomicLayer_of_pow_eq_one₂ {l : ℕ} {w : ℂ_[p]} (hw : w ^ p ^ l = 1) : w ∈ cyclotomicLayer p (ζ l) := by
  obtain ⟨i, -, rfl⟩ := (hζ l).eq_pow_of_pow_eq_one hw
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

include hζ in
theorem cyclotomicLayer_zeta_mem_cyclotomicTowerClosure {n : ℕ} {x : ℂ_[p]} (hx : x ∈ cyclotomicLayer p (ζ n)) : x ∈ cyclotomicTowerClosure p :=
  mem_cyclotomicTowerClosure_of_mem_cyclotomicLayer (hζ n).pow_eq_one hx

include hζ in
theorem smul_eq_of_mem_cyclotomicLayer_of_level {l : ℕ} (σ : baseGaloisGroup p) (hσ : ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)))
    {x : ℂ_[p]} (hx : x ∈ cyclotomicLayer p (ζ l)) : σ • x = x :=
  smul_eq_of_mem_cyclotomicLayer σ (smul_eq_of_pow_prime_pow_eq_one_of_level σ hσ (hζ l).pow_eq_one) hx

include hζ in
theorem Kl_Kl {l : ℕ} {x : ℂ_[p]} (hx : x ∈ cyclotomicLayer p (ζ l)) : x ∈ cyclotomicLevelClosure p l :=
  fun σ hσ => smul_eq_of_mem_cyclotomicLayer_of_level hζ σ hσ hx

end Zeta

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
