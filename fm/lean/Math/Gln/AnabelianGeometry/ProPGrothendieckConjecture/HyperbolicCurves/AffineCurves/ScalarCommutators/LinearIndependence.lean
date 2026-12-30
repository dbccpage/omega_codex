import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]
def cyclotomicCharValue₂ (σ : padicAbsGaloisGroup p) : ℂ_[p] := zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)
theorem character_mul_character_inv (σ : padicAbsGaloisGroup p) : cyclotomicCharValue₂ σ * cyclotomicCharValue₂ σ⁻¹ = 1 := by
  rw [cyclotomicCharValue₂, cyclotomicCharValue₂, ← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
theorem character_ne_zero₂ (σ : padicAbsGaloisGroup p) : cyclotomicCharValue₂ σ ≠ 0 := left_ne_zero_of_mul_eq_one (character_mul_character_inv σ)
def galoisRingHom₂ (σ : padicAbsGaloisGroup p) : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom _ ℂ_[p] σ
theorem smul_eq_galoisRingHom (σ : padicAbsGaloisGroup p) (z : ℂ_[p]) : σ • z = galoisRingHom₂ σ z := rfl
theorem galoisRingHom_apply_inv (σ : padicAbsGaloisGroup p) (z : ℂ_[p]) : galoisRingHom₂ σ (galoisRingHom₂ σ⁻¹ z) = z := smul_inv_smul σ z
theorem galois_fixes_character_zpow (σ τ : padicAbsGaloisGroup p) (k : ℤ) : galoisRingHom₂ σ (cyclotomicCharValue₂ τ ^ k) = cyclotomicCharValue₂ τ ^ k := by
  rw [map_zpow₀, cyclotomicCharValue₂, ← smul_eq_galoisRingHom, galois_smul_zC]
def weightTwistedAction {I : Type} (w : I → ℤ) (σ : padicAbsGaloisGroup p) (v : I → ℂ_[p]) : I → ℂ_[p] := fun i => cyclotomicCharValue₂ σ ^ w i * galoisRingHom₂ σ (v i)
theorem weightTwistedAction_inv {I : Type} (w : I → ℤ) (σ : padicAbsGaloisGroup p) (v : I → ℂ_[p]) : weightTwistedAction w σ (weightTwistedAction w σ⁻¹ v) = v := by
  funext i
  simp only [weightTwistedAction]
  rw [map_mul, galois_fixes_character_zpow, galoisRingHom_apply_inv, ← mul_assoc, ← mul_zpow, character_mul_character_inv, one_zpow, one_mul]
theorem mulVec_weight_zero_iff (sl : SL) (hp : p ≠ 2) {I : Type} [Fintype I] (U : OpenSubgroup (padicAbsGaloisGroup p)) (w : I → ℤ) (hw : ∀ i, w i = 0 ∨ w i = -1) (W : Submodule ℂ_[p] (I → ℂ_[p]))
    (F : Matrix I I ℂ_[p]) (inj : ∀ v ∈ W, F *ᵥ v = 0 → v = 0)
    (st : ∀ σ ∈ U, (∀ v ∈ W, weightTwistedAction w σ v ∈ W) ∧ ∃ a : ℂ_[p], ∀ v ∈ W, weightTwistedAction w σ (F *ᵥ v) = a • F *ᵥ weightTwistedAction w σ v)
    (h0 : ∃ v ∈ W, v ≠ 0 ∧ ∀ i, w i ≠ 0 → v i = 0) (h1 : ∃ v ∈ W, ∃ i, w i ≠ 0 ∧ v i ≠ 0) :
    ∀ v ∈ W, (∀ i, w i ≠ 0 → (F *ᵥ v) i = 0) ↔ ∀ i, w i ≠ 0 → v i = 0 := by
  let Y : Submodule ℂ_[p] (I × I → ℂ_[p]) := Submodule.ofLinearComb {G | ∃ μ : ℂ_[p], ∀ v ∈ W, ∀ i, ∑ j, G (i, j) * v j = μ * (F *ᵥ v) i} ⟨0, 0, by simp⟩ (by
    rintro G ⟨μ, h⟩ G' ⟨μ', h'⟩ a a'
    refine ⟨a * μ + a' * μ', fun v hv i => ?_⟩
    rw [add_mul, mul_assoc, mul_assoc, ← h v hv, ← h' v hv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have sy := sl p (I × I) U (fun z => w z.1 - w z.2) Y hp (by
    rintro σ hσ G ⟨μ, h⟩
    obtain ⟨-, a, ha⟩ := st σ hσ
    refine ⟨galoisRingHom₂ σ μ * a, fun v hv i => ?_⟩
    have hv' := (st σ⁻¹ (inv_mem hσ)).1 v hv
    have e := congrFun (ha _ hv') i
    rw [weightTwistedAction_inv] at e
    have e' := congrArg (fun z => cyclotomicCharValue₂ σ ^ w i * galoisRingHom₂ σ z) (h _ hv' i)
    simp only [map_mul, map_sum, Finset.mul_sum] at e'
    simp only [weightTwistedAction, Pi.smul_apply, smul_eq_mul] at e
    rw [mul_left_comm, e, ← mul_assoc] at e'
    rw [← e']
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (weightTwistedAction_inv w σ v) j
    rw [weightTwistedAction] at this
    conv_lhs => rw [← this]
    change cyclotomicCharValue₂ σ ^ (w i - w j) * galoisRingHom₂ σ _ * _ = _
    rw [zpow_sub₀ (character_ne_zero₂ σ)]
    have := zpow_ne_zero (w j) (character_ne_zero₂ σ)
    field_simp)
  have sw := sl p I U w W hp (fun σ hσ => (st σ hσ).1) (-1)
  have z : ∀ k, (∃ v ∈ W, v ≠ 0 ∧ ∀ i j, w i - w j = k → v j = 0) → ∀ v ∈ W, ∀ i, ∑ j, (if w i - w j = k then F i j else 0) * v j = 0 := by
    rintro k ⟨u, hu, n, e⟩ v hv i
    obtain ⟨μ, h⟩ := sy k (fun z => F z.1 z.2) ⟨1, fun v _ i => by rw [one_mul]; rfl⟩
    have : μ = 0 := by
      by_contra m
      refine n (inj u hu (funext fun i => (mul_eq_zero.1 ?_).resolve_left m))
      rw [← h u hu]
      exact Finset.sum_eq_zero fun j _ => by by_cases c : w i - w j = k <;> simp [c, e i j]
    have e := h v hv i
    rw [this, zero_mul] at e
    exact e
  have z1 := z 1 (by
    obtain ⟨v, hv, n, e⟩ := h0
    exact ⟨v, hv, n, fun i j c => e j (by rcases hw i with a | a <;> omega)⟩)
  have z2 := z (-1) (by
    obtain ⟨v, hv, i, n, e⟩ := h1
    refine ⟨_, sw v hv, fun c => e ?_, fun i j c => if_neg (by rcases hw i with a | a <;> rcases hw j with b | b <;> omega)⟩
    simpa [(hw i).resolve_left n] using congrFun c i)
  have f0 : ∀ v ∈ W, ∀ i, (F *ᵥ v) i = ∑ j, if w i = w j then F i j * v j else 0 := fun v hv i => by
    refine Eq.trans ?_ ((congrArg₂ (_ + · + ·) (z1 v hv i) (z2 v hv i)).trans (by rw [add_zero, add_zero]))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rcases hw i with a | a <;> rcases hw j with b | b <;> simp [a, b]
  refine fun v hv => ⟨fun h i n => ?_, fun h i n => ?_⟩
  · have := inj _ (sw v hv) (funext fun i => by
      rcases hw i with a | a
      · rw [f0 _ (sw v hv)]
        exact Finset.sum_eq_zero fun j _ => by rcases hw j with b | b <;> simp [a, b]
      · refine Eq.trans ?_ (h i (by omega))
        rw [f0 _ (sw v hv), f0 v hv]
        exact Finset.sum_congr rfl fun j _ => by rcases hw j with b | b <;> simp [a, b])
    simpa [(hw i).resolve_left n] using congrFun this i
  · rw [f0 v hv]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases c : w i = w j
      · rw [h j (c ▸ n), mul_zero, ite_self]
      · exact if_neg c
theorem eq_zero_of_sum_eval_eq_zero (hp : p ≠ 2) {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (hB : B.Finite) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G)
    (m : ∀ i, ∀ V : X.PP t Bᶜ, G i ∈ V.1) {a : Fin n → ℂ_[p]} (h : ∀ V : X.PP t Bᶜ, ∑ i, a i * X.ev V (G i) = 0) : a = 0 := by
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 t ht
  funext i
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => Fintype.linearIndependent_iff.1 li (fun i => l (a i)) ?_ i
  by_contra z
  obtain ⟨y, y1, y2⟩ := ((fin _ z).and hB.compl_mem_cofinite).exists
  obtain ⟨V, v⟩ := (ne y).1
  have e := congrArg l (h ⟨V, PP_mono (Set.singleton_subset_iff.2 y2) v⟩)
  have m' := fun i => m i ⟨V, PP_mono (Set.singleton_subset_iff.2 y2) v⟩
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (y1 V v)).2 ?_
  simp only [Algebra.smul_def]
  rw [map_zero, map_sum] at e
  refine (place_ev_sum v.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring v.1 _) (m' i)).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e)
  rw [place_ev_c_mul v.1 _ (m' i), PadicComplex.coe_eq, mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end ProPGrothendieck.HyperbolicCurves
