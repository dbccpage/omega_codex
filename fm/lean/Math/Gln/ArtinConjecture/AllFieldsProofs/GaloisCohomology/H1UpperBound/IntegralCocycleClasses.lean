import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.LiftStabilization
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.SubmoduleGenerators
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.IntegralCoboundaries
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

def iq (v : Fin m → ℤ_[p]) : Fin m → ℚ_[p] := fun l => (v l : ℚ_[p])

theorem padicIntVectorCoe_add (v w : Fin m → ℤ_[p]) : iq (v + w) = iq v + iq w := funext fun l => by simp [iq]
theorem padicIntVecCoe_sub (v w : Fin m → ℤ_[p]) : iq (v - w) = iq v - iq w := funext fun l => by simp [iq]
theorem padicIntVecCoe_zero : iq (0 : Fin m → ℤ_[p]) = 0 := funext fun l => by simp [iq]
theorem padicIntVecCoe_smul (a : ℤ_[p]) (v : Fin m → ℤ_[p]) : iq (a • v) = (a : ℚ_[p]) • iq v := funext fun l => by simp [iq]
theorem padicIntVecCoe_sum {n : ℕ} (v : Fin n → Fin m → ℤ_[p]) : iq (∑ i, v i) = ∑ i, iq (v i) :=
  funext fun l => by simp [iq, Finset.sum_apply]
theorem padicIntVectorCoe_injective : Function.Injective (iq (p := p) (m := m)) := fun v w h =>
  funext fun l => Subtype.ext (congrFun h l)
theorem padicIntVecCoe_mulVec (A : Matrix (Fin m) (Fin m) ℤ_[p]) (v : Fin m → ℤ_[p]) :
    iq (A.mulVec v) = Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p])) (iq v) := funext fun l => by
  simp only [iq, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  change algebraMap ℤ_[p] ℚ_[p] (∑ x, A l x * v x) = _
  rw [map_sum]; simp only [map_mul]; rfl

theorem red_add (k : ℕ) (v w : Fin m → ℤ_[p]) : red k (v + w) = red k v + red k w := funext fun l => by simp [red]
theorem red_sub (k : ℕ) (v w : Fin m → ℤ_[p]) : red k (v - w) = red k v - red k w := funext fun l => by simp [red]
theorem red_smul (k : ℕ) (a : ℤ_[p]) (v : Fin m → ℤ_[p]) :
    red k (a • v) = PadicInt.toZModPow k a • red k v := funext fun l => by simp [red]
theorem red_sum (k : ℕ) {n : ℕ} (v : Fin n → Fin m → ℤ_[p]) : red k (∑ i, v i) = ∑ i, red k (v i) :=
  funext fun l => by simp [red, Finset.sum_apply]
theorem red_mulVec (k : ℕ) {g : Γ p} (hg : g ∈ H) (v : Fin m → ℤ_[p]) :
    red k ((R g).mulVec v) = ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R g (red k v) := funext fun l => by
  simp only [ArtinGalois.TateEulerIntegralRep.modPrimePowAction, if_pos hg, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, red, map_sum, map_mul]
theorem red_pow_smul (k : ℕ) (v : Fin m → ℤ_[p]) : red k ((p : ℤ_[p]) ^ k • v) = 0 := by
  rw [red_smul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_smul]

theorem smoothCochain_const {X : Type} (x : X) : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun _ : Γ p => x) := by
  obtain ⟨N, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Γ p) isOpen_univ (Set.mem_univ 1)
  exact ⟨N, fun _ _ _ => rfl⟩

theorem smoothCochain_comp {X Y : Type} (f : X → Y) {h : Γ p → X} (hh : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 h) : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun g => f (h g)) := by
  obtain ⟨N, hN⟩ := hh
  exact ⟨N, fun a n hn => by simp only [hN a n hn]⟩

theorem zero_mem_continuousIntegralCocycles : (0 : Γ p → Fin m → ℤ_[p]) ∈ ContinuousIntegralCocycles H R :=
  ⟨fun a _ b _ => by simp, fun k => smoothCochain_const (red k (0 : Fin m → ℤ_[p]))⟩

theorem add_mem_continuousIntegralCocycles {c c' : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) (hc' : c' ∈ ContinuousIntegralCocycles H R) : c + c' ∈ ContinuousIntegralCocycles H R := by
  refine ⟨fun a ha b hb => ?_, fun k => ?_⟩
  · simp only [Pi.add_apply, hc.1 a ha b hb, hc'.1 a ha b hb, Matrix.mulVec_add]; abel
  · simpa only [Pi.add_apply, red_add] using smoothCochain_add (hc.2 k) (hc'.2 k)

theorem smul_mem_continuousIntegralCocycles (a : ℤ_[p]) {c : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) : a • c ∈ ContinuousIntegralCocycles H R := by
  refine ⟨fun x hx y hy => ?_, fun k => ?_⟩
  · simp only [Pi.smul_apply, hc.1 x hx y hy, smul_add, Matrix.mulVec_smul]
  · simpa only [Pi.smul_apply, red_smul] using smoothCochain_comp (fun v => PadicInt.toZModPow k a • v) (hc.2 k)

theorem sub_mem_continuousIntegralCocycles {c c' : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) (hc' : c' ∈ ContinuousIntegralCocycles H R) : c - c' ∈ ContinuousIntegralCocycles H R := by
  have := add_mem_continuousIntegralCocycles hc (smul_mem_continuousIntegralCocycles (-1) hc'); simpa [sub_eq_add_neg] using this

theorem sum_smul_mem_continuousIntegralCocycles {n : ℕ} (a : Fin n → ℤ_[p]) {cs : Fin n → Γ p → Fin m → ℤ_[p]} (hcs : ∀ i, cs i ∈ ContinuousIntegralCocycles H R) :
    (∑ i, a i • cs i) ∈ ContinuousIntegralCocycles H R :=
  Finset.sum_induction _ (· ∈ ContinuousIntegralCocycles H R) (fun _ _ h1 h2 => add_mem_continuousIntegralCocycles h1 h2) zero_mem_continuousIntegralCocycles fun i _ => smul_mem_continuousIntegralCocycles _ (hcs i)

theorem continuous_of_mem_continuousIntegralCocycles {c : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) (l : Fin m) : Continuous fun g => c g l := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ this : (p : ℝ)⁻¹ < 1)
  obtain ⟨N, hN⟩ := hc.2 n
  have hU : {y : Γ p | x⁻¹ * y ∈ (N : Set (Γ p))} ∈ nhds x :=
    ((continuous_const.mul continuous_id).isOpen_preimage _ N.toOpenSubgroup.isOpen).mem_nhds (by simp)
  filter_upwards [hU] with y hy
  have e := hN x (x⁻¹ * y) hy
  simp only [mul_inv_cancel_left] at e
  have e2 : PadicInt.toZModPow n (c y l - c x l) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrFun e l
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at e2
  rw [dist_eq_norm]
  calc ‖c y l - c x l‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := e2
    _ = (p : ℝ)⁻¹ ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hn

theorem coe_mem_cocycles_of_mem_continuousIntegralCocycles {c : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) :
    (fun g => iq (c g)) ∈ ArtinGalois.TateEulerLimit.Z1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R) := by
  refine ⟨fun a ha b hb => ?_, fun φ => ?_⟩
  · simp only [hc.1 a ha b hb, padicIntVectorCoe_add, padicIntVecCoe_mulVec, ArtinGalois.TateEulerLimit.integralMatrixRep]
  · have h1 : Continuous fun g => iq (c g) := continuous_pi fun l =>
      continuous_subtype_val.comp (continuous_of_mem_continuousIntegralCocycles hc l)
    exact ((LinearMap.continuous_of_finiteDimensional φ).comp h1).continuousOn

def cls (c : Γ p → Fin m → ℤ_[p]) (hc : c ∈ ContinuousIntegralCocycles H R) : ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R) :=
  Submodule.Quotient.mk ⟨fun g => iq (c g), coe_mem_cocycles_of_mem_continuousIntegralCocycles hc⟩

theorem cls_add {c c' : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) (hc' : c' ∈ ContinuousIntegralCocycles H R) :
    cls (c + c') (add_mem_continuousIntegralCocycles hc hc') = cls c hc + cls c' hc' := by
  rw [cls, cls, cls, ← Submodule.Quotient.mk_add]; congr 1

theorem cls_smul (a : ℤ_[p]) {c : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) :
    cls (a • c) (smul_mem_continuousIntegralCocycles a hc) = (a : ℚ_[p]) • cls c hc := by
  rw [cls, cls, ← Submodule.Quotient.mk_smul]; congr 1

theorem cls_eq_zero {c : Γ p → Fin m → ℤ_[p]} (hc : c ∈ ContinuousIntegralCocycles H R) (h0 : cls c hc = 0) :
    ∃ u, ∀ g ∈ H, iq (c g) = ArtinGalois.TateEulerLimit.integralMatrixRep p R g u - u :=
  (Submodule.Quotient.mk_eq_zero _).1 h0

end
end ArtinGaloisProofs.TorsionH1UpperBound
