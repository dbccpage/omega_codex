import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.JetCriterion
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace H
open MvPolynomial
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}

def evR (Φ : Raw K₀ n g) (y : Fin n → ℂ) : Φ.Reg →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) y).comp Φ.Reg.val.toRingHom
def fL (Φ : Raw K₀ n g) (y : Fin n → ℂ) : MP Φ.ι ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ := LinearMap.pi fun v => (aeval fun i => Φ.θ i y v).toLinearMap
theorem formEvalLinear_apply (y F) : fL Φ y F = frm Φ y F := rfl
abbrev HomogeneousFormsOfFamily (Φ : Raw K₀ n g) (e : ℕ) := {F : MP Φ.ι Φ.Reg // F.IsHomogeneous e}
def formCombination₂ {e d} (Δ : Φ.Reg) (F : HomogeneousFormsOfFamily Φ e) (b : Fin d → Φ.Reg) (k : Fin d → HomogeneousFormsOfFamily Φ e) : HomogeneousFormsOfFamily Φ e :=
  ⟨C Δ * F.1 - ∑ j, C (b j) * (k j).1, (F.2.C_mul _).sub (.sum _ _ _ fun j _ => (k j).2.C_mul _)⟩

theorem span_hom (y e) : Submodule.span ℂ (Set.range fun F : HomogeneousFormsOfFamily Φ e => map (evR Φ y) F.1) = homogeneousSubmodule Φ.ι ℂ e := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => ?_
  · rintro _ ⟨F, rfl⟩
    exact IsHomogeneous.map F.2 _
  · rw [F.as_sum]
    refine sum_mem fun d hd => ?_
    have := Submodule.smul_mem _ (F.coeff d) (Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun F : HomogeneousFormsOfFamily Φ e => map (evR Φ y) F.1)
      ⟨monomial d 1, isHomogeneous_monomial _ (by_contra fun c => mem_support_iff.1 hd (IsHomogeneous.coeff_eq_zero hF c))⟩))
    simpa [smul_monomial] using this

theorem rank_eq {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (N : Submodule ℂ U)
    (f : U →ₗ[ℂ] V) (k : U →ₗ[ℂ] W) (h : ∀ x ∈ N, f x = 0 ↔ k x = 0) : Module.finrank ℂ (N.map k) = Module.finrank ℂ (N.map f) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, ← (LinearMap.quotKerEquivRange _).finrank_eq, ← (LinearMap.quotKerEquivRange _).finrank_eq,
    show LinearMap.ker (f.domRestrict N) = LinearMap.ker (k.domRestrict N) from Submodule.ext fun x => h x x.2]

theorem loc [Fact l.Prime] (hD : DimRow) (hP : SpanRow) (hS : Std Φ Z c) (h : Φ.Fam l) (r : ℕ) {z} (hz : z ∈ Φ.T) :
    ∃ (Δ : Φ.Reg) (d : ℕ) (k : Fin d → HomogeneousFormsOfFamily Φ (2 ^ r)) (b : HomogeneousFormsOfFamily Φ (2 ^ r) → Fin d → Φ.Reg), Δ.1 z ≠ 0 ∧ ∀ y ∈ Φ.T,
      (∀ a : Fin d → ℂ, frm Φ y (∑ j, a j • map (evR Φ y) (k j).1) = 0 → ∀ j, Δ.1 y * a j = 0) ∧
      ∀ F, frm Φ y (map (evR Φ y) (formCombination₂ Δ F (b F) k).1) = 0 := by
  obtain ⟨c₀, r₀, h0⟩ := h.zero
  choose w hw using h.wr
  let W : Fin g → Φ.ι → MP Φ.ι Φ.Reg := fun k j => ∑ i, ∑ p, C (r₀ i * w k j i p) * (X p.1 * X p.2)
  let J : (Fin n → ℂ) → MP Φ.ι ℂ →ₗ[ℂ] List (Fin g) → ℂ := fun y => LinearMap.pi fun L =>
    (aeval fun i => Φ.θ i y 0).toLinearMap ∘ₗ DL (fun k j => map (evR Φ y) (W k j)) L
  have a : ∀ y ∈ Φ.T, ∀ F ∈ homogeneousSubmodule Φ.ι ℂ (2 ^ r), fL Φ y F = 0 ↔ J y F = 0 := fun y hy F hF => by
    rw [_root_.funext_iff, _root_.funext_iff]
    refine jet_iff (θ := fun i => Φ.θ i y) (fun i v => (Q.function_is_analytic h hy i v).differentiableAt) (fun i => (r₀ i).1 y) (by simpa only [(h0 y hy).1] using (h0 y hy).2) _
      (fun k j => IsHomogeneous.map (.sum _ _ _ fun i _ => .sum _ _ _ fun p _ =>
        ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).C_mul _) _) (fun k j v => ?_) hF
    simp only [hw k j _ y hy, W, map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum, mul_assoc]
    rfl
  obtain ⟨lam, b⟩ : ∃ lam : HomogeneousFormsOfFamily Φ (2 ^ r) → List (Fin g) → Φ.Reg, ∀ (y : Φ.T) F, evR Φ y ∘ lam F = J y (map (evR Φ y) F.1) := by
    refine ⟨fun F L => eval c₀ (DL W L F.1), fun y F => _root_.funext fun L => ?_⟩
    change _ = eval _ (DL _ L _)
    rw [← map_iteratedDerivation, Function.comp, map_eval, _root_.funext (h0 y y.2).1]
    rfl
  obtain ⟨Δ, k, b', n0, H⟩ := loc_abs (fun y : Φ.T => evR Φ y) lam (d := (16 * 2 ^ r) ^ g) (by positivity)
    (fun y => by
      beta_reduce
      rw [_root_.funext (b y), Set.range_comp' (J y), ← Submodule.map_span, span_hom, rank_eq _ _ _ (a y y.2), ← hD _ _ _ Φ Z c l hS h y y.2 _ (by positivity),
        hP _ _ _ Φ Z c l hS h y y.2, ← Submodule.span_eq (Submodule.map _ _)]
      rfl) ⟨z, hz⟩
  simp only [b] at H
  refine ⟨Δ * Δ, _, k, fun F j => Δ * b' F j, mul_ne_zero n0 n0, fun y hy => ?_⟩
  by_cases n : evR Φ y Δ = 0
  · refine ⟨fun a _ j => mul_eq_zero_of_left (mul_eq_zero_of_left n _) _, fun F => ?_⟩
    simp only [formCombination₂, map_sub, map_sum, map_mul, map_C, n, map_zero, zero_mul, ← formEvalLinear_apply, Finset.sum_const_zero, sub_self]
  obtain ⟨H1, H2⟩ := H ⟨y, hy⟩ n
  refine ⟨fun t ht j => mul_eq_zero_of_right _ (Fintype.linearIndependent_iff.1 H1 t ?_ j), fun F => (a y hy _ (IsHomogeneous.map (formCombination₂ _ F _ k).2 _)).2 ?_⟩
  · simpa only [map_sum, map_smul] using (a y hy _ (sum_mem fun j _ => Submodule.smul_mem _ _ (IsHomogeneous.map (k j).2 _))).1 ht
  · simp only [formCombination₂, map_sub, map_sum, map_mul, map_C, mul_assoc]
    simp only [C_mul', map_smul, ← Finset.smul_sum, H2 F, sub_self]
end H
open H MvPolynomial

theorem relRow_of (hD : DimRow) (hP : SpanRow) : RelRow := by
  intro K₀ n g Φ Z c l _ s h z hz r F hF f0
  obtain ⟨Δ, d, k, b, n0, H⟩ := loc hD hP s h r hz
  set N := Submodule.span (M := MP Φ.ι ℂ) ℂ _
  have le : N ≤ LinearMap.ker (fL Φ z) := Submodule.span_le.2 (by rintro _ ⟨G, rfl, -, h⟩; exact (h z hz).2)
  have : homogeneousSubmodule Φ.ι ℂ (2 ^ r) ≤ N ⊔ Submodule.span ℂ (Set.range fun j => map (evR Φ z) (k j).1) := by
    rw [← span_hom z, Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    refine (Submodule.smul_mem_iff _ n0).1 (Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨fun y => map (evR Φ y) (formCombination₂ Δ G (b G) k).1, rfl,
      fun d => ?_, fun y hy => ⟨IsHomogeneous.map (formCombination₂ _ G _ k).2 _, (H y hy).2 G⟩⟩, ∑ j, (b G j).1 z • _,
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩)
    · simp only [coeff_map]
      exact ((formCombination₂ Δ G (b G) k).1.coeff d).2
    · simp [smul_eq_C_mul, evR, formCombination₂]
  obtain ⟨x, hx, _, hy, rfl⟩ := Submodule.mem_sup.1 (this hF)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  rw [← formEvalLinear_apply, map_add, show fL Φ z x = 0 from le hx, zero_add] at f0
  simpa [fun j => (mul_eq_zero.1 ((H z hz).1 a f0 j)).resolve_left n0] using hx

end MumfordTateTateForms.LG.LevelRing
