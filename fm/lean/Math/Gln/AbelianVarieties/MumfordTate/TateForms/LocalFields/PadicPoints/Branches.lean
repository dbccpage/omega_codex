import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.NumberFieldValues
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.BranchHomomorphisms
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.SeparatedRoots
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.IntegralRoots

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}
theorem norm_le_one_of_isIntegral₂ (X : Tow Φ K N) (φ' : X.S →+* ℂ_[p]) {R : Subring (BaseFunction Φ)} (hR : R ≤ X.S)
    (hb : ∀ g (hg : g ∈ R), ‖φ' ⟨g, hR hg⟩‖ ≤ 1) (x : X.S) (hx : IsIntegral R x.1) : ‖φ' x‖ ≤ 1 := by
  obtain ⟨Q, hm, hQ⟩ := hx
  let ι := Subring.inclusion hR
  refine norm_root_le_one_of_monic₃ (Q.map (φ'.comp ι)) (hm.map _) (fun i => by rw [Polynomial.coeff_map]; exact hb _ (Q.coeff i).2) ?_
  rw [Polynomial.eval_map, ← Polynomial.hom_eval₂]
  have hc : X.S.subtype.comp ι = algebraMap R (BaseFunction Φ) := RingHom.ext fun _ => rfl
  have e2 : X.S.subtype (Polynomial.eval₂ ι x Q) = 0 := by rw [Polynomial.hom_eval₂, hc]; exact hQ
  rw [show Polynomial.eval₂ ι x Q = 0 from Subtype.ext e2, map_zero]
theorem norm_le_one_of_relatedPadicPoints (h : Std Φ K l) (X : Tow Φ K N) {φ φ' : X.S →+* ℂ_[p]} (i : ∀ f, ‖φ f‖ ≤ 1) (e : RelatedPadicPoints X φ φ') (f) : ‖φ' f‖ ≤ 1 := by
  have hS : ∀ g : X.S, g.1 ∈ Pol Φ K → ‖φ' g‖ ≤ 1 := fun g hg => by rw [e g hg]; exact i g
  have unit : ∀ u v : X.S, u.1 ∈ Pol Φ K → u * v = 1 → ‖φ' v‖ ≤ 1 := fun u v hu huv => by
    have h1 : ‖φ u‖ = 1 := unit_norm φ i (IsUnit.of_mul_eq_one v huv)
    have h2 := congrArg (‖φ' ·‖) huv
    simp only [map_mul, norm_mul, map_one, norm_one, e u hu, h1, one_mul] at h2
    exact h2.le
  let A : Subring (BaseFunction Φ) := ((AnalyticFunctionsDef1 p).comap φ').map X.S.subtype
  have mem : ∀ g : X.S, ‖φ' g‖ ≤ 1 → g.1 ∈ A := fun g hg => ⟨g, hg, rfl⟩
  have hP : Pol Φ K ≤ A := fun g hg => mem ⟨g, X.le (pol_le hg)⟩ (hS _ hg)
  have hbd : (bd Φ)⁻¹ ∈ A := mem ⟨_, X.le inv_mem_regularFunctions⟩
    (unit ⟨_, X.le (pol_le (bd_mem h))⟩ _ (bd_mem h) (Subtype.ext (by have := congrArg Subtype.val (bd_unit (K := K) h); exact this)))
  have hb0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  have hbP : cst Φ (Φ.b : ℂ) ∈ Pol Φ K := by rw [map_natCast]; exact natCast_mem _ _
  have hbi : cst Φ (Φ.b : ℂ)⁻¹ ∈ A := mem ⟨_, X.le bi_mem⟩ (unit ⟨_, X.le (pol_le hbP)⟩ _ hbP (Subtype.ext (by
    show cst Φ _ * cst Φ _ = 1
    rw [← map_mul, mul_inv_cancel₀ hb0, map_one])))
  obtain ⟨k, C, B, w, hmon, e0, -⟩ := a_root h
  have hka : ‖φ' ⟨_, X.le (pow_mul_mem_regularRing k)⟩‖ ≤ 1 :=
    norm_le_one_of_isIntegral₂ X φ' (R := Pol Φ K) (fun x hx => X.le (pol_le hx)) (fun g hg => hS ⟨g, _⟩ hg) _ ⟨B, hmon, e0⟩
  have ha : (fun τ => Φ.a τ : BaseFunction Φ) ∈ A := by
    rw [MumfordTateTateForms.LG.a_eq h.fam k]; exact A.mul_mem (A.pow_mem hbi k) (mem ⟨_, X.le (pow_mul_mem_regularRing k)⟩ hka)
  have hreg : RegK Φ K ≤ A := reg_le hP ha hbd hbi
  refine norm_le_one_of_isIntegral₂ X φ' (R := RegK Φ K) X.le (fun g hg => ?_) f (X.int f.1 f.2)
  obtain ⟨g', hg', e'⟩ := hreg hg
  have : (⟨g, X.le hg⟩ : X.S) = g' := Subtype.ext e'.symm
  rw [this]; exact hg'
theorem exists_separated_branches (h : Std Φ K l) (X : Tow Φ K N) {δ : ℕ} (b : Bas Φ K δ) {io} {φ : X.S →+* ℂ_[p]} (c : ExtendsOnConstants X io φ) (i : ∀ f, ‖φ f‖ ≤ 1) :
    ∃ (ψ : Fin δ → X.S →+* ℂ_[p]) (i₀ : Fin δ), (i₀ : ℕ) = 0 ∧ ψ i₀ = φ ∧ ∀ i, RelatedPadicPoints X φ (ψ i) ∧ ExtendsOnConstants X io (ψ i) ∧
      ∀ i' ≠ i, ‖ψ i ⟨_, X.le a_mem⟩ - ψ i' ⟨_, X.le a_mem⟩‖ = 1 := by
  obtain ⟨k, C, B, w, m, e0, e1⟩ := a_root h
  obtain ⟨P, pm, pd, p0, dv, hr⟩ := exists_branch_ringHom_of_root h X b c i k B e0
  let ι : Pol Φ K →+* X.S := Subring.inclusion fun x hx => X.le (pol_le hx)
  let Q := (B.map ι).comp (Polynomial.C ((Φ.b : X.S) ^ k) * Polynomial.X)
  have eQ : ∀ ψ, RelatedPadicPoints X φ ψ → (B.map (φ.comp ι)).comp (Polynomial.C ((Φ.b : ℂ_[p]) ^ k) * Polynomial.X) = Q.map ψ := fun ψ v => by
    rw [Polynomial.map_comp, Polynomial.map_map, show ψ.comp ι = φ.comp ι from RingHom.ext fun x => v _ x.2]; simp
  have u : IsUnit (Q.derivative.eval ⟨_, X.le a_mem⟩) := by
    have a : ((w * B.derivative).map ι).eval ((Φ.b : X.S) ^ k * ⟨_, X.le a_mem⟩) = ⟨_, X.le (pol_le (bd_mem h))⟩ ^ C := by
      rw [Polynomial.eval_map]; exact Subtype.ext ((Polynomial.hom_eval₂ _ _ X.S.subtype _).trans e1)
    have d : IsUnit (⟨_, X.le (pol_le (bd_mem h))⟩ : X.S) := .of_mul_eq_one ⟨_, X.le inv_mem_regularFunctions⟩ (Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ)))
    have b' : IsUnit (Φ.b : X.S) := .of_mul_eq_one ⟨_, X.le bi_mem⟩ (Subtype.ext (funext fun τ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 h.fam.b_dvd.2.1)))
    rw [Polynomial.map_mul, Polynomial.eval_mul] at a
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.derivative_map]
    exact IsUnit.mul (by rw [Polynomial.derivative_C_mul_X, Polynomial.eval_C]; exact b'.pow k) (by simpa using isUnit_of_mul_isUnit_right (a ▸ d.pow C))
  obtain ⟨α, i₀, z, a₀, a⟩ := exists_enumeration_separated_roots (AnalyticFunctionsDef1 p) (fun _ => Iff.rfl) pm pd dv (fun j => by rw [eQ φ fun _ _ => rfl, Polynomial.coeff_map]; exact i _) (fun α hα => by
    obtain ⟨ψ, rfl, v, -⟩ := hr α hα
    exact ⟨norm_le_one_of_relatedPadicPoints h X i v _, by rw [eQ ψ v, Polynomial.derivative_map, Polynomial.eval_map_apply]; exact unit_norm ψ (norm_le_one_of_relatedPadicPoints h X i v) u⟩) p0
  have : ∀ j, ∃ ψ : X.S →+* ℂ_[p], (j = i₀ → ψ = φ) ∧ ψ ⟨_, X.le a_mem⟩ = α j ∧ RelatedPadicPoints X φ ψ ∧ ExtendsOnConstants X io ψ := fun j => (em (j = i₀)).elim
    (fun e => ⟨φ, fun _ => rfl, e ▸ a₀.symm, fun _ _ => rfl, c⟩) fun e => (hr _ (a j).1).imp fun _ k => ⟨fun q => (e q).elim, k⟩
  choose ψ q₁ q₂ q₃ using this
  exact ⟨ψ, i₀, z, q₁ _ rfl, fun j => ⟨(q₃ j).1, (q₃ j).2, fun j' n => by rw [q₂, q₂]; exact (a j).2 j' n⟩⟩
end MumfordTateTateForms.LU
