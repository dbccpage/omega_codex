import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NoPoleInduced
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NoPole

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}
  [Fintype (Z ⧸ Λ.group)]
open Automorphic B.InducedProductMeanZero

theorem pole_flow {W : GaussianFoundations.Flow} {r m : ℕ} (ρ : Param W r) (φ : C(W, ℂ)) {ψ : W → ℂ} (s : Schur ρ) (e : ∀ u, φ u = (ρ u).val.trace) (hψ : IsChar m ψ) :
    m ≤ r → ∫ g : W.ker, (ψ * (φ : W → ℂ)) g ∂haar W ≠ 0 → ∃ t : ℝ, ∀ u, φ u = conj (ψ u) * exp (t * W.pos u * I) := by
  have hφ : IsChar r (φ : W → ℂ) := isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous_toFun, fun g => (e g).symm⟩
  obtain ⟨χ, hχ, τ, t⟩ := Motives.Conductors.exists_twist (Z := W) ((Matrix.unitaryGroup (Fin r) ℂ).subtype.comp ρ.toMonoidHom)
    (continuous_subtype_val.comp ρ.continuous_toFun) (fun z => congrArg Subtype.val (ρ.map_inv z)) ⟨0, s.1⟩ s.2
  have sm {d} {f : W → ℂ} (h : IsChar d f) := small h hχ hφ fun z => (e z).trans (t z)
  have z {f : W → ℂ} (h : IsChar 0 f) : f = 0 := funext fun u => by simpa using h.norm_le u
  refine Curve.char_induction (P := fun d (f : W → ℂ) => d ≤ r → ∫ g : W.ker, (f * (φ : W → ℂ)) g ∂haar W ≠ 0 → ∃ t : ℝ, ∀ u : W, φ u = conj (f u) * exp (t * W.pos u * I))
    hψ (by simp) (fun {d d' f g} a b h k l n => ?_) (fun σ c u s' _ n => ?_)
  · rcases d.eq_zero_or_pos with rfl | p
    · simp only [z a, zero_add] at l n ⊢; exact k l n
    rcases d'.eq_zero_or_pos with rfl | p'
    · simp only [z b, add_zero] at l n ⊢; exact h l n
    simp only [add_mul, Pi.add_apply] at n
    rw [integral_add (integrable_haar ((a.mul hφ).continuous.comp' continuous_subtype_val)) (integrable_haar ((b.mul hφ).continuous.comp' continuous_subtype_val)),
      sm a (by omega), sm b (by omega), add_zero] at n
    exact (n rfl).elim
  · exact B.irreducible_product_nonzero_mean W _ _ φ ⟨_, c.matrix_trace⟩ ⟨ρ, s, e⟩ ⟨⟨σ.codRestrict _ fun g => Matrix.mem_unitaryGroup_iff.2 (by rw [← u, ← map_mul, mul_inv_cancel, map_one]), c.subtype_mk _⟩,
      ⟨Nat.succ_pos _, s'⟩, fun _ => rfl⟩ (by rw [mul_comm]; exact n)

theorem s_pole : St_pole Λ := by
  intro r m ρ φ ψ s e l hψ ne
  have o : IsOpen (Λ.group : Set Z) := Λ.2
  let W := FormsAsCovers.Close.flow Λ
  have R : ∀ {d} {f : W → ℂ}, IsChar d f → ∫ g : W.ker, f g ∂haar W = 0 → ∫ g : Z.ker, ind (H := Λ.group) f g.1 ∂haar Z = 0 := fun h => by
    refine Curve.char_induction (P := fun _ (f : W → ℂ) => ∫ g : W.ker, f g ∂haar W = 0 → ∫ g : Z.ker, ind (H := Λ.group) f g.1 ∂haar Z = 0) h
      (fun _ => (congrArg (fun f : Z → ℂ => ∫ g : Z.ker, f g ∂haar Z) (Curve.indMap (H := Λ.group)).map_zero).trans (by simp))
      (fun {_ _ f g} a b h k l => ?_) fun ρ c u s l => ?_
    · obtain ⟨r, hr⟩ := nat a
      obtain ⟨s, hs⟩ := nat b
      simp only [Pi.add_apply] at l
      rw [integral_add (integrable_haar (a.continuous.comp' continuous_subtype_val)) (integrable_haar (b.continuous.comp' continuous_subtype_val)), hr, hs,
        ← Nat.cast_add, Nat.cast_eq_zero, add_eq_zero] at l
      have i : ∀ {d} {f : W → ℂ}, IsChar d f → Integrable (fun g : Z.ker => ind (H := Λ.group) f g.1) (haar Z) := fun a =>
        integrable_haar ((Local.inducedContinuousMap o ⟨_, a.continuous⟩).continuous.comp continuous_subtype_val)
      simp only [show ind (H := Λ.group) (f + g) = ind (H := Λ.group) f + ind (H := Λ.group) g from Curve.indMap.map_add _ _, Pi.add_apply]
      rw [integral_add (i a) (i b), h (by simp [hr, l]), k (by simp [hs, l]), add_zero]
    · obtain ⟨σ, τ, -, e, f⟩ := Curve.exists_untwisted o ρ c u s
      by_contra q
      have f := f fun z => q (.trans (by congr 1; ext g; exact (e g).trans (by simp [Z.mem_ker.1 g.2])) z)
      replace l := (integral_congr_ae (.of_forall fun g : W.ker => (f g.1).trans
        (congrArg (fun x : ℝ => _ * exp (τ * x * I)) (show Z.pos g.1.1 = 0 from W.mem_ker.1 g.2)))).symm.trans l
      simp at l
      norm_cast at l
  refine pole_flow (W := W) ρ φ s e hψ l fun n => ne ?_
  rw [mul_comm]; exact R (hψ.mul (isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous_toFun, fun g => (e g).symm⟩)) n

end GeneralLinearForms.RankTwo
