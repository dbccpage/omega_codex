import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import Gln.GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels

open Complex MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory Automorphic
open scoped Classical

noncomputable section
namespace GeneralLinearForms.B
namespace InducedProductMeanZero

theorem nat {W : Flow} {d : ℕ} {f : W → ℂ} (h : IsChar d f) : ∃ r : ℕ, ∫ g : W.ker, f g ∂haar W = r := by
  obtain ⟨ρ, c, -, e⟩ := h
  simp only [← e]
  exact ⟨_, integral_trace_eq_finrank ⟨ρ.comp W.ker.subtype, c.comp continuous_subtype_val⟩⟩

theorem small {W : Flow} {n m : ℕ} {φ : W → ℂ} (h : IsChar n φ) {χ ψ : W → ℂ} (hχ : χ ∈ Irr W) {τ : ℝ} (hψ : IsChar m ψ)
    (e : ∀ z, ψ z = χ z * exp (τ * W.pos z * I)) : n < m → ∫ g : W.ker, (φ * ψ) g ∂haar W = 0 := by
  refine Curve.char_induction (P := fun n φ => n < m → ∫ g : W.ker, (φ * ψ) g ∂haar W = 0) h (by simp) (fun a b h k l => ?_) fun ρ c u s l => ?_
  · simp only [add_mul, Pi.add_apply]
    rw [integral_add (integrable_haar ((a.mul hψ).continuous.comp' continuous_subtype_val)) (integrable_haar ((b.mul hψ).continuous.comp' continuous_subtype_val)),
      h (by omega), k (by omega), add_zero]
  · obtain ⟨ω, hω, σ, f⟩ := Motives.Conductors.exists_twist ρ c u 0 s
    refine .trans ?_ ((Irr.orthonormal hω (Irr.star hχ)).trans (ite_eq_right fun o => l.ne ?_))
    · congr 1; ext g; simp [e, f, W.mem_ker.1 g.2]
    · have a := f 1
      have b := hψ.map_one.symm.trans (e 1)
      simp [W.mem_ker.1 W.ker.one_mem, o] at a b
      rw [← b] at a
      simp at a
      exact_mod_cast a

end InducedProductMeanZero
open InducedProductMeanZero

theorem noPoleLargerDimension_holds : NoPoleLargerDimension := by
  intro L _ Θ Z N K _ _ Λ n m φ ρ hφ ⟨h0, h1⟩ l
  have o : IsOpen (Λ.group : Set Z) := Λ.2
  have := Curve.finite_cosets o
  let := Fintype.ofFinite (Z ⧸ Λ.group)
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
  have hψ : IsChar m fun u : W => (ρ u).val.trace := isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous_toFun, fun _ => rfl⟩
  have hr : IsChar n fun u : W => φ u.1 := hφ.comp Λ.group.subtype continuous_subtype_val
  obtain ⟨χ, hχ, τ, e⟩ := Motives.Conductors.exists_twist (Z := W) ((Matrix.unitaryGroup (Fin m) ℂ).subtype.comp ρ.toMonoidHom)
    (continuous_subtype_val.comp ρ.continuous_toFun) (fun z => congrArg Subtype.val (ρ.map_inv z)) ⟨0, h0⟩ h1
  refine .trans ?_ (R (hr.mul hψ) (small hr hχ hψ e l))
  congr 1; ext g
  rw [Curve.ind_eq, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans (Curve.ind_eq _).symm
  unfold Curve.extend; split_ifs
  exacts [congrArg (· * _) (by simpa using (hφ.map_conj g c.out⁻¹).symm), mul_zero _]

end GeneralLinearForms.B
