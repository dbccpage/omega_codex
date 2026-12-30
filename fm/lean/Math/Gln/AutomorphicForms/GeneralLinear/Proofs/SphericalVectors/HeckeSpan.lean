import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimePowerMeans.HeckeOrbits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslateSpanParametersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mul_ev (u : Pl k) (z : Ad k) (t : u.adicCompletion k) : z * ev u t = ev u (pv u z * t) := by
  refine Prod.ext (mul_zero _) (RestrictedProduct.ext _ _ fun w => ?_)
  by_cases h : w = u
  · subst h
    change z.2 w * RestrictedProduct.single _ w t w = RestrictedProduct.single _ w (z.2 w * t) w
    rw [RestrictedProduct.single_eq_same, RestrictedProduct.single_eq_same]
  · change z.2 w * RestrictedProduct.single _ u t w = RestrictedProduct.single _ u (z.2 u * t) w
    rw [RestrictedProduct.single_eq_of_ne _ _ h, RestrictedProduct.single_eq_of_ne _ _ h, mul_zero]

theorem ev_zero (u : Pl k) : ev u 0 = 0 := Prod.ext rfl (RestrictedProduct.single_zero ..)

theorem finitePlace_embedding_val (u : Pl k) (x : GL (Fin n) (u.adicCompletion k)) : (finitePlaceEmbedding u x : G k n).val = 1 + (x.val - 1).map (ev u) := rfl

theorem comm (u : Pl k) {y : G k n} (hy : gv u y = 1) (x : GL (Fin n) (u.adicCompletion k)) : y * finitePlaceEmbedding u x = finitePlaceEmbedding u x * y := by
  have e : ∀ a c, pv u (y.val a c) = (1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a c := fun a c => by
    have := congrArg (fun g : GL (Fin n) (u.adicCompletion k) => g.val a c) hy
    exact this
  have h1 : y.val * (x.val - 1).map (ev u) = (x.val - 1).map (ev u) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, mul_ev, e]
    rw [Finset.sum_eq_single a (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_mul, ev_zero]) (fun h => absurd (Finset.mem_univ a) h),
      Matrix.one_apply_eq, one_mul]
  have h2 : (x.val - 1).map (ev u) * y.val = (x.val - 1).map (ev u) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, mul_comm _ (y.val _ _), mul_ev, e]
    rw [Finset.sum_eq_single b (fun j _ hj => by rw [Matrix.one_apply_ne hj, zero_mul, ev_zero]) (fun h => absurd (Finset.mem_univ b) h),
      Matrix.one_apply_eq, one_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, finitePlace_embedding_val, mul_add, add_mul, h1, h2, mul_one, one_mul]

theorem localComponent_eq_one_of_notMem₂ {S : Finset (Pl k)} {y : G k n} (hy : IsTrivialOffPlaces S y) {u : Pl k} (hu : u ∉ S) : gv u y = 1 := hy.2 u (by simpa using hu)

theorem invariant_of_mem_span {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (hψ : ψ ∈ spn S φ) {u : Pl k} (hu : u ∉ S) (x : GL (Fin n) (u.adicCompletion k))
    (hx : ∀ g, φ (g * finitePlaceEmbedding u x) = φ g) : ∀ g, ψ (g * finitePlaceEmbedding u x) = ψ g := by
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨y, hy, rfl⟩ := h
    intro g
    change φ (g * finitePlaceEmbedding u x * y) = φ (g * y)
    rw [mul_assoc, ← comm u (localComponent_eq_one_of_notMem₂ hy hu) x, ← mul_assoc, hx]
  | zero => intro g; rfl
  | add a b _ _ ha hb => intro g; rw [Pi.add_apply, Pi.add_apply, ha, hb]
  | smul c a _ ha => intro g; rw [Pi.smul_apply, Pi.smul_apply, ha]

theorem hecke_eigen_of_mem_span {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (hψ : ψ ∈ spn S φ) {u : Pl k} (hu : u ∉ S) (t : GL (Fin n) (u.adicCompletion k))
    (hl : IsLinearMap ℂ (hecke u t : (G k n → ℂ) → G k n → ℂ)) (c : ℂ)
    (hx : ∀ g, hecke u t φ g = c * φ g) : ∀ g, hecke u t ψ g = c * ψ g := by
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨y, hy, rfl⟩ := h
    intro g
    rw [← hx (g * y)]
    unfold hecke
    refine finsum_congr fun h => finsum_congr fun _ => ?_
    change φ (g * finitePlaceEmbedding u h.out * y) = φ (g * y * finitePlaceEmbedding u h.out)
    rw [mul_assoc, ← comm u (localComponent_eq_one_of_notMem₂ hy hu), ← mul_assoc]
  | zero => intro g; have := (hl.mk' _).map_zero; rw [IsLinearMap.mk'_apply] at this; rw [this]; simp
  | add a b _ _ ha hb => intro g; rw [hl.map_add, Pi.add_apply, Pi.add_apply, ha, hb, mul_add]
  | smul d a _ ha => intro g; rw [hl.map_smul, Pi.smul_apply, Pi.smul_apply, ha, smul_eq_mul, smul_eq_mul]; ring

theorem main : SymmetricFunctions.St_cos → TranslateSpanKeepsParameters := by
  intro hc k _ _ n S φ ψ hψ u hu
  refine ⟨fun a ha => ⟨ha.1, fun x hx => invariant_of_mem_span hψ hu x (ha.2.1 x hx), fun ϖ hϖ i hi =>
    hecke_eigen_of_mem_span hψ hu _ (GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits.main hc k u n i ϖ hϖ hi) _ (ha.2.2 ϖ hϖ i hi)⟩, fun ε hε v hv x hx hxe => ?_⟩
  obtain rfl : v = u := by simpa using hv
  exact invariant_of_mem_span hψ hu x (hε v hv x hx hxe)

end GeneralLinearForms.Proofs₂.TranslateSpanParametersProof
