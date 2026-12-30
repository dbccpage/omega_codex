import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.InvertiblePart
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs

section lin
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem inf_gE (T : Module.End ℂ V) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hst : ∀ v ∈ W, T v ∈ W) (P : Set ℂ) :
    W ⊓ (⨆ a ∈ P, T.maxGenEigenspace a) =
      Submodule.span ℂ {v | v ∈ W ∧ ∃ a ∈ P, ∃ k : ℕ, ((T - a • 1) ^ k) v = 0} := by
  have hle : ∀ Q : Set ℂ, Submodule.span ℂ {v | v ∈ W ∧ ∃ a ∈ Q, ∃ k : ℕ, ((T - a • 1) ^ k) v = 0} ≤
      W ⊓ (⨆ a ∈ Q, T.maxGenEigenspace a) := fun Q => Submodule.span_le.2 fun v ⟨hv, a, ha, hk⟩ =>
    ⟨hv, Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ((Module.End.mem_maxGenEigenspace _ _ _).2 hk))⟩
  refine le_antisymm ?_ (hle P)
  rintro v ⟨hv, hvP⟩
  set Sa := Submodule.span ℂ {v | v ∈ W ∧ ∃ a ∈ P, ∃ k : ℕ, ((T - a • 1) ^ k) v = 0}
  set Sn := Submodule.span ℂ {v | v ∈ W ∧ ∃ a ∈ Pᶜ, ∃ k : ℕ, ((T - a • 1) ^ k) v = 0}
  let T' : Module.End ℂ W := T.restrict hst
  have hpow : ∀ (a : ℂ) (k : ℕ) (u : W), (((T' - a • 1) ^ k) u : V) = ((T - a • 1) ^ k) (u : V) := by
    intro a k
    induction k with
    | zero => intro u; rfl
    | succ k ih => intro u; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  have hall : ∀ u : W, (u : V) ∈ Sa ⊔ Sn := by
    intro u
    have hu : u ∈ ⨆ a, T'.maxGenEigenspace a := by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    induction hu using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mem a u hu =>
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu
      have h0 : ((T - a • 1) ^ k) (u : V) = 0 := by rw [← hpow, hk]; rfl
      by_cases ha : a ∈ P
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u.2, a, ha, k, h0⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u.2, a, ha, k, h0⟩)
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hall ⟨v, hv⟩)
  have hd := (Module.End.independent_maxGenEigenspace T).disjoint_biSup_biSup (s := P) (t := Pᶜ) disjoint_compl_right
  have hy0 : y = 0 := Submodule.disjoint_def.1 hd y
    (by simpa using sub_mem hvP (hle P hx).2) (hle _ hy).2
  rw [hy0, add_zero]; exact hx

theorem gen_range [FiniteDimensional ℂ V] (T : Module.End ℂ V) {a : ℂ} (ha : a ≠ 0) {v : V}
    (hv : v ∈ T.maxGenEigenspace a) (k : ℕ) : ∃ u, (T ^ k) u = v := by
  have hG : ∀ u ∈ T.maxGenEigenspace a, T u ∈ T.maxGenEigenspace a :=
    fun u hu => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) a hu
  have hinj : Function.Injective (T.restrict hG) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : (u : V) ∈ T.maxGenEigenspace 0 :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using congrArg Subtype.val hu⟩
    exact Subtype.ext (Submodule.disjoint_def.1 (Module.End.disjoint_genEigenspace T ha ⊤ ⊤) _ u.2 h0)
  suffices h : ∃ u ∈ T.maxGenEigenspace a, (T ^ k) u = v from h.imp fun _ h => h.2
  induction k generalizing v with
  | zero => exact ⟨v, hv, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, rfl⟩ := ih hv
    obtain ⟨u', hu'⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨u, hu⟩
    refine ⟨u', u'.2, ?_⟩
    rw [pow_succ, Module.End.mul_apply, show T u' = u from congrArg Subtype.val hu']

theorem iter_eq (φ : V →ₗ[ℂ] V') (T : Module.End ℂ V) (W : Submodule ℂ V) (hst : ∀ v ∈ W, T v ∈ W) (Z : V' → V')
    (hZ : ∀ w ∈ W, φ (T w) = Z (φ w)) (a : ℂ) (k : ℕ) :
    ∀ w ∈ W, φ (((T - a • 1) ^ k) w) = (fun u => Z u - a • u)^[k] (φ w) := by
  induction k with
  | zero => intro w _; rfl
  | succ k ih =>
    intro w hw
    rw [pow_succ, Module.End.mul_apply, show (T - a • 1) w = T w - a • w from rfl,
      ih _ (W.sub_mem (hst w hw) (W.smul_mem a hw)), Function.iterate_succ_apply]
    congr 1
    show φ (T w - a • w) = _
    rw [map_sub, map_smul, hZ w hw]

end lin

section sel
open ArtinGaloisProofs.f42
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def ValuationSelectedSpan (σ : LocalCorrespondence.Irr x (m + 1)) (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (val' : ℂ → ℝ) (v0 : ℝ) : Submodule ℂ σ.V :=
  Submodule.span ℂ {v | v ∈ InvertiblePartEigenspace σ m c ϖ χ ∧ ∃ cz, val' cz = v0 ∧ GEv (centralBlockOperator σ m ϖ) cz v}

theorem map_eigenspaces_eq_valuationSelectedSpan (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (φ : V →ₗ[ℂ] σ.V) (hφ : Function.Injective φ) (W : Submodule ℂ V)
    (hW : W.map φ = TwistedFixedSubmodule σ c ϖ χ) (T : Module.End ℂ V) (hT : ∀ w ∈ W, φ (T w) = centralBlockOperator σ m ϖ (φ w))
    (val' : ℂ → ℝ) (v0 : ℝ) (P : Set ℂ) (h0 : (0 : ℂ) ∉ P) (hP : ∀ a : ℂ, a ≠ 0 → (a ∈ P ↔ val' a = v0)) :
    (W ⊓ ⨆ a ∈ P, T.maxGenEigenspace a).map φ = ValuationSelectedSpan σ c ϖ χ val' v0 := by
  have hst : ∀ v ∈ W, T v ∈ W := fun v hv => by
    have : φ (T v) ∈ W.map φ := by
      rw [hW, hT v hv]
      exact centralBlockOperator_mem_eigenspace hχ hc (show φ v ∈ TwistedFixedSubmodule σ c ϖ χ from hW ▸ Submodule.mem_map_of_mem hv)
    obtain ⟨w, hw, e⟩ := this
    rwa [← hφ e]
  haveI := finiteDimensional_twistedFixedSubmodule (σ := σ) hχ hc
  haveI : FiniteDimensional ℂ (W.map φ) := by rw [hW]; infer_instance
  haveI : FiniteDimensional ℂ W := LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective φ hφ W).symm
  rw [inf_gE T W hst P, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, ⟨hw, a, ha, k, hk⟩, rfl⟩
    have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
    refine Submodule.subset_span ⟨⟨show φ w ∈ TwistedFixedSubmodule σ c ϖ χ from hW ▸ Submodule.mem_map_of_mem hw, fun j => ?_⟩,
      a, (hP a ha0).1 ha, k, by rw [← iter_eq φ T W hst _ hT a k w hw, hk, map_zero]⟩
    have hg : (⟨w, hw⟩ : W) ∈ Module.End.maxGenEigenspace (T.restrict hst) a := by
      refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, Subtype.ext ?_⟩
      have : ∀ (k : ℕ) (u : W), ((((T.restrict hst : Module.End ℂ W) - a • 1) ^ k) u : V) = ((T - a • 1) ^ k) (u : V) := by
        intro k
        induction k with
        | zero => intro u; rfl
        | succ k ih => intro u; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
      rw [this, hk]; rfl
    obtain ⟨u, hu⟩ := gen_range (T.restrict hst : Module.End ℂ W) ha0 hg j
    refine ⟨φ u, show φ u ∈ TwistedFixedSubmodule σ c ϖ χ from hW ▸ Submodule.mem_map_of_mem u.2, ?_⟩
    have hp : ∀ (j : ℕ) (u : W), φ ((((T.restrict hst : Module.End ℂ W) ^ j) u : W) : V) = (centralBlockOperator σ m ϖ)^[j] (φ u) := by
      intro j
      induction j with
      | zero => intro u; rfl
      | succ j ih =>
        intro u
        rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply]
        exact congrArg _ (hT u u.2)
    rw [← hp, hu]
  · rintro v ⟨hv, cz, hcz, hg⟩
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hne : cz ≠ 0 := fun e => hv0 (eq_zero_of_genEigenvector_centralBlockOperator_zero hχ hc (v := v) hv (e ▸ hg))
    obtain ⟨w, hw, rfl⟩ : v ∈ W.map φ := by rw [hW]; exact hv.1
    obtain ⟨k, hk⟩ := hg
    exact Submodule.subset_span ⟨w, ⟨hw, cz, (hP cz hne).2 hcz, k, hφ (by rw [iter_eq φ T W hst _ hT cz k w hw, map_zero, hk])⟩, rfl⟩

end sel

section orbit
variable {G : Type} [Group G] (τ : G →* G) (hτ : ∀ g, τ (τ g) = g) (U H : Subgroup G) (hH : ∀ g, g ∈ H ↔ τ g ∈ U)

include hτ hH in
theorem sum_transport {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (e : M' ≃+ M) (F : G → M) (F' : G → M')
    (hFU : ∀ g, ∀ u ∈ U, F (g * u) = F g) (hFF : ∀ g, e (F' g) = F (τ g)) (t : G) :
    ∑ᶠ h ∈ MulAction.orbit U (t : G ⧸ U), F (Quotient.out h) =
      e (∑ᶠ h ∈ MulAction.orbit H ((τ t : G) : G ⧸ H), F' (Quotient.out h)) := by
  let E : G ⧸ H → G ⧸ U := Quotient.map' τ fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]; exact (hH _).1 h
  have hE : ∀ g : G, E (g : G ⧸ H) = ((τ g : G) : G ⧸ U) := fun g => rfl
  have hinj : Function.Injective E := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        rw [hE, hE, QuotientGroup.eq, QuotientGroup.eq, hH, map_mul, map_inv]
        exact id
  have hor : E '' MulAction.orbit H ((τ t : G) : G ⧸ H) = MulAction.orbit U (t : G ⧸ U) := by
    ext δ
    constructor
    · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
      refine ⟨⟨τ k, (hH k).1 hk⟩, ?_⟩
      show ((τ k * t : G) : G ⧸ U) = E ((k * τ t : G) : G ⧸ H)
      rw [hE, map_mul, hτ]
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨((τ k * τ t : G) : G ⧸ H), ⟨⟨τ k, (hH _).2 (by rwa [hτ])⟩, rfl⟩, ?_⟩
      rw [hE, map_mul, hτ, hτ]; rfl
  rw [e.map_finsum, ← hor, finsum_mem_image hinj.injOn]
  refine finsum_congr fun h => ?_
  rw [e.map_finsum]
  refine finsum_congr fun _ => ?_
  rw [hFF]
  conv_lhs => rw [← QuotientGroup.out_eq' h, hE]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (τ (Quotient.out h))
  rw [hu, hFU _ _ u.2]

end orbit
end ArtinGaloisProofs.OrdinaryPartLine
