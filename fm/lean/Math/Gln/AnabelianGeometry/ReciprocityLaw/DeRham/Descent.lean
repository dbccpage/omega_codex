import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N}

namespace Descent

section
variable {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]
  (ρ : Representation k Γ V) {H : Subgroup Γ} {x : V} (hx : ∀ h ∈ H, ρ h x = x)
include hx

theorem apply_out (g : Γ) : ρ (g : Γ ⧸ H).out x = ρ g x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [hh, map_mul, Module.End.mul_apply, hx h h.2]

theorem apply_trace [Fintype (Γ ⧸ H)] (g : Γ) :
    ρ g (∑ q : Γ ⧸ H, ρ q.out x) = ∑ q : Γ ⧸ H, ρ q.out x := by
  rw [map_sum]
  refine Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun q => ?_
  rw [← MulAction.Quotient.mk_smul_out, apply_out ρ hx, smul_eq_mul, map_mul, Module.End.mul_apply]

end

def twist {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (A : LocalGroup p → Module.End ℚ_[p] V)
    (one : ∀ x, A 1 x = x) (mul : ∀ {g h}, g ∈ G → h ∈ G → ∀ x, A (g * h) x = A g (A h x))
    (w : ℕ) : Representation ℚ_[p] G.toSubgroup V where
  toFun g := (cyclotomic g.1 ^ w)⁻¹ • A g
  map_one' := by ext; simp [one]
  map_mul' g h := by ext; simp [mul g.2 h.2, cyclotomic_mul, mul_pow, mul_smul]

theorem finite_quotient (G : OpenSubgroup (LocalGroup p)) {H : Subgroup (LocalGroup p)}
    (hH : IsOpen (H : Set (LocalGroup p))) : Finite (G.toSubgroup ⧸ H.subgroupOf G) := by
  have := H.quotient_finite_of_isOpen hH
  have := H.finiteIndex_of_finite_quotient
  infer_instance

theorem exists_basis_mem {K : Type*} [Field K] {s : Set (Fin N → K)} (hs : Submodule.span K s = ⊤) :
    ∃ b : Module.Basis (Fin N) K (Fin N → K), ∀ i, b i ∈ s :=
  let b := Module.Basis.ofSpan hs.ge
  ⟨b.reindex (b.indexEquiv (Pi.basisFun _ _)), fun i =>
    Module.Basis.ofSpan_subset hs.ge ⟨_, (b.reindex_apply _ i).symm⟩⟩

end Descent

open Descent

variable (p) in
theorem weightDescent : WeightDescent p := by
  intro N G τ w hτ
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_)
    (Submodule.span_mono fun x hx => eventually_nhds_one_iff.2 ⟨G, hx⟩)
  obtain ⟨K, _, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hx
  let H := K.fixingSubgroup.subgroupOf G.toSubgroup
  have : Fintype (G.toSubgroup ⧸ H) := @Fintype.ofFinite _ (finite_quotient G K.fixingSubgroup_isOpen)
  let ρ := twist (actionLinear τ) (action_one hτ) (action_mul hτ) w
  have fixed (g y) : ρ g y = y ↔ action τ g y = cyclotomic g.1 ^ w • y :=
    inv_smul_eq_iff₀ (pow_ne_zero w (cyclotomic_ne_zero g.1))
  have smul (g) (a : PadicAlgCl p) : ρ g ((a : ℂ_[p]) • x) = (g.1 a : ℂ_[p]) • ρ g x := by
    change (cyclotomic g.1 ^ w)⁻¹ • action τ g _ = _
    rw [action_smul, act_coe, smul_comm]
    rfl
  have hH : ∀ h ∈ H, ρ h x = x := fun h hh => (fixed h x).2 (hK hh)
  let χ (q : G.toSubgroup ⧸ H) : K →* ℂ_[p] :=
    ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (q.out.1.toAlgHom.comp K.val).toRingHom).toMonoidHom
  have hχ : Function.Injective χ := fun q r h => by
    rw [← q.out_eq', ← r.out_eq']
    exact QuotientGroup.eq.2 fun a => q.out.1.symm_apply_eq.2
      ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (DFunLike.congr_fun h a)).symm
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K ℂ_[p]).comp χ hχ)
    (fun q => f (ρ q.out x)) (funext fun a => ?_) (1 : G.toSubgroup)
  · rwa [apply_out ρ hH, map_one] at this
  have ha : ∀ h ∈ H, ρ h ((a.1 : ℂ_[p]) • x) = (a.1 : ℂ_[p]) • x := fun h hh => by
    rw [smul, hH h hh, show h.1 a = a from hh a]
  refine Eq.trans ?_ ((Submodule.mem_dualAnnihilator f).1 hf _
    (Submodule.subset_span fun g hg => (fixed ⟨g, hg⟩ _).1 (apply_trace ρ ha _)))
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [smul, map_smul]; exact mul_comm _ _

theorem IsHodgeTate.exists_basis (h : IsHodgeTate τ) (hτ : IsRep G τ) :
    ∃ (b : Module.Basis (Fin N) ℂ_[p] (Fin N → ℂ_[p])) (w : Fin N → ℕ),
      ∀ i, w i ≤ 1 ∧ ∀ g ∈ G, action τ g (b i) = cyclotomic g ^ w i • b i := by
  rw [IsHodgeTate, weightDescent p N G τ 0 hτ, weightDescent p N G τ 1 hτ, ← Submodule.span_union] at h
  obtain ⟨b, hb⟩ := exists_basis_mem h
  have (i : Fin N) : ∃ w : ℕ, w ≤ 1 ∧ ∀ g ∈ G, action τ g (b i) = cyclotomic g ^ w • b i :=
    (hb i).elim (⟨0, zero_le_one, ·⟩) (⟨1, le_rfl, ·⟩)
  exact ⟨b, Classical.skolem.1 this⟩

theorem DeRhamRing.exists_average (P : DeRhamRing p) (hτ : IsRep G τ) {w : ℕ} {x : Fin N → P.B}
    (hx : ∀ᶠ g in 𝓝 1, P.action τ g x = cyclotomic g ^ w • x)
    (hθ : ∀ g ∈ G, DeRham.action τ g (P.θ ∘ x) = cyclotomic g ^ w • P.θ ∘ x) :
    ∃ y : Fin N → P.B, P.θ ∘ y = P.θ ∘ x ∧ ∀ g ∈ G, P.action τ g y = cyclotomic g ^ w • y := by
  obtain ⟨U, hU⟩ := eventually_nhds_one_iff.1 hx
  let H := U.toSubgroup.subgroupOf G.toSubgroup
  have : Fintype (G.toSubgroup ⧸ H) := @Fintype.ofFinite _ (finite_quotient G U.isOpen)
  let ρ := twist (P.actionLinear τ) (P.action_one hτ) (P.action_mul hτ) w
  have fixed (g y) : ρ g y = y ↔ P.action τ g y = cyclotomic g.1 ^ w • y :=
    inv_smul_eq_iff₀ (pow_ne_zero w (cyclotomic_ne_zero g.1))
  have reduce (g) : P.θ ∘ ρ g x = P.θ ∘ x := by simp [ρ, twist, hθ g g.2]
  refine ⟨(Fintype.card (G.toSubgroup ⧸ H) : ℚ_[p])⁻¹ • ∑ q : G.toSubgroup ⧸ H, ρ q.out x, ?_,
    fun g hg => (fixed ⟨g, hg⟩ _).1 ?_⟩
  · simp only [θ_comp_padic_smul, θ_comp_sum, reduce, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ (by simp)]
  · rw [map_smul, apply_trace ρ (H := H) fun h hh => (fixed h x).2 (hU h hh)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
