import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open CategoryTheory Topology Filter ArtinAllFields.EF.Sh

variable {R G H : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]

structure IsGraph (𝔅 : Set (G × H × R)) (P : Subgroup G) (φ : G → H) : Prop where
  isOpen : IsOpen (P : Set G)
  mem : ∀ b ∈ 𝔅, b.1 ∈ P ∧ b.2.1 = φ b.1 ∧ b.2.2 = 1
  gr : ∀ l ∈ P, ((l, φ l, 1) : G × H × R) ∈ 𝔅
  mul : ∀ l ∈ P, ∀ l' ∈ P, φ (l * l') = φ l * φ l'

def IsSmoothAlong (P : Subgroup G) (φ : G → H) (V : Rep.{0} R H) : Prop := ∀ v : V, ∀ᶠ l in 𝓝 (1 : G), l ∈ P → V.ρ (φ l) v = v

theorem out_inv_mul_mem (P : Subgroup G) (g : G) : ((g : G ⧸ P).out)⁻¹ * g ∈ P :=
  QuotientGroup.eq.1 (Quotient.out_eq _)

theorem mk_eq_of_mem {P : Subgroup G} {c g : G} (m : c⁻¹ * g ∈ P) : (g : G ⧸ P) = c :=
  (QuotientGroup.eq.2 m).symm

def ext (P : Subgroup G) (φ : G → H) (V : Rep.{0} R H) (u : G ⧸ P →₀ V) : G → V :=
  fun g => V.ρ (φ (((g : G ⧸ P).out)⁻¹ * g))⁻¹ (u g)

theorem ext_apply (P : Subgroup G) (φ : G → H) (V : Rep.{0} R H) (u : G ⧸ P →₀ V) (g : G) :
    ext P φ V u g = V.ρ (φ (((g : G ⧸ P).out)⁻¹ * g))⁻¹ (u g) := rfl

namespace IsGraph
variable {𝔅 : Set (G × H × R)} {P : Subgroup G} {φ : G → H} (h : IsGraph 𝔅 P φ)
include h

theorem map_one : φ 1 = 1 := by
  have := h.mul 1 P.one_mem 1 P.one_mem
  simpa using this

theorem mem_iff {V : Rep.{0} R H} {f : G → V} : f ∈ indSub 𝔅 V ↔ (∀ l ∈ P, ∀ g, V.ρ (φ l) (f (g * l)) = f g) ∧
    (∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g) ∧ ∃ C, IsCompact C ∧ ∀ g, (∀ l ∈ P, g * l ∉ C) → f g = 0 := by
  constructor
  · rintro ⟨a, c, C, k, e⟩
    exact ⟨fun l hl g => by simpa using a _ (h.gr l hl) g, c, C, k, fun g hg => e g fun b hb => hg _ (h.mem b hb).1⟩
  · rintro ⟨a, c, C, k, e⟩
    refine ⟨fun b hb g => ?_, c, C, k, fun g hg => e g fun l hl => hg _ (h.gr l hl)⟩
    obtain ⟨m, e1, e2⟩ := h.mem b hb
    rw [e1, e2, one_smul]
    exact a _ m g

theorem equivariant {V : Rep.{0} R H} {f : G → V} (hf : f ∈ indSub 𝔅 V) {l : G} (hl : l ∈ P) (g : G) :
    f (g * l) = V.ρ (φ l)⁻¹ (f g) := by
  rw [← (h.mem_iff.1 hf).1 l hl g, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, _root_.map_one, Module.End.one_apply]

theorem finite_supp {V : Rep.{0} R H} {f : G → V} (hf : f ∈ indSub 𝔅 V) :
    (Function.support fun x : G ⧸ P => f x.out).Finite := by
  obtain ⟨-, -, C, k, e⟩ := h.mem_iff.1 hf
  have : DiscreteTopology (G ⧸ P) := QuotientGroup.discreteTopology h.isOpen
  refine (k.image (f := ((↑) : G → G ⧸ P)) QuotientGroup.continuous_mk).finite_of_discrete.subset fun x hx => ?_
  by_contra hn
  refine hx (e _ fun l hl m => hn ⟨_, m, ?_⟩)
  rw [QuotientGroup.mk_mul_of_mem _ hl, QuotientGroup.out_eq']

theorem ext_out (V : Rep.{0} R H) (u : G ⧸ P →₀ V) (x : G ⧸ P) : ext P φ V u x.out = u x := by
  rw [ext_apply, QuotientGroup.out_eq', inv_mul_cancel, h.map_one, inv_one, _root_.map_one, Module.End.one_apply]

theorem ext_mem {V : Rep.{0} R H} (sm : IsSmoothAlong P φ V) (u : G ⧸ P →₀ V) : ext P φ V u ∈ indSub 𝔅 V := by
  refine h.mem_iff.2 ⟨fun l hl g => ?_, ?_, ?_⟩
  · rw [ext_apply, ext_apply, QuotientGroup.mk_mul_of_mem _ hl, ← mul_assoc,
      h.mul _ (out_inv_mul_mem P g) _ hl, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  · have fin : ∀ y ∈ u.support, ∀ᶠ x in 𝓝 (1 : G), (y.out)⁻¹ * x * y.out ∈ P ∧
        V.ρ (φ ((y.out)⁻¹ * x * y.out)) (u y) = u y := by
      intro y _
      have t : Tendsto (fun x : G => (y.out)⁻¹ * x * y.out) (𝓝 1) (𝓝 1) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have o : ∀ᶠ x in 𝓝 (1 : G), (y.out)⁻¹ * x * y.out ∈ P := t.eventually (h.isOpen.mem_nhds P.one_mem)
      exact (o.and (t.eventually (sm (u y)))).mono fun x ⟨a, b⟩ => ⟨a, b a⟩
    filter_upwards [(u.support.eventually_all).2 fin] with x hx g
    by_cases hg : (g : G ⧸ P) ∈ u.support
    · obtain ⟨m, e⟩ := hx _ hg
      set c := (g : G ⧸ P).out with hc
      have cg : c⁻¹ * g ∈ P := out_inv_mul_mem P g
      have eq : ((x * g : G) : G ⧸ P) = g := by
        rw [mk_eq_of_mem (c := g)]
        have : g⁻¹ * (x * g) = (c⁻¹ * g)⁻¹ * (c⁻¹ * x * c) * (c⁻¹ * g) := by group
        rw [this]
        exact P.mul_mem (P.mul_mem (P.inv_mem cg) m) cg
      rw [ext_apply, ext_apply, eq, ← hc]
      have : c⁻¹ * (x * g) = (c⁻¹ * x * c) * (c⁻¹ * g) := by group
      rw [this, h.mul _ m _ cg, mul_inv_rev, map_mul, Module.End.mul_apply]
      congr 1
      conv_lhs => rw [← e]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, _root_.map_one, Module.End.one_apply]
    · have hxg : ((x * g : G) : G ⧸ P) ∉ u.support := by
        intro hy
        obtain ⟨m, -⟩ := hx _ hy
        refine hg ?_
        set c := ((x * g : G) : G ⧸ P).out
        have cg : c⁻¹ * (x * g) ∈ P := out_inv_mul_mem P (x * g)
        have : (g : G ⧸ P) = ((x * g : G) : G ⧸ P) := by
          rw [← QuotientGroup.out_eq' ((x * g : G) : G ⧸ P), mk_eq_of_mem]
          have : c⁻¹ * g = (c⁻¹ * x * c)⁻¹ * (c⁻¹ * (x * g)) := by group
          rw [this]
          exact P.mul_mem (P.inv_mem m) cg
        rwa [this]
      rw [ext_apply, ext_apply, Finsupp.notMem_support_iff.1 hg, Finsupp.notMem_support_iff.1 hxg, map_zero, map_zero]
  · refine ⟨(u.support.image Quotient.out : Set G), (Finset.finite_toSet _).isCompact, fun g hg => ?_⟩
    by_contra hn
    have hs : (g : G ⧸ P) ∈ u.support := by
      rw [Finsupp.mem_support_iff]
      intro z
      exact hn (by rw [ext_apply, z, map_zero])
    refine hg _ (P.inv_mem (out_inv_mul_mem P g)) ?_
    simp only [Finset.coe_image, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact ⟨_, hs, rfl⟩

def sumEquiv (V : Rep.{0} R H) (sm : IsSmoothAlong P φ V) : indSub 𝔅 V ≃ₗ[R] (G ⧸ P →₀ V) where
  toFun f := Finsupp.ofSupportFinite (fun x : G ⧸ P => f.1 x.out) (h.finite_supp f.2)
  map_add' f f' := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' r f := by ext; simp [Finsupp.ofSupportFinite_coe]
  invFun u := ⟨ext P φ V u, h.ext_mem sm u⟩
  left_inv f := by
    ext g
    simp only [Finsupp.ofSupportFinite_coe, ext_apply]
    rw [← h.equivariant f.2 (out_inv_mul_mem P g), mul_inv_cancel_left]
  right_inv u := by
    ext x
    simp only [Finsupp.ofSupportFinite_coe]
    exact h.ext_out V u x

theorem sumEquiv_apply (V : Rep.{0} R H) (sm : IsSmoothAlong P φ V) (f : indSub 𝔅 V) (x : G ⧸ P) :
    h.sumEquiv V sm f x = f.1 x.out := by
  simp [sumEquiv, Finsupp.ofSupportFinite_coe]

end IsGraph
end ArtinAllFieldsProofs.NeatLevelAdelicPowers
