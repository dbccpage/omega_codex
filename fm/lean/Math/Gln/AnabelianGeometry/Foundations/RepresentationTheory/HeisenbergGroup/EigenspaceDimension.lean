import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EigenspaceIrreducible

noncomputable section

namespace PadicSections.G.HeisenbergDimension
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar PadicSections.G.HeisenbergCharacterExtension PadicSections.G.HeisenbergEigenspaces PadicSections.G.HeisenbergEigenTransitivity
open Module

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem finrank_iSup_indep [FiniteDimensional k V] {ι : Type} [Fintype ι] (p : ι → Submodule k V)
    (hp : iSupIndep p) : finrank k ↥(⨆ i, p i) = ∑ i, finrank k ↥(p i) := by
  classical
  suffices h : ∀ s : Finset ι, finrank k ↥(s.sup p) = ∑ i ∈ s, finrank k ↥(p i) by
    have h1 := h Finset.univ
    rw [Finset.sup_univ_eq_iSup] at h1
    exact h1
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj, ← ih]
    have hd : Disjoint (p j) (s.sup p) := by
      rw [Finset.sup_eq_iSup]
      exact hp.disjoint_biSup (y := {i | i ∈ s}) hj
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (p j) (s.sup p)
    rw [hd.eq_bot, finrank_bot, add_zero] at h2
    exact h2

theorem Eg_eq_iInf_eigenspace (W : AddSubgroup G) (β : G → k) :
    JointEigenspace₅ T W β = ⨅ i : W, Module.End.eigenspace ((T i : V →ₗ[k] V) : Module.End k V) (β i) := by
  ext v
  simp only [mem_simultaneousEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, LinearEquiv.coe_coe,
    Subtype.forall]

theorem card_sub (W : AddSubgroup G) :
    Nat.card (AddSubgroup.toSubgroup W) = Nat.card W :=
  Nat.card_congr ⟨fun x => ⟨x.1.toAdd, x.2⟩, fun y => ⟨Multiplicative.ofAdd y.1, y.2⟩,
    fun _ => rfl, fun _ => rfl⟩

open Classical in
def ext' (W : AddSubgroup G) (ψ : AddSubgroup.toSubgroup W →* kˣ) : G → kˣ := fun a =>
  if h : a ∈ W then ψ ⟨Multiplicative.ofAdd a, h⟩ else 1

theorem ext'_mem (W : AddSubgroup G) (ψ : AddSubgroup.toSubgroup W →* kˣ) {a : G} (h : a ∈ W) :
    ext' W ψ a = ψ ⟨Multiplicative.ofAdd a, h⟩ := by
  simp [ext', h]

theorem dim [Finite G] [FiniteDimensional k V] [IsAlgClosed k] (hy : Hy e T)
    (W : AddSubgroup G) (hW : ∀ a ∈ W, ∀ b ∈ W, e a b = 1) (α : G → k) (h : JointEigenspace₅ T W α ≠ ⊥) :
    finrank k ↥(JointEigenspace₅ T W α) * Nat.card W = finrank k V := by
  have := nontriv hy
  let W' := AddSubgroup.toSubgroup W
  let H := W' →* kˣ
  let F : H → Submodule k V := fun ψ => JointEigenspace₅ T W fun a => (ext' W ψ a : k) * α a
  have hmapF : ∀ ψ : H, ∃ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = F ψ := by
    intro ψ
    obtain ⟨b, hb⟩ := ext_W hy W (ext' W ψ) (by
      intro a ha a' ha'
      rw [ext'_mem W ψ ha, ext'_mem W ψ ha', ext'_mem W ψ (W.add_mem ha ha'), ← map_mul]
      rfl)
    refine ⟨b, ?_⟩
    rw [map_simultaneousEigenspace hy]
    exact Eg_congr_of_eqOn W fun a ha => by rw [hb a ha]
  have hrk : ∀ ψ : H, finrank k ↥(F ψ) = finrank k ↥(JointEigenspace₅ T W α) := by
    intro ψ
    obtain ⟨b, hb⟩ := hmapF ψ
    rw [← hb]
    exact LinearEquiv.finrank_map_eq (T b) _
  let f : W → Module.End k V := fun i => ((T i : V →ₗ[k] V) : Module.End k V)
  have hcomm : ∀ i j : W, Commute (f i) (f j) := by
    intro i j
    ext v
    simp only [f, Module.End.mul_apply, LinearEquiv.coe_coe]
    rw [hy.cm, hW _ i.2 _ j.2]; simp
  have hind0 := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  have hs : ∀ (i : W) μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ := fun i μ =>
    (PadicSections.G.HeisenbergEigenspaces.semis hy i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  simp only [hs] at hind0
  let ι : H → (W → k) := fun ψ i => (ext' W ψ i : k) * α i
  have hι : Function.Injective ι := by
    intro ψ ψ' hψ
    ext x
    have h1 := congrFun hψ ⟨x.1.toAdd, x.2⟩
    simp only [ι] at h1
    have h2 := mul_right_cancel₀ (eig_ne h x.2) h1
    have hx : Multiplicative.toAdd x.1 ∈ W := x.2
    rw [ext'_mem W ψ hx, ext'_mem W ψ' hx] at h2
    exact h2
  have hind : iSupIndep F := by
    have := hind0.comp hι
    convert this using 1
    funext ψ
    simp only [Function.comp_apply, F, ι]
    exact Eg_eq_iInf_eigenspace W _
  have htop : (⨆ ψ, F ψ) = ⊤ := by
    rw [eq_top_iff, ← sup_top hy W hW]
    refine iSup_le fun β => ?_
    by_cases hβ : JointEigenspace₅ T W β = ⊥
    · rw [hβ]; exact bot_le
    obtain ⟨b, hb⟩ := PadicSections.G.HeisenbergEigenTransitivity.trans hy W α h β hβ
    let ψ : H := (chi hy b).comp W'.subtype
    refine le_iSup_of_le ψ (le_of_eq ?_)
    rw [← hb, map_simultaneousEigenspace hy]
    apply Eg_congr_of_eqOn
    intro a ha
    rw [ext'_mem W ψ ha]
    rfl
  have := enough hy
  have hexp : Monoid.exponent W' ∣ Monoid.exponent (Multiplicative G) :=
    Monoid.exponent_submonoid_dvd W'.toSubmonoid
  have hne : NeZero (Monoid.exponent (Multiplicative G)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := HasEnoughRootsOfUnity.of_dvd k hexp
  have hcard : Nat.card H = Nat.card W := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_sub]
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  have : Fintype H := Fintype.ofFinite H
  have h3 := finrank_iSup_indep F hind
  rw [htop, finrank_top] at h3
  rw [h3, Finset.sum_congr rfl fun ψ _ => hrk ψ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_eq_nat_card, hcard, mul_comm]

end PadicSections.G.HeisenbergDimension
