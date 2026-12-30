import Mathlib
open scoped MonoidAlgebra
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.UnitarySmoothSemisimple
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
def IsStableSubmodule₁₁ (W : Submodule ℂ V) : Prop := ∀ g, ∀ x ∈ W, π g x ∈ W
def SubgroupFixedVectors₃ (K : Subgroup G) : Submodule ℂ V where
  carrier := {x | ∀ k ∈ K, π k x = x}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := by simp
  smul_mem' c x hx k hk := by simp [hx k hk]
def IsStableIrreducible (W : Submodule ℂ V) : Prop := IsStableSubmodule₁₁ π W ∧ W ≠ ⊥ ∧ ∀ W' ≤ W, IsStableSubmodule₁₁ π W' → W' = ⊥ ∨ W' = W
section proj
variable (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hpos : ∀ x, x ≠ 0 → 0 < (ip x x).re)
  (hsym : ∀ x y, ip y x = starRingEnd ℂ (ip x y))
include hpos hsym
theorem proj (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x : V) : ∃ y ∈ U, ∀ u ∈ U, ip u (x - y) = 0 := by
  let core : InnerProductSpace.Core ℂ V :=
    { inner := fun a b => ip a b
      conj_inner_symm := fun a b => (hsym b a).symm ▸ rfl
      re_inner_nonneg := fun a => by
        by_cases h : a = 0
        · simp [h]
        · exact (hpos a h).le
      add_left := fun a b c => by simp
      smul_left := fun a b c => by simp
      definite := fun a h => by
        by_contra hne
        have := hpos a hne
        rw [show ip a a = 0 from h] at this
        simp at this }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  have : CompleteSpace U := FiniteDimensional.complete ℂ U
  obtain ⟨y, hy, z, hz, e⟩ := U.exists_add_mem_mem_orthogonal x
  refine ⟨y, hy, fun u hu => ?_⟩
  have : x - y = z := by rw [e]; abel
  rw [this]
  exact (Submodule.mem_orthogonal U z).1 hz u hu
end proj
section avg
variable {π}
theorem eq_of_coset {K K' : Subgroup G} {x : V} (hx : x ∈ SubgroupFixedVectors₃ π K') {a b : K}
    (h : (a : K ⧸ K'.subgroupOf K) = b) : π a.1 x = π b.1 x := by
  have h1 : a⁻¹ * b ∈ K'.subgroupOf K := QuotientGroup.eq.1 h
  have h2 : (a.1⁻¹ * b.1) ∈ K' := h1
  have : b.1 = a.1 * (a.1⁻¹ * b.1) := by group
  rw [this, map_mul, Module.End.mul_apply, hx _ h2]
def av (K K' : Subgroup G) [(K'.subgroupOf K).FiniteIndex] (x : V) : V :=
  haveI := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  ∑ q : K ⧸ K'.subgroupOf K, π (Quotient.out q).1 x
theorem average_mem_fixed {K K' : Subgroup G} [(K'.subgroupOf K).FiniteIndex] {x : V} (hx : x ∈ SubgroupFixedVectors₃ π K') :
    av (π := π) K K' x ∈ SubgroupFixedVectors₃ π K := by
  classical
  intro k hk
  haveI := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  have e : ∀ y : V, av (π := π) K K' y = ∑ q : K ⧸ K'.subgroupOf K, π (Quotient.out q).1 y := fun y => by
    unfold av; congr!
  rw [e, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun q => ?_
  rw [← Module.End.mul_apply, ← map_mul]
  refine eq_of_coset (K := K) (a := ⟨k, hk⟩ * Quotient.out q) hx ?_
  have h2 : ((Quotient.out (MulAction.toPerm (⟨k, hk⟩ : K) q : K ⧸ K'.subgroupOf K) : K) : K ⧸ K'.subgroupOf K) = (⟨k, hk⟩ : K) • q :=
    QuotientGroup.out_eq' _
  rw [h2]
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl
theorem average_mem_of_stable {K K' : Subgroup G} [(K'.subgroupOf K).FiniteIndex] {x : V} {W : Submodule ℂ V} (hW : IsStableSubmodule₁₁ π W)
    (hx : x ∈ W) : av (π := π) K K' x ∈ W := by
  unfold av
  exact Submodule.sum_mem _ fun q _ => hW _ _ hx
theorem ip_av_of_mem_fixed (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hinv : ∀ g x y, ip (π g x) (π g y) = ip x y) {K K' : Subgroup G}
    [(K'.subgroupOf K).FiniteIndex] {r : V} (hr : r ∈ SubgroupFixedVectors₃ π K) (x : V) :
    ip (av (π := π) K K' x) r = (K'.subgroupOf K).index * ip x r := by
  classical
  haveI := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  have e : av (π := π) K K' x = ∑ q : K ⧸ K'.subgroupOf K, π (Quotient.out q).1 x := by
    unfold av; congr!
  have h : ∀ q : K ⧸ K'.subgroupOf K, ip (π (Quotient.out q).1 x) r = ip x r := fun q => by
    conv_lhs => rw [← hr _ (Quotient.out q).2]
    exact hinv _ _ _
  rw [e, map_sum, LinearMap.sum_apply]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  simp
end avg
section compl
variable {π}
variable {P : Subgroup G → Prop} (hlev : ∀ x : V, ∃ K, P K ∧ x ∈ SubgroupFixedVectors₃ π K)
  (hfd : ∀ K, P K → FiniteDimensional ℂ (SubgroupFixedVectors₃ π K)) (hfi : ∀ K K', P K → P K' → (K'.subgroupOf K).FiniteIndex)
  (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hpos : ∀ x, x ≠ 0 → 0 < (ip x x).re)
  (hsym : ∀ x y, ip y x = starRingEnd ℂ (ip x y)) (hinv : ∀ g x y, ip (π g x) (π g y) = ip x y)
def sesquilinearOrthogonalComplement (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (W : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ w ∈ W, ip w x = 0}
  add_mem' hx hy w hw := by simp [hx w hw, hy w hw]
  zero_mem' w _ := by simp
  smul_mem' c x hx w hw := by simp [hx w hw]
include hinv in
theorem st_oc {W : Submodule ℂ V} (hW : IsStableSubmodule₁₁ π W) : IsStableSubmodule₁₁ π (sesquilinearOrthogonalComplement ip W) := fun g x hx w hw => by
  have := hx _ (hW g⁻¹ w hw)
  rw [← hinv g] at this
  simpa [← Module.End.mul_apply, ← map_mul] using this
include hpos in
theorem disjoint_oc (W : Submodule ℂ V) : Disjoint W (sesquilinearOrthogonalComplement ip W) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  by_contra h
  have := hpos x h
  rw [hx' x hx] at this
  simp at this
include hlev hfd hfi hpos hsym hinv in
theorem sup_oc_eq_top {W : Submodule ℂ V} (hW : IsStableSubmodule₁₁ π W) : W ⊔ sesquilinearOrthogonalComplement ip W = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨K, hK, hxK⟩ := hlev x
  haveI := hfd K hK
  haveI : FiniteDimensional ℂ ↥(W ⊓ SubgroupFixedVectors₃ π K) := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨y, hy, hu⟩ := proj ip hpos hsym (W ⊓ SubgroupFixedVectors₃ π K) x
  have hr : x - y ∈ sesquilinearOrthogonalComplement ip W := by
    intro w hw
    obtain ⟨K', hK', hw'⟩ := hlev w
    haveI := hfi K K' hK hK'
    have h1 := ip_av_of_mem_fixed ip hinv (K := K) (K' := K') (Submodule.sub_mem _ hxK hy.2) w
    rw [hu _ ⟨average_mem_of_stable hW hw, average_mem_fixed hw'⟩] at h1
    have h2 : ((K'.subgroupOf K).index : ℂ) ≠ 0 := by simpa using Subgroup.FiniteIndex.index_ne_zero
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  have : x = y + (x - y) := by abel
  rw [this]
  exact Submodule.add_mem_sup hy.1 hr
end compl
section atoms
variable {π}
def toS {W : Submodule ℂ V} (h : IsStableSubmodule₁₁ π W) : Subrepresentation π := ⟨W, fun g x hx => h g x hx⟩
theorem sum_irr (hc : ∀ W, IsStableSubmodule₁₁ π W → ∃ W', IsStableSubmodule₁₁ π W' ∧ IsCompl W W') {W : Submodule ℂ V} (hW : IsStableSubmodule₁₁ π W) :
    W ≤ sSup {S | IsStableIrreducible π S ∧ S ≤ W} := by
  have hcl : Representation.IsSemisimpleRepresentation π := ⟨fun a => by
    obtain ⟨W', h, hi⟩ := hc a.toSubmodule a.apply_mem_toSubmodule
    refine ⟨toS h, disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · exact Subrepresentation.toSubmodule_injective hi.inf_eq_bot
    · exact Subrepresentation.toSubmodule_injective hi.sup_eq_top⟩
  have hss := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule π).1 hcl
  have hT : IsStableSubmodule₁₁ π (sSup {S | IsStableIrreducible π S ∧ S ≤ W}) := fun g => by
    have : sSup {S | IsStableIrreducible π S ∧ S ≤ W} ≤ (sSup {S | IsStableIrreducible π S ∧ S ≤ W}).comap (π g) :=
      sSup_le fun S hS x hx => le_sSup hS (hS.1.1 g x hx)
    exact fun x hx => this hx
  let o := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)
  have ha := sSup_atoms_le_eq (o (toS hW))
  have : o (toS hW) ≤ o (toS hT) := by
    rw [← ha]
    refine sSup_le fun a hh => ?_
    obtain ⟨S, rfl⟩ := o.surjective a
    have hat : IsAtom S := (o.isAtom_iff S).1 hh.1
    have hle : S ≤ toS hW := o.le_iff_le.1 hh.2
    refine o.le_iff_le.2 fun x hx => ?_
    have hmem : S.toSubmodule ∈ {S | IsStableIrreducible π S ∧ S ≤ W} := by
      refine ⟨⟨S.apply_mem_toSubmodule, fun h => hat.1 (Subrepresentation.toSubmodule_injective h), ?_⟩, fun y hy => hle hy⟩
      intro W' hW' hs
      rcases (show toS hs ≤ S from fun y hy => hW' hy).lt_or_eq with h | h
      · exact .inl (congrArg Subrepresentation.toSubmodule (hat.2 _ h))
      · exact .inr (congrArg Subrepresentation.toSubmodule h)
    exact (le_sSup hmem : S.toSubmodule ≤ _) hx
  exact fun x hx => (o.le_iff_le.1 this) (show x ∈ toS hW from hx)
end atoms
section schur
variable {π}
theorem schur {σ : Submodule ℂ V} (hσ : IsStableIrreducible π σ) {K : Subgroup G} (hK : FiniteDimensional ℂ ↥(σ ⊓ SubgroupFixedVectors₃ π K))
    (h0 : σ ⊓ SubgroupFixedVectors₃ π K ≠ ⊥) (z : G) (hz : ∀ g, ∀ x ∈ σ, π z (π g x) = π g (π z x)) :
    ∃ c : ℂ, ∀ x ∈ σ, π z x = c • x := by
  let U := σ ⊓ SubgroupFixedVectors₃ π K
  have hU : ∀ x ∈ U, π z x ∈ U := fun x hx => ⟨hσ.1 z x hx.1, fun k hk => by
    rw [← hz k x hx.1, hx.2 k hk]⟩
  let T : Module.End ℂ U := (π z).restrict hU
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have hu1 : T u = c • u := hu.apply_eq_smul
  have hu2 : π z u.1 = c • u.1 := congrArg Subtype.val hu1
  let E : Submodule ℂ V := σ ⊓ LinearMap.ker (π z - c • LinearMap.id)
  have hE : IsStableSubmodule₁₁ π E := fun g x hx => ⟨hσ.1 g x hx.1, by
    have h1 : π z x = c • x := by simpa [sub_eq_zero] using hx.2
    simp [sub_eq_zero, hz g x hx.1, h1]⟩
  have hne : E ≠ ⊥ := fun h => hu.2 (Subtype.ext (by
    have : u.1 ∈ E := ⟨u.2.1, by simp [sub_eq_zero, hu2]⟩
    rw [h] at this; simpa using this))
  refine ⟨c, fun x hx => ?_⟩
  have : E = σ := (hσ.2.2 E inf_le_left hE).resolve_left hne
  have h2 := (this ▸ hx : x ∈ E).2
  simpa [sub_eq_zero] using h2
end schur
end QuaternionJacquetLanglands.UnitarySmoothSemisimple
