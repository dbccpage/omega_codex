import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.SeparatingFunctionals
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Coordinates

namespace PadicSections
namespace G
namespace SpanDescent

open Module PadicSections.G.EchelonPivots PadicSections.G.CoordinateSeparation

variable {K Ω M ι : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup M] [Module Ω M]
  {b : ι → M} (hb : LinearIndependent Ω b)

theorem span_iff (U : Submodule Ω M) (L : IntermediateField K Ω) :
    U = Submodule.span Ω ((U : Set M) ∩ FbG hb L) ↔
      Submodule.span Ω {u : U | (u : M) ∈ FbG hb L} = ⊤ := by
  have himg : U.subtype '' {u : U | (u : M) ∈ FbG hb L} = (U : Set M) ∩ FbG hb L := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  rw [← himg, ← Submodule.map_span]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype]
    exact h.symm
  · intro h
    rw [h, Submodule.map_top, Submodule.range_subtype]


theorem descent (U : Submodule Ω M) [FiniteDimensional Ω U]
    (hU : U ≤ Submodule.span Ω (Set.range b)) :
    ∃ E : IntermediateField K Ω, E.FG ∧
      ∀ L : IntermediateField K Ω, E ≤ L ↔ U = Submodule.span Ω ((U : Set M) ∩ FbG hb L) := by
  classical
  obtain ⟨T, _, a, hbij⟩ := pivots (coordinateFunctional₂ hb U hU) (eq_zero_of_crd_eq_zero hb U hU)
  set ψ : U →ₗ[Ω] (T → Ω) := LinearMap.pi fun t => coordinateFunctional₂ hb U hU (a t) with hψdef
  let e := LinearEquiv.ofBijective ψ hbij
  let u : T → U := fun t => e.symm (Pi.single t 1)
  have hψu : ∀ t, ψ (u t) = Pi.single t 1 := fun t => e.apply_symm_apply _
  let c : T → ι →₀ Ω := fun t => hb.repr ⟨u t, hU (u t).2⟩
  let S : Finset Ω := Finset.univ.biUnion fun t => (c t).support.image (c t)
  refine ⟨IntermediateField.adjoin K (S : Set Ω), ⟨S, rfl⟩, fun L => ?_⟩
  have hE : IntermediateField.adjoin K (S : Set Ω) ≤ L ↔ ∀ t, ((u t : U) : M) ∈ FbG hb L := by
    rw [IntermediateField.adjoin_le_iff]
    constructor
    · intro h t
      refine ⟨hU (u t).2, fun i => ?_⟩
      by_cases hi : i ∈ (c t).support
      · exact h (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩))
      · rw [Finsupp.notMem_support_iff] at hi
        change c t i ∈ L
        rw [hi]
        exact L.zero_mem
    · intro h x hx
      obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨_, h2⟩ := h t
      exact h2 i
  rw [hE, span_iff hb U L]
  constructor
  · intro h
    rw [eq_top_iff]
    have hfun : ⇑((Pi.basisFun Ω T).map e.symm) = u := funext fun t => by simp [u]
    have hbas : Submodule.span Ω (Set.range u) = ⊤ := by
      rw [← hfun]
      exact ((Pi.basisFun Ω T).map e.symm).span_eq
    rw [← hbas]
    exact Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact h t)
  · intro h t
    let inc : (T → L) → (T → Ω) := fun w s => (w s : Ω)
    let Q : Submodule L (T → L) :=
      { carrier := {w | ∃ x : U, (x : M) ∈ FbG hb L ∧ ψ x = inc w}
        add_mem' := by
          rintro w w' ⟨x, hx, hxw⟩ ⟨x', hx', hxw'⟩
          refine ⟨x + x', add_mem_FbG hb hx hx', ?_⟩
          rw [map_add, hxw, hxw']
          funext s
          simp [inc]
        zero_mem' := ⟨0, zero_mem_FbG hb L, by funext s; simp [inc]⟩
        smul_mem' := by
          rintro r w ⟨x, hx, hxw⟩
          refine ⟨(r : Ω) • x, ?_, ?_⟩
          · rw [Submodule.coe_smul]
            exact smul_mem_FbG hb (r : Ω) r.2 hx
          · rw [map_smul, hxw]
            funext s
            simp [inc] }
    have hin : ∀ x : U, (x : M) ∈ FbG hb L → ∃ w : T → L, w ∈ Q ∧ ψ x = inc w := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨fun s => ⟨ψ x s, hx2 (a s)⟩, ⟨x, ⟨hx1, hx2⟩, rfl⟩, rfl⟩
    have hQ : Q = ⊤ := by
      by_contra hne
      have hlt : finrank L Q < finrank L (T → L) := Submodule.finrank_lt hne
      let β := Module.finBasis L Q
      let v : Fin (finrank L Q) → (T → Ω) := fun k => inc (β k : T → L)
      have hsub : ∀ x : U, (x : M) ∈ FbG hb L → ψ x ∈ Submodule.span Ω (Set.range v) := by
        intro x hx
        obtain ⟨w, hwQ, hxw⟩ := hin x hx
        have hs := congrArg Subtype.val (β.sum_repr ⟨w, hwQ⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
        have : ψ x = ∑ k, ((β.repr ⟨w, hwQ⟩ k : L) : Ω) • v k := by
          rw [hxw]
          conv_lhs => rw [← hs]
          funext s
          simp [inc, v, Finset.sum_apply]
        rw [this]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have htop : Submodule.span Ω (Set.range v) = ⊤ := by
        rw [eq_top_iff]
        rintro y -
        obtain ⟨x, rfl⟩ := hbij.2 y
        have hx : x ∈ Submodule.span Ω {u : U | (u : M) ∈ FbG hb L} := by rw [h]; trivial
        induction hx using Submodule.span_induction with
        | mem x hx => exact hsub x hx
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
      have h1 := finrank_range_le_card (R := Ω) v
      unfold Set.finrank at h1
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      rw [Module.finrank_fintype_fun_eq_card] at hlt
      omega
    have hmem : Pi.single t (1 : L) ∈ Q := by rw [hQ]; trivial
    obtain ⟨x, hx, hxw⟩ := hmem
    have hinc : inc (Pi.single t (1 : L)) = Pi.single t 1 := by
      funext s
      by_cases hs : s = t
      · subst hs; simp [inc]
      · simp [inc, hs]
    rw [hinc, ← hψu t] at hxw
    rw [← hbij.1 hxw]
    exact hx

end SpanDescent
end G
end PadicSections
