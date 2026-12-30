import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SOut

variable {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] {E' : Type} [Group E']
  [TopologicalSpace E']

def cj (π : E →* G) (e : E) (x : π.ker) : π.ker :=
  ⟨e * (x : E) * e⁻¹, by
    have hx := x.2; rw [MonoidHom.mem_ker] at hx; simp [MonoidHom.mem_ker, hx]⟩

theorem Cp_iff_forall_apply_cj (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker) (e : E) (e' : E') :
    Nf0SL2.IntertwinesConjugation₂ π π' be0 e e' ↔ ∀ x : π.ker, (be0 (cj π e x) : E') = e' * (be0 x : E') * e'⁻¹ := by
  constructor
  · intro h x; exact h x _ rfl
  · intro h x y hy
    have : y = cj π e x := Subtype.ext hy
    rw [this]; exact h x

def IntertwinedLiftSubgroup (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker) : Subgroup G where
  carrier := {g | ∃ (e : E) (e' : E'), π e = g ∧ π' e' = g ∧ Nf0SL2.IntertwinesConjugation₂ π π' be0 e e'}
  one_mem' := ⟨1, 1, map_one π, map_one π', by
    rw [Cp_iff_forall_apply_cj]; intro x
    have : cj π 1 x = x := Subtype.ext (by simp [cj])
    rw [this]; simp⟩
  mul_mem' := by
    rintro a b ⟨e1, e1', h1, h1', c1⟩ ⟨e2, e2', h2, h2', c2⟩
    refine ⟨e1 * e2, e1' * e2', by simp [h1, h2], by simp [h1', h2'], ?_⟩
    rw [Cp_iff_forall_apply_cj] at c1 c2 ⊢
    intro x
    have : cj π (e1 * e2) x = cj π e1 (cj π e2 x) := Subtype.ext (by simp [cj, mul_assoc])
    rw [this, c1, c2]; simp [mul_assoc]
  inv_mem' := by
    rintro a ⟨e, e', h, h', c⟩
    refine ⟨e⁻¹, e'⁻¹, by simp [h], by simp [h'], ?_⟩
    rw [Cp_iff_forall_apply_cj] at c ⊢
    intro x
    have hx : cj π e (cj π e⁻¹ x) = x := Subtype.ext (by simp [cj, mul_assoc])
    have := c (cj π e⁻¹ x)
    rw [hx] at this
    rw [this]; simp [mul_assoc]

theorem Cp_mul_ker (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker) (e : E) (e' : E')
    (h : Nf0SL2.IntertwinesConjugation₂ π π' be0 e e') (k : π.ker) :
    Nf0SL2.IntertwinesConjugation₂ π π' be0 (e * k) (e' * (be0 k : E')) := by
  rw [Cp_iff_forall_apply_cj] at h ⊢
  intro x
  have hk : cj π (e * k) x = cj π e (k * x * k⁻¹) := Subtype.ext (by simp [cj, mul_assoc])
  rw [hk, h, map_mul, map_mul, map_inv]
  simp [mul_assoc]

theorem continuous_cj₅ (π : E →* G) [IsTopologicalGroup E] (x : π.ker) : Continuous (fun e => cj π e x) :=
  Continuous.subtype_mk (by fun_prop) _

theorem isClosed_intertwinedSubgroup [TopologicalSpace G] [T2Space G] [IsTopologicalGroup E] [IsTopologicalGroup E']
    [CompactSpace E] [CompactSpace E'] [T2Space E'] (π : E →* G) (π' : E' →* G)
    (h1 : Continuous π) (h3 : Continuous π') (be0 : π.ker ≃ₜ* π'.ker) :
    IsClosed ((IntertwinedLiftSubgroup π π' be0 : Subgroup G) : Set G) := by
  let T : Set (E × E') := {p | π p.1 = π' p.2} ∩
    ⋂ x : π.ker, {p | (be0 (cj π p.1 x) : E') = p.2 * (be0 x : E') * p.2⁻¹}
  have hT : IsClosed T := by
    refine IsClosed.inter (isClosed_eq (h1.comp continuous_fst) (h3.comp continuous_snd)) ?_
    refine isClosed_iInter (fun x => isClosed_eq ?_ (by fun_prop))
    exact continuous_subtype_val.comp (be0.continuous.comp ((continuous_cj₅ π x).comp continuous_fst))
  have hc : IsCompact ((fun p : E × E' => π p.1) '' T) :=
    hT.isCompact.image (h1.comp continuous_fst)
  have heq : ((IntertwinedLiftSubgroup π π' be0 : Subgroup G) : Set G) = (fun p : E × E' => π p.1) '' T := by
    ext g
    constructor
    · rintro ⟨e, e', h, h', c⟩
      refine ⟨(e, e'), ⟨by simp [h, h'], ?_⟩, h⟩
      rw [Cp_iff_forall_apply_cj] at c
      exact Set.mem_iInter.2 (fun x => c x)
    · rintro ⟨⟨e, e'⟩, ⟨hp, hq⟩, rfl⟩
      refine ⟨e, e', rfl, hp.symm, ?_⟩
      rw [Cp_iff_forall_apply_cj]
      exact fun x => Set.mem_iInter.1 hq x
  rw [heq]; exact hc.isClosed

end Nf0SOut

theorem intertwined_closed_subgroup_holds : Nf0SL2.Out := by
  intro G _ _ _ _ _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' h1 h2 h3 h4 n c c' DD be0 hMt hInn hGen e
  have hS : (⊤ : Subgroup G) ≤ Nf0SOut.IntertwinedLiftSubgroup π π' be0 := by
    rw [← hGen]
    refine Subgroup.topologicalClosure_minimal _ ?_ (Nf0SOut.isClosed_intertwinedSubgroup π π' h1 h3 be0)
    rw [Subgroup.closure_le]
    rintro g (⟨t, ht, rfl⟩ | ⟨e, e', h, h', he, he'⟩)
    · obtain ⟨e, e', h, h', hc, -⟩ := hMt t ht
      obtain ⟨f, hf⟩ := hInn t ht
      refine ⟨e, (f : E')⁻¹ * e' * (f : E'), h, ?_, ?_⟩
      · have hf1 : π' (f : E') = 1 := f.2
        simp [h', hf1]
      · intro x y hy
        have hxy := hc x y hy
        rw [hf, hf] at hxy
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hxy
        have : (be0 y : E') = (f : E')⁻¹ * ((f : E') * (be0 y : E') * (f : E')⁻¹) * (f : E') := by
          group
        rw [this, hxy]; group
    · refine ⟨e, e', h, h', ?_⟩
      intro x y hy
      have : y = x := Subtype.ext (by rw [hy, he x x.2])
      rw [this, he' _ (be0 x).2]
  obtain ⟨e0, e0', h0, h0', c0⟩ := hS (Subgroup.mem_top (π e))
  have hk : e0⁻¹ * e ∈ π.ker := by simp [MonoidHom.mem_ker, h0]
  refine ⟨e0' * (be0 ⟨e0⁻¹ * e, hk⟩ : E'), ?_, ?_⟩
  · have hb : π' (be0 ⟨e0⁻¹ * e, hk⟩ : E') = 1 := (be0 ⟨e0⁻¹ * e, hk⟩).2
    simp [h0', hb]
  · have := Nf0SOut.Cp_mul_ker π π' be0 e0 e0' c0 ⟨e0⁻¹ * e, hk⟩
    simpa using this

end G
end PadicSections
