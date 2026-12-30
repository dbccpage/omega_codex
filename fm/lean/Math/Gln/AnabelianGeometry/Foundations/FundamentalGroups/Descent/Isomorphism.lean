import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Defs

namespace PadicSections
namespace G
namespace IsoDescent

open LabelledGroupData DatumProjection

variable {Q : Type} [Group Q]

private theorem ker_comp {D₁ D₀ D₁' D₀' : Dat Q} {π : D₁.Gp →* D₀.Gp} {π' : D₁'.Gp →* D₀'.Gp}
    {K : Subgroup D₁.Gp} {K' : Subgroup D₁'.Gp} {Old : Set ℕ}
    (h : Down D₁ D₀ π K Old) (h' : Down D₁' D₀' π' K' Old) (e : D₁.Gp ≃* D₁'.Gp)
    (hK : K.map e.toMonoidHom = K') : π.ker = (π'.comp e.toMonoidHom).ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    ← MonoidHom.mem_ker, h.ker, h'.ker, ← hK]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have : y = x := e.injective hxy
    exact this ▸ hy

private theorem surj_comp {D₁ D₁' D₀' : Dat Q} {π' : D₁'.Gp →* D₀'.Gp}
    (h' : Function.Surjective π') (e : D₁.Gp ≃* D₁'.Gp) :
    Function.Surjective (π'.comp e.toMonoidHom) :=
  h'.comp e.surjective

end IsoDescent
end G
end PadicSections

namespace PadicSections
namespace G
namespace IsoDescent

open LabelledGroupData DatumProjection

variable {Q : Type} [Group Q]

noncomputable def desc {D₁ D₀ D₁' D₀' : Dat Q} (π : D₁.Gp →* D₀.Gp) (π' : D₁'.Gp →* D₀'.Gp)
    (e : D₁.Gp ≃* D₁'.Gp) (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hk : π.ker = (π'.comp e.toMonoidHom).ker) : D₀.Gp ≃* D₀'.Gp :=
  ((QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (π'.comp e.toMonoidHom) (hπ'.comp e.surjective))

private theorem desc_apply {D₁ D₀ D₁' D₀' : Dat Q} (π : D₁.Gp →* D₀.Gp) (π' : D₁'.Gp →* D₀'.Gp)
    (e : D₁.Gp ≃* D₁'.Gp) (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hk : π.ker = (π'.comp e.toMonoidHom).ker) (x : D₁.Gp) :
    desc π π' e hπ hπ' hk (π x) = π' (e x) := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π x) = (x : D₁.Gp ⧸ π.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [desc, MulEquiv.trans_apply, h1]
  rfl

theorem descend_holds : IsoDescendsAlongProjections := by
  intro Q _ D₁ D₀ D₁' D₀' π π' K K' Old h h' e he hK
  have hk := ker_comp h h' e hK
  set f := desc π π' e h.onto h'.onto hk with hf
  have hfa : ∀ x, f (π x) = π' (e x) := desc_apply π π' e h.onto h'.onto hk
  obtain ⟨hst, ⟨q, hnu⟩, hcan, hrk⟩ := he
  refine ⟨f, ⟨?_, ⟨q, ?_⟩, ?_, ?_⟩, hfa⟩
  · intro i H
    by_cases hi : i ∈ Old
    · constructor
      · intro hH
        obtain ⟨H₁, hH₁, rfl⟩ := (h.stab i hi H).1 hH
        refine (h'.stab i hi _).2 ⟨H₁.map e.toMonoidHom, (hst i H₁).1 hH₁, ?_⟩
        rw [Subgroup.map_map, Subgroup.map_map]
        congr 1
        ext x; exact hfa x
      · intro hH
        obtain ⟨H₁', hH₁', hEq⟩ := (h'.stab i hi _).1 hH
        have hmap : (H₁'.map e.symm.toMonoidHom).map e.toMonoidHom = H₁' := by
          rw [Subgroup.map_map]
          convert Subgroup.map_id H₁'
          ext x; simp
        refine (h.stab i hi H).2 ⟨H₁'.map e.symm.toMonoidHom, (hst i _).2 (by rw [hmap]; exact hH₁'), ?_⟩
        apply Subgroup.map_injective (f := f.toMonoidHom) f.injective
        have hcomp : (f.toMonoidHom.comp π).comp e.symm.toMonoidHom = π' := by
          ext x
          have := hfa (e.symm x)
          simp only [MulEquiv.apply_symm_apply] at this
          simpa using this
        rw [hEq, Subgroup.map_map, Subgroup.map_map, hcomp]
    · rw [h.stabNew i hi, h'.stabNew i hi]; simp
  · intro y
    obtain ⟨x, rfl⟩ := h.onto y
    rw [hfa, h'.nu, hnu, h.nu]
  · intro i y
    by_cases hi : i ∈ Old
    · constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := (h.can i hi y).1 hy
        exact (h'.can i hi _).2 ⟨e x, (hcan i x).1 hx, hfa x⟩
      · intro hy
        obtain ⟨x', hx', hEq⟩ := (h'.can i hi _).1 hy
        refine (h.can i hi y).2 ⟨e.symm x', (hcan i _).2 (by simpa using hx'), ?_⟩
        apply f.injective
        rw [hEq, hfa]; simp
    · rw [h.canNew i hi, h'.canNew i hi]; simp
  · intro H
    have hc : (H.map f.toMonoidHom).comap π' = (H.comap π).map e.toMonoidHom := by
      ext z
      obtain ⟨x, rfl⟩ := e.surjective z
      rw [Subgroup.mem_comap, Subgroup.mem_map_equiv, ← hfa, Subgroup.mem_map_equiv,
        MulEquiv.symm_apply_apply]
      simp
    rw [h'.rk, hc, hrk, h.rk]

end IsoDescent
end G
end PadicSections
