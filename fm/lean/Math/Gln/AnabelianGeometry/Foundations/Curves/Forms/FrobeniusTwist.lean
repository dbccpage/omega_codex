import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Forms.BaseChange
import Gln.AnabelianGeometry.Foundations.Curves.Forms.Transport

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace InverseFrobeniusTwist

variable {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def psi (hp : p.Prime) (hch : CharP k p) (C C₁ : Cv k Ω) (i : ℕ) (j : C.F →ₐ[Ω] C₁.F)
    (hj : ∀ x : C₁.F, x ∈ j.range ↔ ∃ y : C₁.F, x = y ^ p ^ i) : C₁.F ≃+* C.F :=
  haveI : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  haveI : ExpChar C₁.F p := ExpChar.prime hp
  let f : C₁.F →+* j.range :=
    (iterateFrobenius C₁.F p i).codRestrict j.range fun y =>
      (hj _).2 ⟨y, by rw [iterateFrobenius_def]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have h' : iterateFrobenius C₁.F p i a = iterateFrobenius C₁.F p i b :=
        congrArg Subtype.val h
      exact (iterateFrobenius C₁.F p i).injective h'
    · obtain ⟨y, rfl⟩ := (hj x).1 hx
      exact ⟨y, Subtype.ext (by simp [f, iterateFrobenius_def])⟩
  (RingEquiv.ofBijective f hf).trans (AlgEquiv.ofInjectiveField j).symm.toRingEquiv

theorem j_psi (hp : p.Prime) (hch : CharP k p) (C C₁ : Cv k Ω) (i : ℕ) (j : C.F →ₐ[Ω] C₁.F)
    (hj : ∀ x : C₁.F, x ∈ j.range ↔ ∃ y : C₁.F, x = y ^ p ^ i) (y : C₁.F) :
    j (psi hp hch C C₁ i j hj y) = y ^ p ^ i := by
  have key : ∀ z : j.range, j ((AlgEquiv.ofInjectiveField j).symm z) = z := fun z =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply z)
  have := key ⟨y ^ p ^ i, (hj _).2 ⟨y, rfl⟩⟩
  convert this using 3
  simp only [psi, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
  congr 1

theorem curveFormOfPairProperty_holds : CurveFormOfPairProperty := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ L L' F₁ i j hL hL' hF hLpw hTw
  have hch : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have hq : 0 < p ^ i := pow_pos hp.pos _
  let ψ := psi hp hch C C₁ i j hTw.2
  have hjψ : ∀ y, j (ψ y) = y ^ p ^ i := j_psi hp hch C C₁ i j hTw.2
  haveI : ExpChar k p := ExpChar.prime hp
  have hψΩ : ∀ a : Ω, ψ (algebraMap Ω C₁.F a) = algebraMap Ω C.F (a ^ p ^ i) := by
    intro a
    apply j.injective
    change j _ = j _
    rw [hjψ, j.commutes, map_pow]
  have hψσ : ∀ (σ : Ω ≃ₐ[k] Ω) (y : C₁.F), ψ ((C₁.lift σ).σ y) = (C.lift σ).σ (ψ y) := by
    intro σ y
    apply j.injective
    change j _ = j _
    rw [hjψ, ← map_pow, ← hjψ y]
    refine (hTw.1 σ ?_ (ψ y)).symm
    rintro _ ⟨c, rfl⟩
    exact σ.commutes c
  let M : Subfield k := L.comap (iterateFrobenius k p i)
  have hMem : ∀ r, r ∈ M ↔ r ^ p ^ i ∈ L := fun r => by
    simp [M, iterateFrobenius_def]
  have hL'M : L' ≤ M := fun c hc =>
    (hMem c).2 (hLpw (Subfield.subset_closure ⟨c, hc, rfl⟩))
  have hG := PadicSections.G.Mv.FormBaseChange.fm_closure_union_of_le hp C₁ L' M hL'M hL'.2 F₁ hF
  have hLM : ∀ c ∈ L, ∃ r ∈ M, r ^ p ^ i = c := fun c hc => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    exact ⟨r, (hMem r).2 (hr ▸ hc), hr⟩
  have hML : ∀ r ∈ M, r ^ p ^ i ∈ L := fun r hr => (hMem r).1 hr
  exact ⟨_, PadicSections.G.Mv.FormTransport.isFormOver_map hp hU C C₁ hC hC₁ (p ^ i) hq ψ hψΩ hψσ L M hLM hML _ hG⟩

end InverseFrobeniusTwist

end PadicSections.G.Mv
