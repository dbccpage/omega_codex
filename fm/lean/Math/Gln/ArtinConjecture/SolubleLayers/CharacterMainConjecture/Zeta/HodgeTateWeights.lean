import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.InertiaExpansion

namespace ArtinSoluble.C.Zeta
open Z PadicHodge
variable (F : IntermediateField ℚ Qb) [NumberField F] {p : ℕ} [Fact p.Prime] (B : Base p)

theorem apply_artin_eq_finsum_weight_log (g : GQ) (l : GQ → Qp p) (h : P.IsHom ((grp F).comap (B.locHom g).toMonoidHom) (l ∘ B.loc g))
    (x : Fˣ) (hx : ord (pl F (B.inducedPlace g)) x = 0) :
    l (art F (B.inducedPlace g) x) = ∑ᶠ s : Γ p ⧸ (grp F).comap (B.locHom g).toMonoidHom,
      P.wtHom (l ∘ B.loc g) s.out * P.padicLogarithm (s.out (B.emb g x.val)) := by
  obtain ⟨e, E⟩ := ClassFieldsTheory.LT.exists_emb (y := ArtinReciprocity.pt F (B.inducedPlace g)) (B.ind_inducedPlace g)
  have H : (grp F).comap (B.locHom g).toMonoidHom = localGaloisComap (B.emb g) F (B.inducedPlace g).ideal := Subgroup.ext fun s => by
    rw [LarsenPink.mem_localGaloisSubgroup_iff (B.ind_inducedPlace g), ← B.loc_eq_res]; rfl
  have m := (isArt F).mem (B.inducedPlace g) x
  obtain ⟨s, hs⟩ := (B.mem_D_inducedPlace g).1 m.1
  rw [H] at h ⊢
  have := P.RecWt.expansion (g := s) E h (ArtinReciprocity.lift F _ x) (by rw [← B.loc_eq_res, hs]; rfl) ⟨(isArt F).inertia _ x hx, m.2⟩
  rw [ArtinReciprocity.localReciprocity_lift, show e (ArtinReciprocity.inc (pl F (B.inducedPlace g)) x).1 = B.emb g x.val from E.2.2 x.1] at this
  rw [← hs]; exact this

theorem _root_.ArtinSoluble.C.IsAlg.wt {B : Base p} {G : Subgroup GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} (h : IsAlg B G χ k) :
    ∃ μ : GQ → (Qp p)ˣ, (∀ a ∈ G, ((μ a : Qp p) : ℂ_[p]) = χ a) ∧ ∀ g s, P.wt (μ ∘ B.loc g) s = k (g * B.loc g s) := by
  obtain ⟨o, ν, c, w, f⟩ := Z.PadicHeckeCharacter.isAlg_iff.1 h
  obtain ⟨μ, e⟩ := Z.PadicHeckeCharacter.exists_units c
  have w' : Z.PadicHeckeCharacter.HasSenWeights B (fun g => μ g) k := Z.PadicHeckeCharacter.hasSenWeights_of_log (f := fun g => P.padicLogarithm (ν g)) o (fun g m => by rw [e g m]) w
  exact ⟨μ, fun a m => by rw [← e a m]; exact f a m, fun g s => (w'.all g s).wtHom_eq⟩

end ArtinSoluble.C.Zeta
