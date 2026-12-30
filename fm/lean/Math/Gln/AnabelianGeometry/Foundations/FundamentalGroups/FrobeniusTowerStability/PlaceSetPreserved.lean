import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open B

theorem frobeniusKeepsTower_keepS {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∉ S)
    (W : ValuationSubring (twT k L A l (insert x S))) (hW : W.comap (algebraMap L _) = x.1)
    (e : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L _ a) = algebraMap L _ a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L _ a) = algebraMap L _ a')
    (hov : ∀ W' : ValuationSubring (twT k L A l (insert x S)),
      twOverSet k L (insert x S) _ W' ↔ twOverSet k L (insert x S) _ (W'.comap e.toRingHom))
    (hfix : W.comap e.toRingHom = W)
    (V : HPlace k L) (hV : V ∈ S) (U : ValuationSubring L)
    (hU : ∀ a a' : L, e (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ U)) :
    ∃ V' ∈ S, V'.1 = U := by
  obtain ⟨W₀, hW₀⟩ := exists_valuationSubring_comap_eq₆ (algebraMap L (twT k L A l (insert x S))) V.1
  have hmem0 : ∀ a : L, algebraMap L _ a ∈ W₀ ↔ a ∈ V.1 := fun a => by
    rw [← hW₀]; rfl
  let W₁ := W₀.comap e.symm.toRingHom
  have hm1 : ∀ m, m ∈ W₁ ↔ e.symm m ∈ W₀ := fun m => Iff.rfl
  have h10 : W₁.comap e.toRingHom = W₀ := by
    ext m
    show e m ∈ W₁ ↔ m ∈ W₀
    rw [hm1, RingEquiv.symm_apply_apply]
  have hovW₀ : twOverSet k L (insert x S) _ W₀ := ⟨V, Set.mem_insert_of_mem _ hV, hW₀⟩
  have hovW₁ : twOverSet k L (insert x S) _ W₁ := (hov W₁).2 (h10 ▸ hovW₀)
  have hU1 : W₁.comap (algebraMap L _) = U := by
    ext b
    obtain ⟨a, ha⟩ := he2 b
    have hb : e (algebraMap L _ a) = algebraMap L _ b := by rw [← ha]; simp
    show algebraMap L _ b ∈ W₁ ↔ b ∈ U
    rw [hm1, ha, hmem0, hU a b hb]
  obtain ⟨V₁, hV₁, hV₁e⟩ := hovW₁
  rw [hU1] at hV₁e
  rcases hV₁ with h | h
  · exfalso
    rw [h] at hV₁e
    have hf : ∀ m, e m ∈ W ↔ m ∈ W := fun m => SetLike.ext_iff.mp hfix m
    have hx1 : ∀ a : L, algebraMap L _ a ∈ W ↔ a ∈ x.1 := fun a => by rw [← hW]; rfl
    have hVx : V.1 = x.1 := by
      ext a
      obtain ⟨b, hb⟩ := he1 a
      rw [hU a b hb, hV₁e, ← hx1, ← hx1, ← hb, hf]
    have : V = x := Subtype.ext hVx
    exact hx (this ▸ hV)
  · exact ⟨V₁, h, hV₁e.symm⟩

end G
end PadicSections
