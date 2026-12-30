import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.TwistedDatum

noncomputable section

namespace PadicSections
namespace G

theorem exists_ringEquiv_of_autK {K : Type} [Field K] (p : ℕ) (k : Subfield (HE.Cl K))
    (hk : ∀ y : HE.Cl K, y ∈ k ↔ y ∈ HE.kSet (K := K) p) (si si' : HE.Cl K → HE.Cl K)
    (hau : HE.IsInverseConstantAutPair p si si') : ∃ σ : k ≃+* k, ∀ c : k, ((σ c : k) : HE.Cl K) = si' c := by
  obtain ⟨hm, hm', hinv, h1, hhom⟩ := hau
  have mk : ∀ c : k, si' c ∈ k := fun c => (hk _).2 (hm' ((hk _).1 c.2))
  have mk2 : ∀ c : k, si c ∈ k := fun c => (hk _).2 (hm ((hk _).1 c.2))
  have ks : ∀ c : k, (c : HE.Cl K) ∈ HE.kSet (K := K) p := fun c => (hk _).1 c.2
  have ks' : ∀ c : k, si' c ∈ HE.kSet (K := K) p := fun c => hm' (ks c)
  have hadd : ∀ a b : k, si' ((a : HE.Cl K) + b) = si' a + si' b := by
    intro a b
    have hs := (hhom _ (ks' a) _ (ks' b)).1
    rw [(hinv _ (ks a)).1, (hinv _ (ks b)).1] at hs
    rw [← hs, (hinv _ ((hk _).1 (add_mem (mk a) (mk b)))).2]
  have hmul : ∀ a b : k, si' ((a : HE.Cl K) * b) = si' a * si' b := by
    intro a b
    have hs := (hhom _ (ks' a) _ (ks' b)).2
    rw [(hinv _ (ks a)).1, (hinv _ (ks b)).1] at hs
    rw [← hs, (hinv _ ((hk _).1 (mul_mem (mk a) (mk b)))).2]
  let e : k ≃+* k :=
    { toFun := fun c => (⟨si' c, mk c⟩ : k)
      invFun := fun c => (⟨si c, mk2 c⟩ : k)
      left_inv := fun c => Subtype.ext ((hinv _ (ks c)).1)
      right_inv := fun c => Subtype.ext ((hinv _ (ks c)).2)
      map_mul' := fun a b => Subtype.ext (by simpa using hmul a b)
      map_add' := fun a b => Subtype.ext (by simpa using hadd a b) }
  exact ⟨e, fun c => rfl⟩

def KummerDatumTwistEvaluation : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∃ (d : KummerDatumOverConstants p l D io) (T : (HE.Cl K → HE.Cl K) →
        (Multiplicative d.DD →* Multiplicative d.DD)),
      (∀ f, Function.Injective (T f)) ∧ (∀ f s x, T f (d.sDD s x) = d.sDD s (T f x)) ∧
      (∀ a a' b b' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair p a a' → HE.IsInverseConstantAutPair p b b' → ∀ n : ℕ,
        (∀ x : HE.Cl K, (∃ j : ℕ, x ^ (l ^ j) = 1) → a x = b (x ^ (p ^ n))) →
        ∀ u, T a u ^ (p ^ n) = T b u) ∧
      ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ y si si', y ∉ HE.kSet (K := K) p →
        HE.IsInverseConstantAutPair p si si' → IsTwistedKummerValue p l D io ch t y si si' →
        ∀ σ : d.k ≃+* d.k, (∀ c : d.k, ((σ c : d.k) : HE.Cl K) = si' c) →
        ∀ (h : RatFunc d.k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ),
          (x : D.Om) = RatFunc.eval d.k0.subtype t h →
          (y' : HE.Cl K) = RatFunc.eval (d.k.subtype.comp ((σ : d.k →+* d.k).comp d.io')) y h →
          T si (d.ka x) = d.br y'

theorem kummerDatumFrobeniusTwist_of (h2 : KummerDatumTwistEvaluation) : KummerDatumFrobeniusTwist := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG
  obtain ⟨d, T, hTi, hTs, hFr, hL⟩ := h2 p l hp hl hpl ka K hK D hR io ch hKo hCG
  refine ⟨d, T, hTi, hTs, hFr, ?_⟩
  intro m t ht hk y si si' hy hau hw
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_autK p d.k d.k_eq si si' hau
  exact ⟨σ, hσ, fun hmem => hy ((d.k_eq y).1 hmem),
    hL m t ht hk y si si' hy hau hw σ hσ⟩

end G
end PadicSections
