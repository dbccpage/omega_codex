import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.Statements

noncomputable section

namespace PadicSections
namespace G

def ValuationRingExtendsAlgebraic : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Algebra.IsAlgebraic K L →
    ∀ v : ValuationSubring K, ∃ V : ValuationSubring L, V.comap (algebraMap K L) = v

def KummerChebotarevOverSubfield : Prop :=
  WeakChebotarevFunctionField → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ → (∀ x ∈ L₁, IsSeparable (RatFunc (ZMod p)) x) →
    ∀ h : L₁, h ≠ 0 → (h : HE.Cl (RatFunc (ZMod p))) ∉ HE.kSet (K := RatFunc (ZMod p)) p →
    ∀ c₀ ∈ HE.kSet (K := RatFunc (ZMod p)) p, c₀ ≠ 0 →
    ∃ E : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))),
      E ≤ HE.kz (F := ZMod p) p ∧
      {v : ValuationSubring E | v ≠ ⊤ ∧
        ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
          W.comap E.val.toRingHom = v →
          ¬ (W.valuation (h : HE.Cl (RatFunc (ZMod p))) = 1 ∧
            ∃ c ∈ HE.kSet (K := RatFunc (ZMod p)) p,
              W.valuation ((h : HE.Cl (RatFunc (ZMod p))) - c) < 1 ∧ HE.COneLPart l c c₀)}.Infinite

theorem kummer_chebotarev_of_subfield (hX : ValuationRingExtendsAlgebraic) (hD : KummerChebotarevOverSubfield) : KummerChebotarevInfinitePoints := by
  intro hC p l _ hl hpl L₁ h1 h2 h3 h hh0 hhk c₀ hc₀ hc₀0
  obtain ⟨E, hEk, hS⟩ := hD hC p l hl hpl L₁ h1 h2 h3 h hh0 hhk c₀ hc₀ hc₀0
  let f : ValuationSubring (HE.kz (F := ZMod p) p) → ValuationSubring E :=
    fun V => V.comap (IntermediateField.inclusion hEk).toRingHom
  refine Set.Infinite.of_image f (hS.mono ?_)
  rintro v ⟨hv, hvW⟩
  have : Algebra.IsAlgebraic E (HE.Cl (RatFunc (ZMod p))) :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) E
  obtain ⟨W₀, hW₀⟩ := hX E (HE.Cl (RatFunc (ZMod p))) inferInstance v
  have hc : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      (W.comap (HE.kz (F := ZMod p) p).val.toRingHom).comap
        (IntermediateField.inclusion hEk).toRingHom = W.comap E.val.toRingHom := by
    intro W
    rw [ValuationSubring.comap_comap]
    rfl
  have hf : f (W₀.comap (HE.kz (F := ZMod p) p).val.toRingHom) = v := by
    show (W₀.comap _).comap _ = v
    rw [hc]
    exact hW₀
  refine ⟨W₀.comap (HE.kz (F := ZMod p) p).val.toRingHom, ⟨?_, ?_⟩, hf⟩
  · intro ht
    apply hv
    rw [← hf]
    show (W₀.comap _).comap _ = ⊤
    rw [ht]
    ext x
    simp [ValuationSubring.mem_comap]
  · intro W hW
    apply hvW W
    rw [← hc, hW]
    exact hf

end G
end PadicSections
