import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.SmallLifts

noncomputable section
namespace ProPGrothendieck

theorem is_of (H : ConstantDescentStatements) (b0 : SurfaceQuotientIsProfinite) (b1 : SurfaceQuotientTowerComparison) (b3 : SurfaceQuotientCurveDescent) (hl : RestrictionToConstantsOpenSurjective) (ht : aTS) : SurfaceQuotientSubPadicCase := by
  rintro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hc hf hq hK ⟨U0, h0⟩
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨i1, i2, hs⟩ := b0 p K Ω Q L C g a b h hp hc hf hq
  obtain ⟨⟨T, e, hr⟩, -, hb⟩ := b1 p K Ω Q L C g a b h hp hc hf hq
  rw [b3 p K Ω Q L C g a b h hp hc hf hq (H.emb p _ K hK).1 T e hr]
  exact ht p _ Q _ _ K hs hK T (tower_stable_of_cyclotomicCharacter_relation p hl hc (hb T e hr) U0 fun s hs κ h1 => (h1 _).1 (h0 s hs))
end ProPGrothendieck
