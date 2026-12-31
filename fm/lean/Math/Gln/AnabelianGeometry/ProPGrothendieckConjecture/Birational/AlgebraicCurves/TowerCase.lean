import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements

namespace ProPGrothendieck.Birational₂
theorem wt_of (kw : RationalTowerKeepsGeometricGroup) (wb : GrothendieckOverSubPadicTowers) : GrothendieckOverRationalTowers := fun n X Y α a b =>
  wb X Y α (kw n Y X α.symm a).1 (kw n X Y α b).1 fun g => ⟨fun h => α.symm_apply_apply g ▸ (kw n Y X α.symm a).2 _ h, (kw n X Y α b).2 g⟩
end ProPGrothendieck.Birational₂
