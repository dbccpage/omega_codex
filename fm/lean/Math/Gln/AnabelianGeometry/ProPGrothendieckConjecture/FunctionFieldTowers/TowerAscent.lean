import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem up_of (hB : TowerConstantExtensionExists k k' Q) (hG : LinearDisjointnessGluing k k' Q) : SolutionAscendsConstantExtension k k' Q := by
  rintro ι T U J n K1 hE ⟨T1, θ, hF, hM, rfl⟩
  obtain ⟨U1, J1, hE1⟩ := hB ι T1
  have key := fun (t : T1.KK →+* T.KK) (ht : ∀ c, t (algebraMap k _ c) = algebraMap k _ c) =>
    (hG ι T T1 U U1 J J1 hE hE1).1 t (RingEquiv.refl _) (RingEquiv.refl _) ht fun _ => rfl
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := key θ.toRingHom θ.commutes
  let θ' : U1.KK →ₐ[k'] U.KK := ⟨t, h2⟩
  refine ⟨U1, θ', ((hG ι T1 T1 U1 U1 J1 J1 hE1 hE1).2.2.2.2 n).1 hF, fun d z => ?_, ?_⟩
  · have hu := (key (θ.toRingHom.comp (T1.af d).toRingHom) fun c => by
      show θ (T1.af d _) = _
      rw [T1.lin.1, θ.commutes]).unique (y₁ := t.comp (U1.af d).toRingHom) (y₂ := (U.af d).toRingHom.comp t)
      ⟨fun w => by
        show t (U1.af d (J1 w)) = _
        rw [← hE1.eqv, h1]; rfl, fun c => by
        show t (U1.af d _) = _
        rw [U1.lin.1, h2]⟩
      ⟨fun w => by
        show U.af d (t (J1 w)) = J (θ (T1.af d w))
        rw [h1, hM, hE.eqv]; rfl, fun c => by
        show U.af d (t _) = _
        rw [h2, U.lin.1]⟩
    exact DFunLike.congr_fun hu z
  · rw [AlgHom.fieldRange_eq_map, ← hE1.gen, adjoin_map]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨θ w, ⟨w, rfl⟩, (h1 w).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨J1 w, ⟨w, rfl⟩, h1 w⟩

end ProPGrothendieck
