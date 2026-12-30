import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem Rs_tower_of_rationalResidueOfAlgebraic (h : RationalResidueOfAlgebraic k) (T : BranchedGaloisCover k Q) : AllPlacesRational k T.KK := by
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨x, -, -, hx⟩ := (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).2.2 n hn
  exact h _ x hx

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem linearDisjointnessGluing_of_constantExtension (hGN : GenusBasicProperties k) (hGN' : GenusBasicProperties k') (hEX : TowerExtensionIsConstantExtension k k' Q) (hMP : ConstantExtensionMap k k') (hFX : ConstantExtensionFixedElements k k') (hSB : ConstantExtensionIntermediateField k k')
    (hGF : ConstantExtensionFixedField k k' Q) (hKG : ConstantExtensionGenus k k') (hRS : RationalResidueOfAlgebraic k) (hRS' : RationalResidueOfAlgebraic k') (hPL : ConstantExtensionUniquePlace k k') (hFR : ConstantExtensionRamification k k' Q) : LinearDisjointnessGluing k k' Q := by
  intro ι T T1 U U1 J J1 e e1
  have c := hEX ι T U J e
  have c1 := hEX ι T1 U1 J1 e1
  have h4 := (hGF ι _ _ J c T.af U.af T.lin U.lin.1 e.eqv).2
  refine ⟨hMP ι _ _ J c ι _ _ J1 c1 rfl, fun y hy => hFX ι _ _ J c y fun σ τ h1 h2 => hy σ τ ⟨h1, fun d z => ?_, by simp⟩ h2,
    fun E => (hSB ι _ _ J c E).1, fun V _ => h4 V, fun n => and_congr ?_ ?_⟩
  · have hz : z ∈ adjoin k' (Set.range J) := e.gen ▸ trivial
    change τ (U.af d z) = U.af d (τ z)
    induction hz using adjoin_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; rw [← e.eqv, h2, h2, e.eqv]
    | algebraMap c => rw [U.lin.1, h1, U.lin.1]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  · obtain ⟨m, hm⟩ := T.curveCondition
    obtain ⟨J', c', -⟩ := (hSB ι _ _ J c (fx k T.af ⊤)).2
    have hm' : IsFunctionFieldOfGenus k' (fx k' U.af ⊤) m := h4 ⊤ ▸ hKG ι _ _ J' c' m hm
    rw [(hGN _ _ m hm).1 (.refl _) (.refl _) (fun _ => rfl) n, (hGN' _ _ m hm').1 (.refl _) (.refl _) (fun _ => rfl) n]
  · have r := Rs_tower_of_rationalResidueOfAlgebraic k Q hRS T
    have f := hFR ι _ _ J c T.af U.af r (Rs_tower_of_rationalResidueOfAlgebraic k' Q hRS' U) T.lin U.lin T.inj e.eqv
    refine ⟨fun h P d hd => by_contra fun hne => ?_, fun h O d hd => ?_⟩
    · obtain ⟨O, hO⟩ := (f d).1 P hne hd
      exact hne (h O d (((f d).2 O O P P hO hO).2 hd))
    · obtain ⟨P, hP, -⟩ := hPL ι _ _ J c r O
      exact h P d (((f d).2 O O P P hP hP).1 hd)
end ProPGrothendieck
