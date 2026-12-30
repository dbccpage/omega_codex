import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ComplexPair
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.ComplexPair
namespace ArtinSoluble.R
open T2 Function Probing TensorProduct
variable {A G : Type} [CommRing A] [Group G] {p : ℕ} [Fact p.Prime] {F : Frame G} [IsDirectedOrder F.ι] {P : Probing F.ι}

noncomputable def Tri.pair [TopologicalSpace G] [IsAddTorsionFree A] (hF : F.Ok p) (anti : Antitone F.grp) {𝔫 : Ideal A} (hp : (p : A) ∈ 𝔫)
    {N : Tri A G P.Stage} (hX : N.X.Raw p) (hY : ∀ t, (N.Y t).Raw p) (T : Tri.TruthXY (F.stages P) 𝔫 N) : Pair F 𝔫 := by
  let r0 {N : Two A G P.Stage} (hN : N.Raw p) {Ω : Type} {act : G → Ω → Ω} {dom ok} :=
    hN.realises false (A ⧸ 𝔫) (act := act) (dom := dom) (ok := ok) (Z := (N.strict.bar.tensor (A ⧸ 𝔫)).d0.ker)
      (null := fun _ x => x = 0) (fun L => ((Bar.res (N.strict.obj L)).cl0 _).toLinearMap)
      (fun _ => LinearEquiv.surjective _) (fun _ _ => LinearEquiv.map_eq_zero_iff _) (fun _ _ => rfl) fun _ _ _ => rfl
  let r1 {N : Two A G P.Stage} (hN : N.Raw p) {Ω : Type} {act : G → Ω → Ω} {dom ok} :=
    hN.realises true (A ⧸ 𝔫) (act := act) (dom := dom) (ok := ok) (Z := (N.strict.bar.tensor (A ⧸ 𝔫)).d1.ker)
      (fun L => (Bar.res (N.strict.obj L)).cl1 _) (fun L => (Bar.res (N.strict.obj L)).cl1_surjective _)
      (fun L => (Bar.res (N.strict.obj L)).cl1_eq_zero_iff _) (fun _ _ => rfl) fun _ _ _ => rfl
  have loc t i B := hX.toStage_map i (A ⧸ 𝔫) (hY t) ((N.loc t).diag B) ((N.loc t).strict.app B) rfl default
  refine {
    X := N.X.strict.bar
    Y := fun t => (N.Y t).strict.bar
    loc := fun t => (N.loc t).strict.bar
    goodX := hX.good hF hp T.spanX
    goodY := fun t => (hY t).good hF hp (T.spanY t)
    truthX := ⟨r0 hX (fun _ _ h => h) T.X0, r1 hX (fun l _ h => ⟨anti l h.1, h.2⟩) T.X1⟩
    truthY := fun t => ⟨r0 (hY t) (fun _ _ h => h) (T.Y0 t),
      r1 (hY t) (fun l _ h => ⟨h.1, h.2.1, anti l h.2.2.1, h.2.2.2⟩) (T.Y1 t), fun {B} b x v hv => ?_, fun {B} b x ω hω => ?_⟩ }
  · exact (congrArg ((T.Y0 t).j _ · v) (loc t false B ((Bar.res (N.X.strict.obj B)).cl0 _ x))).trans
      (T.loc0 t (B := st (default : P.Good B)) b _ v hv)
  · exact (congrArg ((T.Y1 t).j _ · ω) (loc t true B ((Bar.res (N.X.strict.obj B)).cl1 _ x))).trans
      (T.loc1 t (B := st (default : P.Good B)) b _ ω hω)

end ArtinSoluble.R
