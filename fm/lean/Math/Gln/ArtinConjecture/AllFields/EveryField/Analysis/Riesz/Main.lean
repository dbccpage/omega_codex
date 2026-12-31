import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.CompactWord
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockModel
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszInclusion.NullHomotopy
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.RieszTheory
open CategoryTheory MonoidalCategory Sh _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A Q : Type} [CommRing A] [CommRing Q]
  {R : ℕ → Type} [∀ j, CommRing (R j)] (V : An.Places p D.K) (y : Datum N (StageRingProduct R) S)

attribute [local irreducible] Places.hecke Places.op in
theorem lifts_test [NeZero N] [IsArtinianRing Q] {x : StageRingProduct R →+* Q} {P : Sh.Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx Q} {κ : Type 1} {τ : κ → (P ⟶ P)}
    (fr : IsFredholmWord p x (fun i => compactInductionFunctor (R i.1) V.set (V.J N)) P) (t : Tri x P τ)
    (null : ∀ (π : Sh.Tower N D.K R) (f : π ⟶ π), (∀ i, Nonempty (Homotopy (f i) 0)) → ArtinAllFields.OperatorCalculus.Htpy (P.map f) 0)
    {M : Find.LocalModuleFamily N R V} (h : ∀ i, V.Good (M i)) {a : Fin N} {z} (cp : SmallSlope.Cpt M a z) {r : V.ι → Fin N → StageRingProduct R} {c : ℕ} (hr : ∀ u a, r u a ∣ p ^ c) : Lifts P τ (Find.incl M r) := by
  obtain ⟨l, α, _, g, H⟩ := SmallSlope.word_sum (V := V) 0 a z Finset.univ.toList
  refine fr.lifts t null (fun i => V.ops (M i) 0 (r · · i)) (fun i k _ => HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ k (by omega)) (fun i => SmallSlope.root (r · · i))
    (fun a => ⟨∑ _i ∈ .Ici a.2, c, fun i => ?_⟩) l fun b => ?_
  · rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pi_dvd_iff.1 (hr _ _) i
  choose n hn using cp b
  refine ⟨Fintype.card α * ∏ u, n u, fun i => SmallSlope.Fac.one ?_ ((h i).ops_U 0 _)⟩
  obtain ⟨γ, k, rk, E⟩ := H (h i) (r · · i)
  exact SmallSlope.fac_of_sum (part V.set) (Lc.continuous_part _) (fun _ => by simp [ArtinAllFields.Cx.part_part]) V.isCompactOpenSubgroupAt_J.at_ V.isCompactOpenSubgroupAt_J.compact V.isCompactOpenSubgroupAt_J.isOpen .rfl (h i).near_one _ g γ
    (fun j => PiTensorProduct.map (k j)) (fun j => .tensor fun u => rk j _ _ u (by simp) (hn u i)) E

variable [∀ j, Algebra ℤ_[p] (R j)]

attribute [local irreducible] Sh.patchingFunctor Sh.tot

theorem aux_condition_complex_operator (x : StageRingProduct R →+* Q) : Tri x (Find.cx V y x) (Find.op V y x) := by
  have t : Tri x (D.cx (N := N) S x ⊥) (D.op x ⊥) :=
    tri_patch x (fun i => chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) ((⊥ : ℕ → Set _) i.2)) fun (T : D.Ops N S R) i => (T i).nat _ _
  exact t.comp₂ (F := D.blkWild y (Find.blk N V)) (F' := D.sharp y) (fun i => keeps_cones_onCx (par D.X (wild p _) (D.stageCharacter₂ y i) (Find.blk N V)))
    (fun i => keeps_kos (tensorRight (D.chartMod y i)) (fun a => (tensoringRight _).map (D.symMod y i a)) (D.symAt_comm y i) fun a => y.s a.1 a.2 i) rfl rfl

theorem isFredholmWord_cx [NeZero N] [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing Q] [IsArtinianRing Q] (f : A →+* Q) (ok : y.Ok) (le : V.set ⊆ wild p _) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x)
    (nu : ¬ IsUnit (p : A)) (un : IsUnit (p : Q)) : IsFredholmWord p (f.comp x) (fun i => compactInductionFunctor (R i.1) V.set (V.J N)) (Find.cx V y (f.comp x)) := by
  obtain ⟨g, h⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.blk_model D ok (.inl rfl) (Find.blk N V) le (V.J N) V.isCompactOpenSubgroupAt_J
  exact isFredholmWord_comp_functors f (fun j => (ok.ring j).nil) ae nu un (fun i => par D.X (wild p _) (D.stageCharacter₂ y i) (Find.blk N V)) (fun i => tensorRight (D.chartMod y i))
    (fun i => chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) ((⊥ : ℕ → Set _) i.2)) (ArtinAllFieldsProofs.BlockStagewiseFiniteness.blkFun D y ⊥ (Find.blk N V))
    (D.symAt y) (D.symAt_comm y) (fun i a => y.s a.1 a.2 i) (fun _ => rfl) (g := g) h rfl rfl rfl

end ArtinAllFields.EF.An.RieszTheory
