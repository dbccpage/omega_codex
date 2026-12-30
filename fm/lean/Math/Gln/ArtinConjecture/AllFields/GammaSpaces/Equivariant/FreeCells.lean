import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.StableRange
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {I J : Type} [SmallCategory I] [SmallCategory J]
  {Γ Λ : Type} [Group Γ] [CommGroup Λ]

def Cell.iteratedSuspension (N : ℕ) : GSp ⥤ GSp := N.rec (𝟭 _) fun _ F => F ⋙ susp 1

theorem IsShift.iteratedSuspension (h : IsShift p κ 1 ((Functor.const I).obj (susp 1))) (N : ℕ) : IsShift p κ N ((Functor.const I).obj (Cell.iteratedSuspension N)) := by
  have e (F G : GSp ⥤ GSp) : GammaSpaceModel.andThen ((Functor.const I).obj F) ((Functor.const I).obj G) = (Functor.const I).obj (F ⋙ G) :=
    Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (show 𝟙 F ◫ 𝟙 G = 𝟙 (F ⋙ G) by ext : 2; simp)
  induction N with
  | zero => exact isShift_id
  | succ N ih => have := ih.andThen h; rwa [e] at this

theorem Cell.eqv_comp {R : Type} [CommRing R] {X Y Z : GSp} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEqv R f) (hg : IsEqv R g) : IsEqv R (f ≫ g) := by
  unfold IsEqv at *; rw [Functor.map_comp]; infer_instance

theorem Cell.exists_stableEquiv_iteratedSuspension_iteratedDeloop {X Z : I ⥤ GSp} (hZ : ∀ i, Reduced (Z.obj i)) {s : X ⟶ Z} (hs : stableHomologyEquivalences p _ s) (N : ℕ) :
    ∃ t : X ⋙ iteratedSuspension N ⟶ Z ⋙ iteratedDeloop N, stableHomologyEquivalences p _ t := by
  have h {X Z : I ⥤ GSp} (hZ : ∀ i, Reduced (Z.obj i)) (s : X ⟶ Z) (hs : stableHomologyEquivalences p _ s) : ∃ t : X ⋙ susp 1 ⟶ Z ⋙ deloopSphere 1, stableHomologyEquivalences p _ t :=
    ⟨Functor.whiskerRight s _ ≫ ⟨fun i => toDeloopSphere 1 (hZ i), fun i j f => toDeloopSphere_naturality 1 (hZ i) (hZ j) (Z.map f)⟩,
      fun i => eqv_comp ((isEqv_susp_iff _ 1 _).2 (hs i)) (isEqv_toDeloopSphere _ 1 (hZ i))⟩
  induction N with
  | zero => exact ⟨s, hs⟩
  | succ N ih => exact ih.elim fun t ht => (h (fun i => (hZ i).iteratedDeloop N) t ht :)

theorem Approx.exists_model (hp : p ≠ 2) {Y : UnitsActionSSetDiagram κ (SingleObj Γ)} {X : KSp κ (SingleObj Γ)} (hY : Tr.FinDim (space Y))
    (h : Approx p (𝟭 _) Y X) : ∃ (N : ℕ) (B : UnitsActionSSetDiagram κ (SingleObj Γ)), Tr.FinDim (space B) ∧ Models p B (X ⋙ Cell.iteratedSuspension N) ∧
      ∃ M, ∀ (g : Γ), g ≠ 1 → ∀ (Λ R : Type) [CommGroup Λ] [CommRing R] (ρ : Λ →* Γ), (∀ t, Commute g (ρ t)) →
        ∀ χ : κˣ →* R, IsTeich p χ → Shifted M (fixedLocusHomology χ Y g ρ) (fixedLocusHomology χ B g ρ) := by
  have h₁ : (-1 : κˣ) ≠ 1 := fun h => Ring.neg_one_ne_one_of_char_ne_two (R := κ) (by rwa [ringChar.eq κ p]) (congrArg Units.val h)
  have : Cell.Nontriv (Units.coeHom κ) := ⟨_, Cell.faithful_coe _ h₁⟩
  obtain ⟨Z₀, f, s, hs, hf⟩ := h
  obtain ⟨Z, r, hZ, hr⟩ : ∃ (Z : _) (r : Z₀ ⟶ Z), (∀ o, Reduced (Z.obj o)) ∧ stableHomologyEquivalences p _ r := by
    obtain ⟨F, η, h⟩ := exists_reduction
    exact ⟨Z₀ ⋙ F, (Functor.whiskerLeft Z₀ η :), fun _ => (h _).1, fun o => (h (Z₀.obj o)).2.of_algebra ℤ _⟩
  have hf : ConeFiniteProjDim ((diagramTwistedChains (Units.coeHom κ) _).map f) := by generalize diagramTwistedChains (Units.coeHom κ) (SingleObj Γ) = F at *; exact hf
  have hf := (ConeFiniteProjDim.comp_iff_right hf).2 (finPd_of_quasiIso (quasiIso_twistedChainDiagram_map hr))
  have e : diagramTwistedChains (Units.coeHom κ) (SingleObj Γ) = Cell.tw (ch κ) := rfl
  rw [← Functor.map_comp, e] at hf
  obtain ⟨U, rfl⟩ : ∃ U, Cell.toK.obj U = Y := ⟨_, Cell.toK_ofK Y⟩
  obtain ⟨a, ha⟩ := (Cell.finDim_iff (X := U)).1 hY
  obtain ⟨b, hb⟩ := hf.quasiIsoAt
  obtain ⟨c, hc⟩ := hf
  obtain ⟨N, d, B, g, hB, hN, hg⟩ := Cell.exists_cells (d := a + b + c.natAbs + 1) (ha.mono (by omega)) hZ (f ≫ r) (by
    rintro (_ | _) j hj
    exacts [⟨Cell.on_false.2 fun i _ => hb i (by omega)⟩, ⟨hc j (by omega)⟩])
  obtain ⟨t, ht⟩ := Cell.exists_stableEquiv_iteratedSuspension_iteratedDeloop (p := p) hZ (s := s ≫ r) (fun i => Cell.eqv_comp (hs i) (hr i)) N
  rw [← e] at hg
  exact ⟨N, Cell.toK.obj B, Cell.finDim_iff.2 ⟨d, hB⟩, ⟨_, g, t, ht, hg⟩, N, fun g hg Λ R _ _ ρ hρ χ hχ => hN g hg Λ R ρ hρ χ ⟨_, hχ.faithful _ h₁⟩⟩

end ArtinAllFields.GammaSpaceModel
