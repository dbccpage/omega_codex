import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.ReducedSuspensionSpectrum
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.BoundarySplitting
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.FixedLoci
import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.PermutationModulesRange
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.StableRange
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.ShiftsAndRoofs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

open Twist (IsPerm cv)
variable {Γ κ : Type} [Group Γ] [Field κ] {X Y Z : KSp κ (SingleObj Γ)} {t : Bool} {j : ℤ}
local notation "χ" => Units.coeHom κ

lemma faithful_coe : Tr.Faithful χ := fun a h => Ne.isUnit (by simpa [sub_eq_zero] using h)

section
variable {F G : GSp ⥤ ChainComplex (ModuleCat.{0} κ) ℕ}

def tw (F : GSp ⥤ ChainComplex (ModuleCat.{0} κ) ℕ) : KSp κ (SingleObj Γ) ⥤ SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} κ) ℕ :=
  Functor.curry ⋙ each _ (each _ F ⋙ cv χ)

def twMap (α : F ⟶ G) : tw (Γ := Γ) F ⟶ tw G :=
  Functor.whiskerLeft _ ((Functor.whiskeringRight _ _ _).map (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map α) _))

lemma on_twMap (α : F ⟶ G) (hF : ∀ X : SingleObj κˣ ⥤ GSp, IsPerm (X ⋙ F)) (hG : IsPerm G) (X : KSp κ (SingleObj Γ))
    (h : ∀ o (i : ℕ), j - 2 ≤ -i → QuasiIsoAt (α.app (X.obj o)) i) : IsComplexIsoAtDegree t ((twMap α).app X) j := by
  have H (k : ℤ) (hk : j - 1 ≤ k) : IsComplexIsoAtDegree false ((twMap α).app X) k := on_false.2 fun i hi o => by
    have := Twist.connected_map_twisted_coinvariants (c := i + 2) faithful_coe (hF _) (hG.comp _) (Functor.whiskerLeft ((Functor.curry.obj X).obj o) α)
      (.of_isIso fun l _ => (quasiIsoAt_iff_isIso_homologyMap _ _).1 (h (o, .star _) l (by omega)))
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).2 (this.isIso i (by omega))
  cases t
  exacts [H j (by omega), on_true H]

lemma isPerm_raise (h : IsPerm F) : IsPerm (F ⋙ StableRange.raise κ) := by
  rintro (_ | n)
  exacts [⟨(Functor.const _).obj Empty, fun _ => Module.Basis.empty (ι := Empty) PUnit, fun _ s => Empty.elim s⟩, h n]

lemma on_raise (F : GSp ⥤ ChainComplex (ModuleCat.{0} κ) ℕ) (f : X ⟶ Y) : IsComplexIsoAtDegree t ((tw F).map f) (j + 1) ↔ IsComplexIsoAtDegree t ((tw (F ⋙ StableRange.raise κ)).map f) j := by
  let r (X : KSp κ (SingleObj Γ)) : Raised ((pack κ _ _).obj ((tw F).obj X)) ((pack κ _ _).obj ((tw (F ⋙ StableRange.raise κ)).obj X)) :=
    ⟨fun _ => Iso.refl _, fun _ => (Category.id_comp _).trans (Category.comp_id _).symm,
      Functor.isZero _ fun _ => ModuleCat.isZero_iff_subsingleton.2 ⟨by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩; rfl⟩⟩
  exact (r X).at (r Y) ((pack κ _ _).map ((tw F).map f)) ((pack κ _ _).map ((tw (F ⋙ StableRange.raise κ)).map f))
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
end

structure Ok (t : Bool) (f : X ⟶ Y) (j : ℤ) : Prop where
  out : IsComplexIsoAtDegree t ((tw (ch κ)).map f) j

lemma Ok.right {f : X ⟶ Y} {g : Y ⟶ Z} (h : Ok t g j) : Ok t (f ≫ g) j ↔ Ok t f j :=
  ⟨fun ⟨k⟩ => ⟨by rwa [Functor.map_comp, h.out.right] at k⟩, fun ⟨k⟩ => ⟨by rwa [Functor.map_comp, h.out.right]⟩⟩

lemma Ok.left {f : X ⟶ Y} {g : Y ⟶ Z} (h : Ok t f j) (k : Ok t (f ≫ g) j) : Ok t g j := ⟨by rw [← h.out.left, ← Functor.map_comp]; exact k.out⟩

lemma Ok.deloop {f : X ⟶ Y} (h : Ok t f (j + 1)) : Ok t (Functor.whiskerRight f deloop) j := by
  obtain ⟨τ, hτ⟩ := exists_raise_deloop κ
  have H (X : KSp κ (SingleObj Γ)) : IsComplexIsoAtDegree t ((twMap τ).app X) j :=
    on_twMap τ (isPerm_raise (Twist.isPermutation_chains κ)).comp ((Twist.isPermutation_chains κ).comp _) X fun _ i _ => (hτ _).quasiIsoAt i
  have key (D : GSp ⥤ GSp) (F) : IsComplexIsoAtDegree t ((tw (D ⋙ F)).map f) j → IsComplexIsoAtDegree t ((tw F).map (Functor.whiskerRight f D)) j := id
  exact ⟨key _ _ ((on_nat _ f (H X) (H Y)).1 ((on_raise _ f).1 h.out))⟩

variable [Nontriv (Units.coeHom κ)]

lemma ok_of_isTight {B : UnitsActionSSetDiagram κ (SingleObj Γ)} (f : B ⋙ free ⟶ Y) (hf : ∀ n, IsTight ((scalarActionTerm n).map f))
    (hY : (∀ o n, StableRange.Lin ((Y.obj o).obj n)) ∨ ∃ (Z : KSp κ _) (N : ℕ), Y = Z ⋙ iteratedDeloop N ∧ 4 - 2 * N ≤ j) : Ok t f j := by
  obtain ⟨σ, h₁, h₂⟩ := exists_stableRangeL κ
  have H := on_twMap (Γ := Γ) (t := t) (j := j) σ (fun X n => perm_red κ (X ⋙ (evaluation _ _).obj (op ⦋n⦌))) (Twist.isPermutation_chains κ)
  refine ⟨(on_nat _ f (H _ fun o i _ => (h₁ _ (StableRange.lin_free (B.obj o))).quasiIsoAt i) (H _ fun o i hi => ?_)).1 (on_of_quasiIso fun o => ?_)⟩
  · obtain h | ⟨Z, N, rfl, h⟩ := hY
    exacts [(h₁ _ (h o)).quasiIsoAt i, h₂ N _ i (by omega)]
  · have h (n) : IsIso ((((tw (reducedChains κ)).map f).app o).f n) := (hf n).isIso χ
    have := Hom.isIso_of_components (((tw (reducedChains κ)).map f).app o)
    infer_instance

lemma exists_suspension_map_deloop {U : SimplicialGSet (Γ × κˣ)} (hZ : ∀ o, Reduced (Z.obj o)) (f : toK.obj U ⋙ free ⟶ Z) :
    ∃ g : toK.obj (unreducedSuspension U) ⋙ free ⟶ Z ⋙ deloop, ∀ t j, Ok t f (j + 1) → Ok t g j := by
  obtain ⟨g, rfl⟩ := exists_reducedFree hZ f
  obtain ⟨s, hs⟩ := exists_tight_suspensionMap U
  exact ⟨s ≫ Functor.whiskerRight g deloop, fun t j h =>
    ((ok_of_isTight _ (tight_reducedFree _) (.inl fun _ => lin_reducedFree _)).left h).deloop.right.2 (ok_of_isTight s hs (.inl fun _ => lin_deloop_reducedFree _))⟩

lemma exists_level {U : SimplicialGSet (Γ × κˣ)} (hZ : ∀ o, Reduced (Z.obj o)) (f : toK.obj U ⋙ free ⟶ Z) : ∃ (T : _) (g : U ⟶ T) (e : toK.obj T ⋙ free ⟶ Z),
    Functor.whiskerRight (toK.map g) free ≫ e = f ∧ ∀ n, IsTight ((scalarActionTerm n).map e) := by
  classical
  let o : SingleObj Γ × SingleObj κˣ := (.star _, .star _)
  have key (X : SingleObj κˣ ⥤ GammaSet₂) (h : ∀ x y : (X.obj (.star _)).obj .nil, x = y) (S : Set (_ × Option Unit)) (hS : ∀ x, (x, none) ∈ S) :
      Tight (fun a x => (redAct X a x.1, x.2)) (redAct X) S (bases _) fun x => (X.obj _).map (StableRange.pnt (K := .one) x.2) x.1 := by
    have h₁ (a) : ∀ x ∈ bases _, redAct X a x = x := by
      rintro _ ⟨x, rfl⟩; exact (NatTrans.naturality_apply _ _ _).trans (congrArg _ (h _ _))
    have h₂ (a : κˣ) : Function.Injective (redAct X a) := ((asIso (X.map (ar a))).app .one).toEquiv.injective
    refine ⟨fun x => if x ∈ bases _ then none else some (x, some ()), fun x a => ?_, by simp, fun x s e => ?_, ?_⟩
    · by_cases h : x ∈ bases _
      exacts [by simp [h, h₁ a x h], by simpa [h] using fun k => h (Set.mem_of_eq_of_mem (h₂ a (h₁ a (redAct X a x) k)).symm k)]
    · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 e; exact (X.obj _).map_id_apply .one x
    · rintro ⟨x, _ | k⟩
      exacts [.inl (hS x), .inr ((_root_.em (x ∈ bases _)).imp (fun h a => by simp [h₁ a x h]) fun h => ⟨x, if_neg h⟩)]
  refine ⟨ofK (Z ⋙ level .one), ⟨fun {n} x => ((f.app o).app (op n)).app .one (x, some ()),
      fun θ x => congrArg (·.app .one (x, some ())) ((f.app o).naturality θ.op),
      fun {n} g x => congrArg (fun u => (u.app (op n)).app .one (x, some ())) (f.naturality (X := o) (Y := o) g)⟩,
    (Functor.whiskerLeft Z assembly :), NatTrans.ext (funext fun o => GSp.hom_ext fun n K x => ?_), fun n => ?_⟩
  · exact (types_congr_hom (((f.app o).app n).naturality (StableRange.pnt (K := K) x.2)) (x.1, some ())).symm
  · exact key ((scalarActionTerm n).obj Z) (StableRange.red_eq (hZ o) _) _ fun x => ⟨(x, none), rfl⟩

def FixUp (M : ℕ) (U B : SimplicialGSet (Γ × κˣ)) : Prop := ∀ g : Γ, g ≠ 1 → ∀ (Λ R : Type) [CommGroup Λ] [CommRing R] (ρ : Λ →* Γ),
  (∀ t, Commute g (ρ t)) → ∀ ψ : κˣ →* R, Nontriv ψ → Shifted M (fixedLocusHomology ψ (toK.obj U) g ρ) (fixedLocusHomology ψ (toK.obj B) g ρ)

lemma FixUp.succ {M : ℕ} {U V B : SimplicialGSet (Γ × κˣ)} (h : FixUp M U V) {u : unreducedSuspension V ⟶ B} (hu : RelFree u) : FixUp (M + 1) U B :=
  fun g hg Λ R _ _ ρ hρ ψ hψ => (h g hg Λ R ρ hρ ψ hψ).trans (hu.shifted ψ hρ hg)

lemma exists_toCs : ∃ α : toK ⋙ each _ free ⋙ tw (Γ := Γ) (ch κ) ⟶ EquivariantTwistedChains, ∀ U o, QuasiIso ((α.app U).app o) := by
  obtain ⟨α, hα⟩ := exists_quasiIso_twistedChains_free_of_isUnit χ faithful_coe
  have key (E : SSet.{0} ⥤ GSp) (F) (G : Tr.Space κˣ ⥤ ChainComplex (ModuleCat.{0} κ) ℕ)
      (α : each _ E ⋙ F ⟶ Action.FunctorCategoryEquivalence.inverse ⋙ G) (h : ∀ Y, QuasiIso (α.app Y)) :
      ∃ β : toK ⋙ each _ E ⋙ Functor.curry ⋙ each (SingleObj Γ) F ⟶ toK ⋙ spaces _ ⋙ each _ G, ∀ U o, QuasiIso ((β.app U).app o) :=
    ⟨(Functor.whiskerLeft (toK ⋙ Functor.curry) ((Functor.whiskeringRight (SingleObj Γ) _ _).map α) :), fun _ _ => h _⟩
  exact key _ _ _ α hα

lemma ok_whiskerRight_free_iff {U V : SimplicialGSet (Γ × κˣ)} (g : U ⟶ V) : Ok t (Functor.whiskerRight (toK.map g) free) j ↔ IsComplexIsoAtDegree t (EquivariantTwistedChains.map g) j := by
  refine Iff.trans ⟨Ok.out, Ok.mk⟩ ?_
  obtain ⟨α, hα⟩ := exists_toCs (Γ := Γ) (κ := κ)
  generalize tw (Γ := Γ) (ch κ) = F at *
  exact on_nat α g (on_of_quasiIso (hα U)) (on_of_quasiIso (hα V))

lemma Dim.exactAt {U : SimplicialGSet (Γ × κˣ)} {d i : ℕ} (h : Dim U d) (hi : d < i) (o) : (((tw (ch κ)).obj (toK.obj U ⋙ free)).obj o).ExactAt i := by
  obtain ⟨α, hα⟩ := exists_toCs (Γ := Γ) (κ := κ)
  generalize tw (Γ := Γ) (ch κ) = F at *
  exact (exactAt_iff_of_quasiIsoAt ((α.app U).app o) i).2 ((exactAt_iff_isZero_homology _ _).2 (h.isZero χ hi))

theorem exists_cells {U : SimplicialGSet (Γ × κˣ)} {d : ℕ} (hU : Dim U d) (hZ : ∀ o, Reduced (Z.obj o)) (f : toK.obj U ⋙ free ⟶ Z)
    (hf : ∀ t, ∀ j ≤ -(d : ℤ), Ok t f j) : ∃ (N e : ℕ) (B : _) (g : toK.obj B ⋙ free ⟶ Z ⋙ iteratedDeloop N), Dim B e ∧ FixUp N U B ∧
      ∀ o, QuasiIso (((tw (ch κ)).map g).app o) := by
  have red (N o) : Reduced ((Z ⋙ iteratedDeloop N).obj o) := (hZ o).iteratedDeloop N
  have h (N : ℕ) : ∃ (V : _) (g : toK.obj V ⋙ free ⟶ Z ⋙ iteratedDeloop N), Dim V (d + N) ∧ FixUp N U V ∧ ∀ t, ∀ j ≤ -(d + N : ℤ), Ok t g j := by
    induction N with
    | zero => exact ⟨U, f, hU, fun _ _ _ _ _ _ _ _ _ _ => ⟨by simp, fun _ => ⟨.refl _⟩⟩, hf⟩
    | succ N ih =>
      obtain ⟨V, g, h₁, h₂, h₃⟩ := ih
      obtain ⟨g', h⟩ := exists_suspension_map_deloop (red N) g
      exact ⟨unreducedSuspension V, g', dim_mappingCylinder_succ _ _ h₁ (dim_pt _) (dim_pt _), h₂.succ (u := 𝟙 _) ⟨fun _ _ _ => id, fun _ y _ _ => .inr ⟨y, rfl⟩⟩,
        fun t j _ => h t j (h₃ t _ (by omega))⟩
  obtain ⟨N, hN⟩ := exists_gt (d + 6)
  obtain ⟨V, g, h₁, h₂, h₃⟩ := h N
  obtain ⟨g', hg'⟩ := exists_suspension_map_deloop (red N) g
  obtain ⟨T, g, e, rfl, he⟩ := exists_level (red N) g
  have he (t) (j : ℤ) (h : 4 - 2 * N ≤ j) : Ok t e j := ok_of_isTight e he (.inr ⟨Z, N, rfl, h⟩)
  obtain ⟨B, T', r, u, b, hB, hu, hr, hb⟩ := trim g h₁ fun j _ _ => (ok_whiskerRight_free_iff g).1 ((he _ j (by omega)).right.1 (h₃ _ j (by omega)))
  obtain ⟨k, hk⟩ := exists_suspension_map_deloop (red N) (Functor.whiskerRight (toK.map r) free ≫ e)
  refine ⟨N + 1, d + N + 2, B, ?_⟩
  rw [show Z ⋙ iteratedDeloop (N + 1) = (Z ⋙ iteratedDeloop N) ⋙ deloop from rfl]
  refine ⟨Functor.whiskerRight (toK.map b) free ≫ k, hB, h₂.succ hu, fun o => ⟨fun i => ?_⟩⟩
  rcases le_or_gt i (d + N + 2) with hi | hi
  · exact on_false.1 ((hk _ (-i) ((he _ _ (by omega)).right.2 ((ok_whiskerRight_free_iff r).2 (hr _)))).right.2 ((ok_whiskerRight_free_iff b).2 (hb _ (by omega)))).out i rfl o
  · have := on_false.1 (hg' _ (-i) (h₃ _ _ (by omega))).out i rfl o
    rw [quasiIsoAt_iff_exactAt _ _ ((dim_mappingCylinder_succ _ _ h₁ (dim_pt _) (dim_pt _)).exactAt (by omega) o)] at this
    exact (quasiIsoAt_iff_exactAt _ _ (hB.exactAt hi o)).2 this

end ArtinAllFields.GammaSpaceModel.Cell
