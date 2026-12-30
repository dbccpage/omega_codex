import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D]

def subgroupToTopHom (W : Subgroup D) : W →* (⊤ : Subgroup W) where
  toFun x := ⟨x, trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_subgroupToTopHom (W : Subgroup D) : Continuous (subgroupToTopHom W) :=
  Continuous.subtype_mk continuous_id _

theorem surf_top (W : Subgroup D) {R : ℕ} (a b : Fin R → W) (hS : SurfSys p W R a b) :
    SurfSys p (⊤ : Subgroup W) R (fun j => subgroupToTopHom W (a j)) (fun j => subgroupToTopHom W (b j)) := by
  obtain ⟨h2, hrel, hU⟩ := hS
  refine ⟨h2, ?_, ?_⟩
  · have h := congrArg (subgroupToTopHom W) hrel
    rw [map_list_prod, List.map_ofFn, map_one] at h
    rw [← h]
    congr 2
  · intro P _ _ hP α β hαβ
    obtain ⟨t, ⟨ht, hta, htb⟩, hu⟩ := hU P hP α β hαβ
    refine ⟨t.comp (⊤ : Subgroup W).subtype, ⟨ht.comp_continuous continuous_subtype_val, hta, htb⟩, ?_⟩
    rintro s ⟨hs, hsa, hsb⟩
    have h := hu (s.comp (subgroupToTopHom W)) ⟨hs.comp_continuous (continuous_subgroupToTopHom W), hsa, hsb⟩
    ext z
    rw [← h]
    rfl

theorem eq_zero_of_forall_exists_heisenberg_map [IsTopologicalGroup D] (W : Subgroup D) {R : ℕ} (a b : Fin R → W)
    (hS : SurfSys p W R a b) (L : W → ZMod p) (hL : L ∈ locallyConstantHomsZMod p W)
    (h : ∀ L1 ∈ locallyConstantHomsZMod p W, ∃ T : W → ZMod p, ∀ x y, T (x * y) = T x + T y + L x * L1 y) :
    L = 0 := by
  by_contra hne
  have hne' : ∃ x, L x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hS' := surf_top p W a b hS
  obtain ⟨L1, hL1, h1⟩ := exists_dual_intersectionFormModP_eq_one p hS' L hL hne'
  obtain ⟨T, hT⟩ := h L1 hL1
  have hT1 : T 1 = 0 := by
    have e := hT 1 1
    have e2 := hL.2 1 1
    rw [mul_one] at e e2
    have e3 : L 1 = 0 := by linear_combination -e2
    rw [e3, zero_mul] at e
    linear_combination -e
  have h0 : intersectionFormModP p (fun j => subgroupToTopHom W (a j)) (fun j => subgroupToTopHom W (b j)) L L1 = 0 :=
    centralRetractionKillsForm_holds p W R _ _ hS' ⟨L, hL⟩ ⟨L1, hL1⟩
      (fun e => cupExtensionSnd (⟨L, hL⟩ : locallyConstantHomsZMod p W) ⟨L1, hL1⟩ e - T (cupExtensionFst (⟨L, hL⟩ : locallyConstantHomsZMod p W) ⟨L1, hL1⟩ e))
      (fun e e' => by
        simp only [cupExtensionSnd_mul, cupExtensionFst_mul, hT]
        ring)
      (fun s => by simp only [cupExtensionSnd_mk, cupExtensionFst_mk, hT1, sub_zero])
  rw [h0] at h1
  exact zero_ne_one h1

def heisenbergFstHom : grp_Heis p →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' _ _ := rfl
def heisenbergSndHom : grp_Heis p →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd x.b
  map_one' := rfl
  map_mul' _ _ := rfl

def contHomZModToMultiplicative {X : Type} [Group X] [TopologicalSpace X] (l : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) :
    X →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (l x)
  map_one' := by
    have e2 := hl.2 1 1
    rw [mul_one] at e2
    have e3 : l 1 = 0 := by linear_combination -e2
    rw [e3]; rfl
  map_mul' x y := by rw [hl.2]; rfl

theorem mh_isLocallyConstant {X : Type} [Group X] [TopologicalSpace X] (l : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) :
    IsLocallyConstant (contHomZModToMultiplicative p l hl) := hl.1.comp Multiplicative.ofAdd

theorem isPGroup_multiplicative_zmod₃ : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [pow_one]; exact card_multiplicative_zmod p)

theorem free_heis (V : Subgroup D) {R : ℕ} (a : Fin R → V) (hS : FreeSys p V R a)
    (l l2 : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) (hl2 : l2 ∈ locallyConstantHomsZMod p V) :
    ∃ T : V → ZMod p, IsLocallyConstant T ∧ ∀ x y, T (x * y) = T x + T y + l x * l2 y := by
  have := grp_heis_finite p
  obtain ⟨h, ⟨hlc, hh⟩, -⟩ := hS (grp_Heis p) (grp_heis_pgroup p) (fun j => ⟨l (a j), l2 (a j), 0⟩)
  have ea : (heisenbergFstHom p).comp h = contHomZModToMultiplicative p l hl := by
    obtain ⟨t, -, hu⟩ := hS (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₃ p) (fun j => Multiplicative.ofAdd (l (a j)))
    rw [hu ((heisenbergFstHom p).comp h) ⟨hlc.comp (heisenbergFstHom p), fun j => by
      show Multiplicative.ofAdd (h (a j)).a = _
      rw [hh]⟩, hu (contHomZModToMultiplicative p l hl) ⟨mh_isLocallyConstant p l hl, fun j => rfl⟩]
  have eb : (heisenbergSndHom p).comp h = contHomZModToMultiplicative p l2 hl2 := by
    obtain ⟨t, -, hu⟩ := hS (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₃ p) (fun j => Multiplicative.ofAdd (l2 (a j)))
    rw [hu ((heisenbergSndHom p).comp h) ⟨hlc.comp (heisenbergSndHom p), fun j => by
      show Multiplicative.ofAdd (h (a j)).b = _
      rw [hh]⟩, hu (contHomZModToMultiplicative p l2 hl2) ⟨mh_isLocallyConstant p l2 hl2, fun j => rfl⟩]
  have ea' : ∀ x, (h x).a = l x := fun x => Multiplicative.ofAdd.injective (DFunLike.congr_fun ea x)
  have eb' : ∀ x, (h x).b = l2 x := fun x => Multiplicative.ofAdd.injective (DFunLike.congr_fun eb x)
  refine ⟨fun x => (h x).c, hlc.comp _, fun x y => ?_⟩
  show (h (x * y)).c = (h x).c + (h y).c + l x * l2 y
  rw [map_mul, grp_heis_mul, ← ea' x, ← eb' y]
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
