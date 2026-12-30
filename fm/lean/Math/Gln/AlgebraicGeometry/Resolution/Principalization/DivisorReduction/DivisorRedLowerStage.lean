import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedNonSurjBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedSmoothBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

def SmoothPullbackBelow (n : ℕ) (L : Principalization.{u}) : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        IsPullbackSeq h (L ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
          (L T).toBlowupSeq

theorem smoothPullbackBelow_of_isMaxOrderRedSpec (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) : SmoothPullbackBelow n L := by
  intro T hV hdim Y q h hsm hq E' hBE hV' hdim'
  have := hsm
  exact hL.smooth_pullback T hV hdim Y q h hq E' hBE hV' hdim'

theorem isPullbackSeq_of_length_eq_zero (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSeq X')
    (B : BlowupSeq X) (hB' : B'.length = 0) (hB : B.length = 0) : IsPullbackSeq φ B' B := by
  unfold IsPullbackSeq
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structMap 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structMap 0))).symm).hom ≫
          Limits.pullback.fst φ (B.structMap 0) = B'.structMap 0
      simp [BlowupSeq.structMap_zero]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem ofSeq_down_aux {X : Scheme.{u}} (s : BlowupSeq X) :
    ∀ (j i : ℕ) (h : i ≤ j), (BlowupData.ofSeq s).toSeq.down h = s.down h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (BlowupSeq.down_self _ h).trans (BlowupSeq.down_self s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (BlowupSeq.down_self _ h).trans (BlowupSeq.down_self s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (BlowupData.ofSeq s).toSeq.down (Nat.le_succ k) = s.down (Nat.le_succ k) := by
        have e1 : (BlowupData.ofSeq s).toSeq.blowupMap k = s.blowupMap k :=
          (BlowupData.toSeq_blowupMap (BlowupData.ofSeq s) k).trans (BlowupData.ofSeq_map s k)
        exact ((BlowupSeq.blowupMap_eq_down _ k).symm.trans e1).trans
          (BlowupSeq.blowupMap_eq_down s k)
      have E1 : (BlowupData.ofSeq s).toSeq.down h
          = (BlowupData.ofSeq s).toSeq.down (Nat.le_succ k) ≫
            (BlowupData.ofSeq s).toSeq.down hik :=
        (BlowupSeq.down_trans _ hik (Nat.le_succ k)).symm
      have E2 : s.down h = s.down (Nat.le_succ k) ≫ s.down hik :=
        (BlowupSeq.down_trans s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (BlowupData.ofSeq s).toSeq.down hik) hb
      have c2 := congrArg (fun g => s.down (Nat.le_succ k) ≫ g) (ih i hik)
      exact E1.trans ((c1.trans c2).trans E2.symm)

private theorem ofSeq_down {X : Scheme.{u}} (s : BlowupSeq X) {i j : ℕ} (h : i ≤ j) :
    (BlowupData.ofSeq s).toSeq.down h = s.down h :=
  ofSeq_down_aux s j i h

private theorem ofSeq_tower_eq {X : Scheme.{u}} (s : BlowupSeq X) :
    (BlowupData.ofSeq s).toSeq.tower = s.tower := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (BlowupData.ofSeq s).toSeq.tower.map f
      = (BlowupData.ofSeq s).toSeq.down (leOfHom f.unop) := by
    rw [BlowupSeq.down_def, hf]
  have h2 : s.tower.map f = s.down (leOfHom f.unop) := by
    rw [BlowupSeq.down_def, hf]
  have key : (BlowupData.ofSeq s).toSeq.tower.map f = s.tower.map f :=
    h1.trans ((ofSeq_down s (leOfHom f.unop)).trans h2.symm)
  have hid : s.tower.map f
      = 𝟙 (s.tower.obj a) ≫ s.tower.map f ≫ 𝟙 (s.tower.obj b) := by
    simp
  exact key.trans hid

private theorem blowupSeq_eq_of_tower_eq {X : Scheme.{u}} (s t : BlowupSeq X)
    (ht : s.tower = t.tower) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have hiso' : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq hiso'
  obtain rfl := eq_of_heq hc'
  rfl

private theorem ofSeq_toSeq_eq {X : Scheme.{u}} (s : BlowupSeq X) :
    (BlowupData.ofSeq s).toSeq = s :=
  blowupSeq_eq_of_tower_eq _ _ (ofSeq_tower_eq s) rfl (HEq.refl _) (HEq.refl _)

theorem isPullbackSeq_ofMarkedSeq_of_isPullbackSeq (A B : MarkedTriple.{u})
    (φ : A.scheme ⟶ B.scheme) (sA : A.Seq) (sB : B.Seq)
    (hs : IsPullbackSeq φ sA.toBlowupSeq sB.toBlowupSeq) :
    IsPullbackSeq φ (MarkedBlowupData.ofMarkedSeq sA).toBlowupData.toSeq
      (MarkedBlowupData.ofMarkedSeq sB).toBlowupData.toSeq := by
  have hA : (MarkedBlowupData.ofMarkedSeq sA).toBlowupData.toSeq = sA.toBlowupSeq :=
    ofSeq_toSeq_eq _
  have hB : (MarkedBlowupData.ofMarkedSeq sB).toBlowupData.toSeq = sB.toBlowupSeq :=
    ofSeq_toSeq_eq _
  rw [hA, hB]
  exact hs

private theorem markedTriple_ideal_congr {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@MarkedTriple.mk k inst X p I₁ m E) = (@MarkedTriple.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem isPullbackSeq_principalization_congr (L : Principalization.{u})
    {X : Scheme.{u}} (B : BlowupSeq X) (S S' : MarkedTriple.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : IsPullbackSeq φ (L S).toBlowupSeq B) :
    IsPullbackSeq φ' (L S').toBlowupSeq B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem lowerStage_pullback (n : ℕ) (L : Principalization.{u})
    (hL : SmoothPullbackBelow n L) (hbc : DivisorRedStep.BaseChangeFacts.{u})
    (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (hsm : AlgebraicGeometry.Smooth h) (hq : h ≫ T.structMap = q)
    (E' : List Y.IdealSheafData) (hjE : j < E'.length)
    (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (E₀' : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (hEq : MarkedTriple.BoundaryEquiv
      (List.take (E'.length - 1) (E₀'.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hVS : (DivisorRedStep.lowerTriple T j hj I₀ E₀).Valid)
    (hdS : (DivisorRedStep.lowerTriple T j hj I₀ E₀).dim < n)
    (hVS' : (DivisorRedStep.lowerTriple ((T.pullbackAlong Y q h).withBoundary E') j hjE
      I₀' E₀').Valid)
    (hdS' : (DivisorRedStep.lowerTriple ((T.pullbackAlong Y q h).withBoundary E') j hjE
      I₀' E₀').dim < n) :
    IsPullbackSeq (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      (L (DivisorRedStep.lowerTriple ((T.pullbackAlong Y q h).withBoundary E') j hjE
        I₀' E₀')).toBlowupSeq
      (L (DivisorRedStep.lowerTriple T j hj I₀ E₀)).toBlowupSeq := by
  have := hsm
  have hsm0 : AlgebraicGeometry.Smooth
      (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) :=
    hbc.smooth_of_isPullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hjE⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hjE⟩).subschemeι h
      (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      ((hbc.isPullback_inducedHom T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hjE⟩) hD).flip) hsm
  have hic : (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, hjE⟩).subschemeι ≫ h :=
    DivisorRedStep.inducedHom_comp h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
  have a1 : (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
      = ((DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap :=
    (Category.assoc _ _ _).symm
  have a2 : ((DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap
      = ((E'.get ⟨j, hjE⟩).subschemeι ≫ h) ≫ T.structMap :=
    congrArg (fun g => g ≫ T.structMap) hic
  have a3 : ((E'.get ⟨j, hjE⟩).subschemeι ≫ h) ≫ T.structMap
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ (h ≫ T.structMap) := Category.assoc _ _ _
  have a4 : (E'.get ⟨j, hjE⟩).subschemeι ≫ (h ≫ T.structMap)
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, hjE⟩).subschemeι ≫ g) hq
  have hq₀ : (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (DivisorRedStep.lowerTriple T j hj I₀ E₀).structMap
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans a4))
  have hIdeal : ((DivisorRedStep.lowerTriple T j hj I₀ E₀).ideal).comap
      (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      = I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι := by
    rw [hI]
    exact DivisorRedStep.comap_inducedHom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD I₀
  have heq : (((DivisorRedStep.lowerTriple T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j))))
      = DivisorRedStep.lowerTriple ((T.pullbackAlong Y q h).withBoundary E') j hjE I₀' E₀' :=
    markedTriple_ideal_congr hIdeal
  have hBE₀ : MarkedTriple.BoundaryEquiv
      (((DivisorRedStep.lowerTriple T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (E₀'.eraseIdx j))) :=
    (DivisorRedStep.boundaryEquiv_comap_subschemeι h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hjE⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (E₀'.eraseIdx j)) hEq).symm
  have hV₀ : ((((DivisorRedStep.lowerTriple T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j))))).Valid := by
    rw [heq]; exact hVS'
  have hd₀ : ((((DivisorRedStep.lowerTriple T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (E₀'.eraseIdx j))))).dim < n := by
    rw [heq]; exact hdS'
  have hmain := hL (DivisorRedStep.lowerTriple T j hj I₀ E₀) hVS hdS
    (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
    (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
      (List.take (E'.length - 1) (E₀'.eraseIdx j))) hBE₀ hV₀ hd₀
  exact isPullbackSeq_principalization_congr L
    (L (DivisorRedStep.lowerTriple T j hj I₀ E₀)).toBlowupSeq _ _ heq _ _
    (HEq.refl (DivisorRedStep.lowerBaseChange T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)) hmain

theorem lowerStagePullbackBaseChange_of_smoothPullbackBelow
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u})
    (hdt : DivisorRedStep.DegenerateTransversalFacts.{u})
    (n : ℕ) (L : Principalization.{u}) (j : ℕ) (hL : SmoothPullbackBelow n L) :
    DivisorRedStep.LowerStagePullbackBaseChange n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO hDB hj hcs Y q h hsm hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZc
      hZ'
    have := hsm
    have hIc : DivisorRedStep.lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E')
        = (DivisorRedStep.lowerIdealPre T j hj).comap h := by
      rw [DivisorRedStep.lowerIdealTop_withBoundary T Y q h E']
      exact (hdt.lowerIdealPre_comap_eq_lowerIdealTop_comap T hV hO j hj Y h hZc).symm
    have hEc : MarkedTriple.BoundaryEquiv
        (List.take (E'.length - 1)
          ((DivisorRedStep.lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((DivisorRedStep.lowerBdryPre T j hj).eraseIdx j))) :=
      (DivisorRedStep.boundaryEquiv_lowerBdryTop T j hj Y q h E' hBE htake hjE).trans
        (hdt.boundaryEquiv_lowerBdryPre_comap_lowerBdryTop_comap T hV j hj Y h hZc).symm
    exact lowerStage_pullback n L hL hbc T j hj (DivisorRedStep.lowerIdealPre T j hj)
      (DivisorRedStep.lowerBdryPre T j hj) Y q h hsm hq E' hjE
      (DivisorRedStep.get_eq_comap T j hj Y q h E' hjE htake)
      (DivisorRedStep.lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorRedStep.lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E'))
      hIc hEc
      (hfacts.valid_lowerPre T hV hO hDB j hj hZ)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)) hdim)
      (hfacts.valid_lowerTop ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ')
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorRedStep.lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E'))
        (DivisorRedStep.lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E'))) hdim')
  · intro T hV hdim hO hDB hj hcs Y q h hsm hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZ'
    have := hsm
    exact lowerStage_pullback n L hL hbc T j hj (DivisorRedStep.lowerIdealTop T)
      (DivisorRedStep.lowerBdryTop T) Y q h hsm hq E' hjE
      (DivisorRedStep.get_eq_comap T j hj Y q h E' hjE htake)
      (DivisorRedStep.lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorRedStep.lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorRedStep.lowerIdealTop_withBoundary T Y q h E')
      (DivisorRedStep.boundaryEquiv_lowerBdryTop T j hj Y q h E' hBE htake hjE)
      (hfacts.valid_lowerTop T hV hO hDB j hj hZ)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)) hdim)
      (hfacts.valid_lowerTop ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ')
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorRedStep.lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E'))
        (DivisorRedStep.lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E'))) hdim')
  · intro T hV hdim hO hDB hj hcs Y q h hsm hq E' hBE htake hV' hdim' hO' hDB' hjE hcs' hZ hZc
      hZ'
    have := hsm
    have hZ'' : DivisorRedStep.preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact lowerStage_pullback n L hL hbc T j hj (DivisorRedStep.lowerIdealPre T j hj)
      (DivisorRedStep.lowerBdryPre T j hj) Y q h hsm hq E' hjE
      (DivisorRedStep.get_eq_comap T j hj Y q h E' hjE htake)
      (DivisorRedStep.lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
      (DivisorRedStep.lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
      (hbc.lowerIdealPre_comap T hV Y q h hq E' hBE j hj hjE htake hV' hO hZ')
      (hbc.lowerBdryPre_boundaryEquiv T hV Y q h hq E' hBE j hj hjE htake hV' hO hZ')
      (hfacts.valid_lowerPre T hV hO hDB j hj hZ)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)) hdim)
      (hfacts.valid_lowerPre ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ'')
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorRedStep.lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
        (DivisorRedStep.lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)) hdim')

theorem lowerStagePullbackBaseChange_of_isMaxOrderRedSpec
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hbc : DivisorRedStep.BaseChangeFacts.{u})
    (hdt : DivisorRedStep.DegenerateTransversalFacts.{u})
    (n : ℕ) (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ) :
    DivisorRedStep.LowerStagePullbackBaseChange n L j :=
  lowerStagePullbackBaseChange_of_smoothPullbackBelow hres hfacts hbc hdt n L j
    (smoothPullbackBelow_of_isMaxOrderRedSpec n L O hL)

theorem stepDeletionFacts_of_isPullbackSeq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (L : Principalization.{u}) (j : ℕ)
    (hdel : ∀ (T : MarkedTriple.{u}) (_hV : T.Valid) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').Valid →
        (coSupport T.ideal T.mult).Nonempty →
        coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSeq Y), B'.length = 0 →
          IsPullbackSeq h B' (((kollarRules hres).divisorFamily L j T).toBlowupSeq)) :
    DivisorRedStep.StepDeletionFacts hres L j :=
  { isPullbackSeq_of_coSupport_empty := hdel
    isPullbackSeq_of_length_eq_zero := fun X X' φ B' B hB' hB =>
      isPullbackSeq_of_length_eq_zero X X' φ B' B hB' hB
    isPullbackSeq_ofMarkedSeq := fun A B φ sA sB hs =>
      isPullbackSeq_ofMarkedSeq_of_isPullbackSeq A B φ sA sB hs }

end Hironaka
