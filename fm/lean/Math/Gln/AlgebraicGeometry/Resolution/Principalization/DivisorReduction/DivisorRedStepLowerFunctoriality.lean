import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransformOffCenter
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

private theorem map_comap_id {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem take_eraseIdx_append {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem take_eraseIdx_self {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem top_pow_idealSheaf {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem twist_comap_of_isEffectiveCartier {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (hcart : IsEffectiveCartier F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    twist (A.comap g) F' m = (twist A F m).comap g := by
  have hdown : F ^ m * twist A F m = A := pow_mul_twist A F m hex
  have hup : F' ^ m * (twist A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul_res, hdown]
  have hup2 : F' ^ m * twist (A.comap g) F' m = A.comap g :=
    pow_mul_twist (A.comap g) F' m ⟨_, hup⟩
  exact (hcart.pow m).eq_of_mul_eq_mul (hup2.trans hup.symm)

private theorem boundaryEquiv_eraseIdx_lowerBdry {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (hflat : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (hZ : IsBlowup (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (hjE : j < E.length)
    (htake : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    MarkedTriple.BoundaryEquiv
      (List.take (E.length - 1)
        ((List.map (strictTransform (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [exceptionalIdeal (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (strictTransform (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [exceptionalIdeal (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := hflat
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (strictTransform (𝟙 X) Z D).comap g
        = strictTransform (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    comap_strictTransform_of_flat_of_isLocallyNoetherian (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D hZ
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ strictTransform (𝟙 X) Z) B
      = List.map (strictTransform (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [map_comap_id, map_comap_id,
    take_eraseIdx_append (List.map (strictTransform (𝟙 Y) (Z.comap g)) E)
      (exceptionalIdeal (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using hjE) (by simp),
    take_eraseIdx_append (List.map (strictTransform (𝟙 X) Z) B)
      (exceptionalIdeal (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((MarkedTriple.BoundaryEquiv.map (strictTransform (𝟙 Y) (Z.comap g))
    (strictTransform_of_top (𝟙 Y) (Z.comap g)) hBE).eraseIdx j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, htake, List.map_take]

theorem lowerIdealPre_comap_of_smooth
    (htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj)) :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid →
            T.OrderBounded →
            preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h →
              lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE =
                (lowerIdealPre T j hj).comap h := by
  intro T hV Y q h hsm hq E' hBE j hj hjE htake hV' hO hpre
  have hOx : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) :=
    (MarkedTriple.orderBounded_iff T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, preIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := htwist T hV hOx j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hcart : IsEffectiveCartier (preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE) := by
    have hb := hblow ((T.pullbackAlong Y q h).withBoundary E') hV' j hjE
    have hc := isEffectiveCartier_exceptionalIdeal hb
    rwa [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id] at hc
  have key := twist_comap_of_isEffectiveCartier h T.ideal (preIdeal T j hj)
      (preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE) T.mult hpre hcart hex
  simp only [lowerIdealPre, exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]
  exact key

theorem lowerBdryPre_boundaryEquiv_of_smooth
    (_htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj)) :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid →
            T.OrderBounded →
            preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h →
              MarkedTriple.BoundaryEquiv
                (List.take (E'.length - 1)
                  ((lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j))) := by
  intro T hV Y q h hsm hq E' hBE j hj hjE htake hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := hsm
  have hbdry : (T.pullbackAlong Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    MarkedTriple.pullbackAlong_boundary T Y q h
  rw [hbdry] at hBE htake
  exact boundaryEquiv_eraseIdx_lowerBdry h hV.isNoetherian hV'.isNoetherian inferInstance
    (preIdeal T j hj) (hblow T hV j hj)
    (preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE) hpre
    T.boundary E' hBE j hj hjE htake

theorem lowerIdealPre_comap_eq_lowerIdealTop_comap
    (htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (_hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (T : MarkedTriple.{u}) (hV : T.Valid)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (preIdeal T j hj).comap h = ⊤) :
    (lowerIdealPre T j hj).comap h = (lowerIdealTop T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, preIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := htwist T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hdown : preIdeal T j hj ^ T.mult * twist T.ideal (preIdeal T j hj) T.mult = T.ideal :=
    pow_mul_twist T.ideal (preIdeal T j hj) T.mult hex
  have hup := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) hdown
  simp only [Scheme.IdealSheafData.comap_mul_res, Scheme.IdealSheafData.comap_pow, htop,
    top_pow_idealSheaf, Scheme.IdealSheafData.top_mul] at hup
  simp only [lowerIdealPre, lowerIdealTop, exceptionalIdeal_eq,
    Scheme.IdealSheafData.comap_id]
  exact hup

theorem boundaryEquiv_lowerBdryPre_comap_lowerBdryTop_comap
    (_htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (_hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (T : MarkedTriple.{u}) (hV : T.Valid)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (preIdeal T j hj).comap h = ⊤) :
    MarkedTriple.BoundaryEquiv
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j))) := by
  have hnoT : AlgebraicGeometry.IsNoetherian T.scheme := hV.isNoetherian
  have hstT : ∀ D : T.scheme.IdealSheafData,
      (strictTransform (𝟙 T.scheme) (preIdeal T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((preIdeal T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := strictTransform_comap_of_comap_center_eq_top (𝟙 T.scheme) (preIdeal T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have hR0 : lowerBdryPre T j hj
      = List.map (strictTransform (𝟙 T.scheme) (preIdeal T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)] := rfl
  have hR : lowerBdryPre T j hj
      = List.map (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) T.boundary
        ++ [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)] := by
    rw [hR0, map_comap_id]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => hstT D)
  rw [hR, lowerBdryTop_eq T,
    take_eraseIdx_append
      (List.map (strictTransform (𝟙 T.scheme) (preIdeal T j hj)) T.boundary)
      (exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    take_eraseIdx_self T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact MonomialStep.boundaryEquiv_refl _

theorem lowerIdealPre_baseChangeField
    (htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (T : MarkedTriple.{u}) (hV : T.Valid)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (_hBE : MarkedTriple.BoundaryEquiv E' (T.baseChange K f).boundary)
    (hjE : j < E'.length)
    (_htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hpre : preIdeal ((T.baseChange K f).withBoundary E') j hjE =
      (preIdeal T j hj).comap (baseChangeFieldProj T K f)) :
    lowerIdealPre ((T.baseChange K f).withBoundary E') j hjE =
      (lowerIdealPre T j hj).comap (baseChangeFieldProj T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, preIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := htwist T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hcart : IsEffectiveCartier (preIdeal ((T.baseChange K f).withBoundary E') j hjE) := by
    have hb := hblow ((T.baseChange K f).withBoundary E') hV' j hjE
    have hc := isEffectiveCartier_exceptionalIdeal hb
    rwa [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id] at hc
  have key := twist_comap_of_isEffectiveCartier (baseChangeFieldProj T K f) T.ideal
      (preIdeal T j hj)
      (preIdeal ((T.baseChange K f).withBoundary E') j hjE) T.mult hpre hcart hex
  simp only [lowerIdealPre, exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]
  exact key

theorem lowerBdryPre_baseChangeField
    (_htwist : ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * preIdeal T j hj ^ T.mult = T.ideal)
    (hblow : ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length), IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (T : MarkedTriple.{u}) (hV : T.Valid)
    (_hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv E' (T.baseChange K f).boundary)
    (hjE : j < E'.length)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary)
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hpre : preIdeal ((T.baseChange K f).withBoundary E') j hjE =
      (preIdeal T j hj).comap (baseChangeFieldProj T K f)) :
    MarkedTriple.BoundaryEquiv
      (List.take (E'.length - 1)
        ((lowerBdryPre ((T.baseChange K f).withBoundary E') j hjE).eraseIdx j))
      (List.map (fun D => D.comap (baseChangeFieldProj T K f))
        (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j))) := by
  have hbdry : (T.baseChange K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (baseChangeFieldProj T K f))
          T.boundary := MarkedTriple.baseChange_boundary T K f
  rw [hbdry] at hBE htake
  exact boundaryEquiv_eraseIdx_lowerBdry (baseChangeFieldProj T K f) hV.isNoetherian
    hV'.isNoetherian inferInstance
    (preIdeal T j hj) (hblow T hV j hj)
    (preIdeal ((T.baseChange K f).withBoundary E') j hjE) hpre
    T.boundary E' hBE.symm j hj hjE htake

end DivisorRedStep

end Hironaka

end
