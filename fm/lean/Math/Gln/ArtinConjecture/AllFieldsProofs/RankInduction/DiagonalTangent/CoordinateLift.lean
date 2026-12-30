import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalTangent.QuadraticRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalTangentVectors
open scoped QuadraticAlgebra
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ IsLocalRing Filter Topology Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}
  {B B' : Type} [CommRing B] [CommRing B'] [IsCNL B] [IsCNL B']

theorem exists_lift (hp : (p : B') ∈ maximalIdeal B') (φ : B' →+* B) [IsLocalHom φ] (sur : Surjective φ) {T' : B'}
    (hT : T' ∈ maximalIdeal B') {M : Dec v → B'} (hM : IsChar M) (hM1 : ∀ g, M g - 1 ∈ maximalIdeal B')
    (e : Dec v → B) (ec : IsCont B e) (et : ∀ g : Dec v, ↑g ∈ Tors v → e g = 0)
    (el : ∀ g h, e (g * h) = φ (M g) * e h + e g * φ (M h) - φ T' * e g * e h) :
    ∃ e' : Dec v → B', IsCont B' e' ∧ (∀ g : Dec v, ↑g ∈ Tors v → e' g = 0) ∧
      (∀ g h, e' (g * h) = M g * e' h + e' g * M h - T' * e' g * e' h) ∧ ∀ g, φ (e' g) = e g := by
  have hT0 : φ T' ∈ maximalIdeal B := fun u => hT (u.of_map φ T')
  have := quadraticRing_isCompleteNoetherianLocal hT
  have := quadraticRing_isCompleteNoetherianLocal hT0
  have := isLocalHom_reHom hT
  have : IsLocalHom (mapQ φ T') :=
    ⟨fun x u => (isUnit_iff hT x).2 (((isUnit_iff hT0 _).1 u).of_map φ x.re)⟩
  choose s hs using sur
  obtain ⟨m, g, bas⟩ := Fr.exists_basis v
  let x : Fin m → Q T' := fun i => ⟨M (g i) - 1, -s (e (g i))⟩
  obtain ⟨χ, -, cχ, vχ⟩ := bas.ex (B := Q T')
    (by simpa [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff hT] using hp) x
    (fun i u => hM1 (g i) ((isUnit_iff hT _).1 u))
  let c : Dec v → Q T' := fun a => (χ (cl _ _ a.1.1)).1
  have cg (i : Fin m) : c (g i) = ⟨M (g i), -s (e (g i))⟩ := by
    show (χ (cl _ _ (g i).1.1)).1 = _
    rw [vχ]; ext <;> simp [x]
  have re (a : Dec v) : (c a).re = M a := by
    refine bas.ext (δ := fun a => (c a).re) ⟨fun a b => by simp [show c (a * b) = _ from cχ.mul a b, c],
      cχ.cont.localHom (reH T'), fun a h => by simp [show c a = _ from cχ.tors a h]⟩ hM (fun i => ?_) a
    simp [cg]
  have red (a : Dec v) : mapQ φ T' (c a) = ⟨φ (M a), -e a⟩ := by
    refine bas.ext (δ := fun a => mapQ φ T' (c a)) (δ' := fun a => (⟨φ (M a), -e a⟩ : Q (φ T')))
      ⟨fun a b => (congrArg _ (cχ.mul a b)).trans (map_mul ..), cχ.cont.localHom (mapQ φ T'),
        fun a h => (congrArg _ (cχ.tors a h)).trans (map_one _)⟩
      ⟨fun a b => ?_, isCont_mk hT0 (hM.cont.localHom φ) ec.neg, fun a h => by ext <;> simp [hM.tors a h, et a h]⟩
      (fun i => ?_) a
    · ext
      · simp [hM.mul]
      · simp [el]; ring
    · rw [cg]; ext <;> simp [mapQ, hs]
  refine ⟨fun a => -(c a).im, (isCont_im hT cχ.cont).neg, fun a h => by simp [show c a = _ from cχ.tors a h],
    fun a b => ?_, fun a => ?_⟩
  · have := congrArg QuadraticAlgebra.im (cχ.mul a b)
    simp only [QuadraticAlgebra.im_mul] at this
    simp only [← re]
    simp only [c]
    linear_combination (norm := ring1) -this
  · have := congrArg QuadraticAlgebra.im (red a)
    rw [show (mapQ φ T' (c a)).im = φ (c a).im from rfl] at this
    simp [this]

end ArtinAllFieldsProofs.DiagonalTangentVectors
