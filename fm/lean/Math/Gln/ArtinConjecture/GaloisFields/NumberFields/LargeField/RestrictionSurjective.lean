import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.LiftingThroughTower

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_i9onto
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine cyc)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma main {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8) {σ1 σ2 σ4 : AbsGaloisRat} (hs1 : σ1 ∈ Gal d1.Q')
    (σ3 : AbsGaloisRat) (hs2 : σ2 ∈ Gal d2.kp) (hs4 : σ4 ∈ Gal d2.kp) :
    ∃ g ∈ Gal d9.F, (∀ x ∈ d1.L, g x = σ1 x) ∧ (∀ x ∈ d2.k, g x = σ2 x) ∧ (∀ x ∈ cyc p, g x = σ3 x) ∧
      ∀ x ∈ d6.Mt, g x = σ4 x := by
  let Agr : AbsGaloisRat → Prop := fun g => (∀ x ∈ d1.L, g x = σ1 x) ∧ (∀ x ∈ d2.k, g x = σ2 x) ∧
    (∀ x ∈ cyc p, g x = σ3 x) ∧ ∀ x ∈ d6.Mt, g x = σ4 x
  have kk' : d2.k ≤ d2.k' := le_sup_left
  have keep : ∀ {X : Fld} {g g' : AbsGaloisRat}, d1.L ≤ X → d2.k ≤ X → d6.Mt ≤ X →
      (∀ x ∈ X ⊔ cyc p, g' x = g x) → Agr g → Agr g' := by
    intro X g g' hL hk hM he ag
    have sX : X ≤ X ⊔ cyc p := le_sup_left
    have sC : cyc p ≤ X ⊔ cyc p := le_sup_right
    exact ⟨fun x hx => (he x (sX (hL hx))).trans (ag.1 x hx),
      fun x hx => (he x (sX (hk hx))).trans (ag.2.1 x hx),
      fun x hx => (he x (sC hx)).trans (ag.2.2.1 x hx),
      fun x hx => (he x (sX (hM hx))).trans (ag.2.2.2 x hx)⟩
  obtain ⟨h0, h0kp, h0Q, a0⟩ := base d6 σ3 hs1 hs2 hs4
  obtain ⟨h1, h1s2, e1⟩ := lift d7.st2 h0kp
  obtain ⟨h2, h2s3, e2⟩ := lift d7.st3 (CharactersWithLocalConditions.Gal_anti (step_le d7.st2) h1s2)
  have Y1 : d1.L ⊔ d2.k' ≤ d1.L ⊔ d2.k' ⊔ d6.Mt := le_sup_left
  have Y2 : d1.L ⊔ d2.k' ⊔ d6.Mt ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.s2 := le_sup_left
  have YL : d1.L ≤ d1.L ⊔ d2.k' := le_sup_left
  have Yk : d2.k' ≤ d1.L ⊔ d2.k' := le_sup_right
  have YM : d6.Mt ≤ d1.L ⊔ d2.k' ⊔ d6.Mt := le_sup_right
  have Ys : d7.s2 ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.s2 := le_sup_right
  have Z2 : d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.s2 ≤ (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.s2) ⊔ cyc p := le_sup_left
  have Z1 : d1.L ⊔ d2.k' ⊔ d6.Mt ≤ (d1.L ⊔ d2.k' ⊔ d6.Mt) ⊔ cyc p := le_sup_left
  have ag1 : Agr h1 := keep (Y1.trans' YL) (Y1.trans' (Yk.trans' kk')) YM e1 a0
  have ag2 : Agr h2 := keep ((Y1.trans' YL).trans Y2) ((Y1.trans' (Yk.trans' kk')).trans Y2) (YM.trans Y2) e2 ag1
  have h2Q : h2 ∈ Gal d1.Q' := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    have hxL : x ∈ d1.L := d1.le hx
    rw [e2 x (Z2 (Y2 (Y1 (YL hxL)))), e1 x (Z1 (Y1 (YL hxL)))]
    exact CharactersWithLocalConditions.mem_Gal.1 h0Q x hx
  have h2s2 : h2 ∈ Gal d7.s2 := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [e2 x (Z2 (Ys hx))]
    exact CharactersWithLocalConditions.mem_Gal.1 h1s2 x hx
  have h2t : h2 ∈ Gal (d9.t 0) := by
    rw [d9.tower.1]
    show h2 ∈ CharactersWithLocalConditions.Gal ((d7.s2 ⊔ d7.s3) ⊔ d1.Q')
    exact AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨h2s2, h2s3⟩, h2Q⟩
  have tw : ∀ i, i ≤ d9.m → ∃ g ∈ Gal (d9.t i), Agr g := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h2, h2t, ag2⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hg, ag⟩ := ih (by omega)
      obtain ⟨g', hg', e⟩ := lift (d9.tower.2 i (by omega)) hg
      have W1 : d1.L ⊔ d2.k' ⊔ d6.Mt ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.t i :=
        le_sup_left.trans le_sup_left
      exact ⟨g', hg', keep ((Y1.trans' YL).trans W1) ((Y1.trans' (Yk.trans' kk')).trans W1) (YM.trans W1)
        e ag⟩
  obtain ⟨g, hg, ag⟩ := tw d9.m le_rfl
  exact ⟨g, hg, ag⟩

end ArtinGaloisProofs.b1_i9onto

theorem ArtinGalois.BNodes6.i9Onto_holds : ArtinGalois.BNodes6.I9Onto := by
  unfold ArtinGalois.BNodes6.I9Onto ArtinGalois.BNodes6.ForAllDataUpToNine
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 σ1 hs1 σ3 σ2 hs2 σ4 hs4
  exact ArtinGaloisProofs.b1_i9onto.main d9 hs1 σ3 hs2 hs4
