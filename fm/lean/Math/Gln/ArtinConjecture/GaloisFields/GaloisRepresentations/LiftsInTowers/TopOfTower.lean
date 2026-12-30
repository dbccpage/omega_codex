import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.TowerConcatenation
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def up (d9 : I9 d8) (hc : d9.Claims) (m' : ℕ) (t' : ℕ → Fld)
    (ht : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t') : I9 d8 where
  m := d9.m + m'
  t := cat d9.m d9.t t'
  tower := (tower_cat d9.tower ht).1
  large := by rw [(tower_cat d9.tower ht).2]; exact hc.2.2 m' t' ht

theorem up_F (d9 : I9 d8) (hc : d9.Claims) (m' : ℕ) (t' : ℕ → Fld)
    (ht : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t') :
    (up d9 hc m' t' ht).F = t' m' := (tower_cat d9.tower ht).2

theorem le_up_F (d9 : I9 d8) (hc : d9.Claims) (m' : ℕ) (t' : ℕ → Fld)
    (ht : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t') :
    d9.F ≤ (up d9 hc m' t' ht).F := by
  rw [up_F]; exact tower_mono ht m' le_rfl

end ArtinGaloisProofs.B3pre2
