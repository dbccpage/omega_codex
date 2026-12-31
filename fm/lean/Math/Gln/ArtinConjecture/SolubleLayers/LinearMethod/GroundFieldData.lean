import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LinearConditions
noncomputable section
namespace ArtinSoluble.L
open Main
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B}

structure Base.IsOf (Bl : Base B.p) (Δ : Main.Data B) : Prop where
  fits : Bl.toZ.Fits
  j_eq : Bl.j = B.jp
  d₀_eq : Bl.d₀ = Δ.d2.q1 * (Δ.d2.l1 * Δ.d2.l2)

variable (G : Ground Δ c) (Bl : Base B.p)

structure PreModel extends toMain : G.Model Bl.toZ where
  isOf : Bl.IsOf Δ
  E_eq : S.E.E = Bl.LimitFieldOfE
  v_eq : S.E.v = Bl.place 1
  kF_le : S.kF ≤ Bl.E₀
  R_ell : ∀ w ∈ S.R, ∀ φ, w.IsFrob S.K φ → Bl.ell φ ≠ 0

variable {G Bl} in
abbrev PreModel.setting (M : PreModel G Bl) : Setting B.p where
  toR := M.S
  B := Bl
  basic := ⟨B.b, B.κ⟩
  N_eq := (Δ.base.1 ▸ Δ.d3.hb.symm : 2 * B.b + 1 = B.p)
  κ_pos := (Δ.base.2.1 ▸ Δ.d4.pos : 0 < B.κ)
  dvd_κ := (Δ.base.2.1 ▸ Δ.d4.dvd : B.p ^ 2 - 1 ∣ B.κ)
  E_eq := M.E_eq
  v_eq := M.v_eq
  kF_le := M.kF_le
  R_ell := M.R_ell

structure Model extends PreModel G Bl where
  hecke : R.Hecke Y
  seed : toPreModel.setting.Seed
  seed_eq : ∀ j g, (seed.ψ j g : PadicAlgCl B.p) = (eO (Y.ψ j g)).1

variable (Δ c) in
structure Given : Prop where
  partF : FamilyTheorems
  linear : Linear Δ.d8
  isOf : Bl.IsOf Δ
  model : ∀ G : Ground Δ c, Nonempty (Model G Bl)

end ArtinSoluble.L
