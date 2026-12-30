import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure Setting extends toR : R.Setting p where
  B : Base p
  basic : Basic
  N_eq : basic.N = p
  κ_pos : 0 < basic.κ
  dvd_κ : p ^ 2 - 1 ∣ basic.κ
  E_eq : E.E = B.LimitFieldOfE
  v_eq : E.v = B.place 1
  kF_le : toR.kF ≤ B.E₀
  R_ell : ∀ w ∈ R, ∀ φ, w.IsFrob K φ → B.ell φ ≠ 0

namespace Setting
variable (D : Setting p)

theorem isOver {L : Subgroup (𝔾 p)} (h : L ≤ D.kF.toSubgroup) : D.B.Over L :=
  ⟨fun _ x => D.E_eq ▸ (h x).2, h.trans D.kF_le⟩

instance : D.B.Over D.K.toSubgroup := D.isOver D.K_le_kF
instance : D.B.Over D.K1.toSubgroup := D.isOver (D.K1_le_K.trans D.K_le_kF)
instance (L : D.Layer) : D.B.Over L.U.toSubgroup := D.isOver (L.le_K.trans D.K_le_kF)

structure SeedChar where
  ψ : ZMod p → 𝔾 p → (PadicAlgCl p)ˣ
  ψ_mul : ∀ j, ∀ g ∈ D.kF, ∀ h ∈ D.kF, ψ j (g * h) = ψ (D.act h j) g * ψ j h
  cont : ∀ j, ContinuousOn (ψ j) D.kF

variable {D} in
def SeedChar.char (s : D.SeedChar) (j : ZMod p) : D.K1.toSubgroup →ₜ* (PadicAlgCl p)ˣ :=
  have le := D.K1_le_K.trans D.K_le_kF
  ⟨.mk' (fun g => s.ψ j g) fun g h => by
    rw [Subgroup.coe_mul, s.ψ_mul j g (le g.2) h (le h.2), D.act_K1 h.2],
    (s.cont j).comp_continuous continuous_subtype_val fun g => le g.2⟩

variable {D} in
def SeedChar.loc (s : D.SeedChar) (L : LimitField p) (g : 𝔾 p) (j : ZMod p) (u : (D.B.fld L g)ˣ) : PadicAlgCl p :=
  s.ψ j (D.B.dec g (art _ u))

structure Seed extends D.SeedChar where
  fixed : ∀ j g, toAbsoluteGalois p g = 1 → ψ j g = 1
  unr : ∀ j, ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.kF → ψ j g = 1
  pro_p : ∀ j, ∀ g ∈ D.kF, D.act g j = j → ‖(ψ j g : PadicAlgCl p) - 1‖ < 1
  ψ_c : ∀ j, ∀ g ∈ D.kF, D.act g j = j → ψ (-j) (D.c * g * D.c⁻¹) = (ψ j g)⁻¹
  w : Place p → ZMod p → Bool → ℤ
  w_smul : ∀ v ∈ pPlaces p, ∀ g ∈ D.kF, ∀ j t, w (g • v) (D.act g j) t = w v j t
  w_c : ∀ v ∈ pPlaces p, ∀ j t, w (D.c • v) (-j) (!t) = -w v j t
  w_range : ∀ v ∈ pPlaces p, ∀ t, ∃ e : ZMod p ≃ Fin D.basic.N, ∀ j, w v j t = D.basic.wt (e j)
  opposite : ∀ v ∈ D.E.P, (∀ j, w v j true + w v j false = 0) ∨
    ∃ i, (∀ t, w v i t = -D.basic.top) ∧ ∀ j ≠ i, w v j true + w v j false = D.basic.κ
  crys : ∀ L ≤ D.K, ∀ g ∈ D.B.E₀, ∀ j (u : (D.B.fld L g)ˣ), ‖(u : D.B.fld L g)‖ = 1 →
    toSeedChar.loc L g j u = ∏ σ : Emb p (D.B.fld L g), σ u ^ w (D.B.place g) j (side σ)
  generic : ∀ L ≤ D.K, ∀ g ∈ D.B.E₀, ∀ u : (D.B.fld L g)ˣ, ∃ η : ZMod p → ℂ,
    (∀ j, D.B.ι (η j) = (toSeedChar.loc L g j u / ∏ σ : Emb p (D.B.fld L g), σ u ^ w (D.B.place g) j (side σ) : PadicAlgCl p)) ∧
    (∀ j, ‖η j‖ = 1) ∧ (‖(u : D.B.fld L g)‖ ≠ 1 → Function.Injective η)

end Setting
end ArtinSoluble.L
