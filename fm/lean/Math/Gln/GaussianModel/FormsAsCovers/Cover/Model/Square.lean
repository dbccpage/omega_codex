import Gln.GaussianModel.FormsAsCovers.Cover.Model.AdelicAction
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Square

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Volume FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period Grand.𝔸
open Shtuka (Kbar)
open Joint (detGL)
open Over (toField)
noncomputable section
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two}
  (two : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (𝓣.x i)) {u : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq} {B : Shtuka.Base}
  (x : B.Point L n) (y : B.Point L (base n)) {ι : Type} [Finite ι]

def third (U cauchy) : Over.Third 𝓖 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..) x where
  emb := toField F B
  const A := by
    constructor
    · rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, CoverField.toPow_const _ _ C⟩
    · rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩; exact ⟨C, trivial, (CoverField.toPow_const _ _ C).symm⟩
  flow t X := CoverField.toPow_flow _ _ t X
  sharp := { 𝓜.isSharp_sq 𝓣 with }
  edge j := (Pi.single j 1, 0)
  big := one_pos.trans_eq <| (𝓜.vol_cube 𝓣).symm.trans <| ((𝓜.sqFactor 𝓣).vol_inl U (Lower.isPolytope_cube _)).symm.trans <|
    congrArg _ (Lower.push_cube (AddMonoidHom.inl (Fin 2 → ℚ) (ℕ →₀ ℝ)) fun j : Fin 2 => Pi.single j 1)
  share j := by
    obtain ⟨a, b, p, e, same⟩ := Over.shares_two 𝓖 two x j
    exact ⟨a, b, p, fun h m => by simpa [e] using (Over.agree_legs (𝓣 := 𝓣) j h m).mul (U.agrees_one h m), same⟩
  injective := Prod.mk_right_injective _
  span ψ := ⟨ψ.1, ψ.2, Prod.ext (funext fun j => by fin_cases j <;> simp) (by simp)⟩

variable (F) in
abbrev toClosure : SitedFieldEmbedding F.lin (Kbar L).lin := SubField.inclusion (show F.field ≤ (Kbar L).field from F.le_closure)

theorem toField_leg₁ (X : F.lin.Sub ι) : toField F B (F.leg₁ X) = slow L B (toClosure F X) := CoverField.toPow_leg₁ ..

theorem toField_leg₂ (X : F.lin.Sub ι) : toField F B (F.leg₂ X) = fast L B (toClosure F X) := CoverField.toPow_leg₂ ..

theorem has (U cauchy) : (host x y).Has ((third 𝓖 𝓜 two (u := u) x U cauchy).compositum 𝓗 y) := by
  rintro (_ | _ | _) _ _ X
  · refine CoverField.mem_of_legs (G := (host x y).field.preimage (toField F B)) (fun _ _ X => ?_) (fun _ _ X => ?_) X
    · rw [SubField.preimage_apply, toField_leg₁]; simpa [meet, -SitedFieldEmbedding.ultralimit_apply] using meet_mem x y (⊤, ⊤, toClosure F X, ⊤)
    · rw [SubField.preimage_apply, toField_leg₂]; simpa [meet, -SitedFieldEmbedding.ultralimit_apply] using meet_mem x y (⊤, ⊤, ⊤, toClosure F X)
  · change (host x y).field (y.emb X); simpa [meet, -SitedFieldEmbedding.ultralimit_apply] using meet_mem x y (⊤, X, ⊤)
  · change (host x y).field (x.emb X); simpa [meet, -SitedFieldEmbedding.ultralimit_apply] using meet_mem x y (X, ⊤)

variable {𝓖 𝓗 x y} {Γ : Type} [Group Γ] [TopologicalSpace Γ] {E : GalExt (intField L) (Kbar L).field Γ} (p : symmetries E x y)

section
variable {𝓒 : Factor} {f} {T : Over.Third 𝓖 𝓒 f x} (h : (host x y).Has (T.compositum 𝓗 y))

theorem act_left (X : (Sht (matrices L) n).Sub ι) : act p (h.compositum.emb (some true) X) = h.compositum.emb (some true) (Sht.act _ (resGL n p.1.1) X) := by
  apply act_eq p (X, ⊤) <;> refine (h.incl_emb ..).trans (show x.emb _ = _ from ?_) <;> simp [meet, turn, -SitedFieldEmbedding.ultralimit_apply]

theorem act_right (X : (Sht (matrices L) (base n)).Sub ι) : act p (h.compositum.emb (some false) X) = h.compositum.emb (some false) (Sht.act _ (detGL n p.1.1) X) := by
  apply act_eq p (⊤, X, ⊤) <;> refine (h.incl_emb ..).trans (show y.emb _ = _ from ?_) <;> simp [meet, turn, -SitedFieldEmbedding.ultralimit_apply]

end

variable {σ : SitedFieldEmbedding F.Sq (host x y).lin} (e : ∀ A : F.Sq.Sub ι, (host x y).incl (σ A) = toField F B A) {X Y : F.lin.Sub ι}
include e
omit [NeZero n]

theorem act_leg₁ (one : p.1.2.1 = 1) : act p (σ (F.leg₁ X)) = σ (F.leg₁ X) := by
  apply act_eq p (⊤, ⊤, toClosure F X, ⊤) <;> rw [e, toField_leg₁] <;> simp [meet, turn, one, E.action.one_apply, -SitedFieldEmbedding.ultralimit_apply]

theorem act_leg₂ (eq : F.incl Y = frob L (absDet (resGL n p.1.1)).log (E p.1.2.2⁻¹ (F.incl X))) : act p (σ (F.leg₂ X)) = σ (F.leg₂ Y) := by
  have k (X : F.lin.Sub ι) : (Kbar L).incl (toClosure F X) = F.incl X := SubField.incl_inclusion ..
  replace eq : toClosure F Y = (Kbar L).flow (absDet (resGL n p.1.1)).log (E.action p.1.2.2⁻¹ (toClosure F X)) :=
    (Kbar L).incl.isometry.injective (show (Kbar L).incl _ = (Kbar L).incl _ by rwa [CoverField.incl_flow, E.incl_action, k, k])
  apply act_eq p (⊤, ⊤, ⊤, toClosure F X) <;> rw [e, toField_leg₂] <;> simp [meet, turn, eq, -SitedFieldEmbedding.ultralimit_apply]

end
end FormsAsCovers.Cover.Model
