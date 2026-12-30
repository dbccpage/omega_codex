import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.Main
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}
variable {X Q : F.Lev}

omit [B.Over F.G] in
theorem exists_deepLE_vis_tameKer_ne_top (l : X ⊔ Q ≤ S) (d : S.DeepLE T) : ∃ T', T.DeepLE T' ∧ IsVisibleExtension X.set Q.set S T' ∧ tameKer X.set Q.set T' ≠ ⊤ := by
  obtain ⟨S₁, v, γ, m, z, -, ne⟩ := Annihilation.exists_first l
  have d₁ := Annihilation.deepLE_of_isVisibleExtension v
  have bot := (Submodule.ne_bot_iff _).2 ⟨γ, m, fun e => ne (congrFun e z)⟩
  obtain ⟨T', a, b⟩ := Annihilation.exists_both (T := S₁ ⊔ T) (l.trans d₁.le) bot ⟨le_sup_left, fun w m n => d.deep w (Or.resolve_left m n) (mt (d₁.le ·) n)⟩
  exact ⟨T', Annihilation.deep_trans (T := S₁ ⊔ T) ⟨le_sup_right, fun w m n => d₁.deep w (Or.resolve_right m n) (mt (d.le ·) n)⟩ (Annihilation.deepLE_of_isVisibleExtension b), v.trans a,
    mt Annihilation.tameKer_top.1 (ne_bot_of_le_ne_bot bot (Annihilation.tm_le_tm_of_le (Annihilation.deepLE_of_isVisibleExtension a).le))⟩

theorem exists_xi_ne_zero {k : Type} [Field k] {f : Λ →+* k} (h : ρ.IsRep Λ S.set) (l : X ⊔ Q ≤ S)
    (irr : Submodule.span k (Set.range (ρ.map f)) = ⊤) (reg : IsReg B f ρ) (aux : ∀ w ∈ tames X, localInv (ρ.map f).lin w = ⊥)
    {c : Conds B F ι k} (hc : ∀ v, IsCond f (cpt ρ v) (c v)) :
    ∃ T₀, IsVisibleExtension X.set Q.set S T₀ ∧ (tames T₀).Nonempty ∧ ∀ T, IsVisibleExtension X.set Q.set T₀ T → ∃ γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X.set Q.set γ ∧
      xi (PowerSeries.map f) ((ρ.base (PowerSeries Λ)).twist ((onePow Λ).comp (γ.comp T.toCl).toMonoidHom)) T (c.map PowerSeries.C) ≠ 0 := by
  obtain ⟨S₁, v, η, m, z, ⟨w, hw, hz⟩, ne⟩ := Annihilation.exists_first l
  have l₁ := (Annihilation.deepLE_of_isVisibleExtension v).le
  have bot := (Submodule.ne_bot_iff _).2 ⟨η, m, fun e => ne (congrFun e z)⟩
  have tame : w ∉ pPlaces p := fun e => hw (S.isLevel.pPlaces_subset e)
  have ok : Annihilation.Ok f ρ S₁ c := ⟨h.mono l₁, ⟨w, by_contra fun n => ne (m.1.unr w n z hz), tame⟩, fun v => (hc v).cycle⟩
  obtain ⟨S₂, d₂, γ, m, ne, loc⟩ := Annihilation.exists_regular (l.trans l₁) m ne
  obtain ⟨S₃, d₃, nv⟩ := Annihilation.exists_nonvanishing_of_tameHom (ok.mono d₂.le) ((l.trans l₁).trans d₂.le) irr reg aux hc m (h.unr z ⟨w, hw, hz⟩)
    (Place.eps_eq_one_of_mem_I tame hz) ne loc
  have d := Annihilation.deep_trans d₂ d₃
  obtain ⟨T₀, a, b⟩ := Annihilation.exists_both (l.trans l₁) bot d
  exact ⟨T₀, v.trans a, (ok.mono (Annihilation.deepLE_of_isVisibleExtension a).le).ne, fun T t =>
    (nv.vis (ok.mono d.le) (ne_bot_of_le_ne_bot bot (Annihilation.tm_le_tm_of_le d.le)) (b.trans t)).out⟩

end ArtinAllFields.EF.MC
